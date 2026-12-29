#!/usr/bin/env python3
"""Finite checks of the simultaneous block profile and its monotonicity.

Run with Python 3.10 or later. No packages are required. The moduli are prime.
Coordinates in each block are consecutive. We enumerate reduced row echelon
forms, so each subspace is visited exactly once. The numerical checks are
separate from the general proof.
"""
from collections import Counter, deque
from itertools import combinations, product
from math import prod


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def subspaces(p, n):
    """Return RREF row bases, including the unique basis of the zero space."""
    for k in range(n + 1):
        for pivots in combinations(range(n), k):
            free = [(a, j) for a, i in enumerate(pivots)
                    for j in range(i + 1, n) if j not in pivots]
            rows = [[int(i == j) for j in range(n)] for i in pivots]
            for values in product(range(p), repeat=len(free)):
                for (a, j), x in zip(free, values):
                    rows[a][j] = x
                yield tuple(map(tuple, rows))


def hyperplanes(rows, p):
    """All kernels of functionals normalized at their last nonzero position."""
    for i, pivot in enumerate(rows):
        for prefix in product(range(p), repeat=i):
            # The original pivots except i remain pivots in the new RREF.
            yield tuple(tuple((a - x * b) % p for a, b in zip(row, pivot))
                        for row, x in zip(rows[:i], prefix)) + rows[i+1:]


def invertible(rows, coords, p):
    """Test whether restriction to these coordinates is an isomorphism."""
    a = [[row[j] for j in coords] for row in rows]
    for i in range(len(a)):
        h = next((j for j in range(i, len(a)) if a[j][i]), None)
        if h is None:
            return False
        a[h], a[i] = a[i], a[h]
        inverse = pow(a[i][i], -1, p)
        for j in range(i + 1, len(a)):
            if a[j][i]:
                x = a[j][i] * inverse
                a[j] = [(b - x * c) % p for b, c in zip(a[j], a[i])]
    return True


def intersections(rows, blocks, length, p):
    """Directly count vectors in each block-coordinate subspace."""
    sizes = Counter()
    for coeff in product(range(p), repeat=len(rows)):
        mask = 0
        for j, b in enumerate(blocks):
            if sum(x * row[j] for x, row in zip(coeff, rows)) % p:
                mask |= 1 << b
        sizes[mask] += 1
    log = {p**i: i for i in range(len(rows)+1)}
    return [log[sum(num for mask, num in sizes.items() if mask & ~s == 0)]
            for s in range(1 << length)]


def ordinary_arcs(basis, bases, counts, blocks):
    """A valid single exchange in the old subspace gives a block arc."""
    graph = [{} for _ in counts]
    for a in sorted(basis):
        i = blocks[a]
        for b, j in enumerate(blocks):
            if i == j or b in basis or j in graph[i]:
                continue
            if ((basis - {a}) | {b}) in bases:
                graph[i][j] = (a, b)
    return graph


def augment(basis, counts, graph, larger, blocks):
    """Choose a shortest path to a reachable block of least old count.

    The source represents a functional on the larger space vanishing
    exactly on the smaller space. Swapping out the source is possible
    precisely when the new set is a basis on the larger space. Holding the
    source fixed yields exactly the old ordinary exchange graph.
    """
    queue = deque()
    paths = {}
    for j, i in enumerate(blocks):
        if i not in paths and j not in basis and (basis | {j}) in larger:
            paths[i] = ((None, j),)
            queue.append(i)
    while queue:
        i = queue.popleft()
        for h, pair in graph[i].items():
            if h not in paths:
                paths[h] = paths[i] + (pair,)
                queue.append(h)
    target = min(paths, key=lambda h: (counts[h], len(paths[h]), h))
    path = paths[target]
    after = ((basis - {i for i, j in path if i is not None}) |
             {j for i, j in path})
    return after, target, len(path)


def improve(basis, graph, counts):
    """One balancing move via a shortest path in the block exchange graph.

    An arc i to j is labeled by one valid single replacement. Perform all
    replacements on the shortest path at once. Membership and strict
    descent are checked by the caller against exhaustive basis enumeration.
    """
    queue = deque((i, i, ()) for i in range(len(counts)))
    seen = {(i, i) for i in range(len(counts))}
    while queue:
        start, i, path = queue.popleft()
        if counts[start] >= counts[i] + 2:
            target = (basis - {a for a, b in path}) | {b for a, b in path}
            return target, len(path)
        for j, label in graph[i].items():
            if (start, j) not in seen:
                seen.add((start, j))
                queue.append((start, j, path + (label,)))
    return basis, 0


def gaussian(n, k, p):
    return (prod(p**n - p**i for i in range(k)) //
            prod(p**k - p**i for i in range(k)))


def run(p, widths):
    n, length = sum(widths), len(widths)
    blocks = tuple(i for i, w in enumerate(widths) for _ in range(w))
    profiles, stats, optimal_bases = {}, Counter(), {}
    for rows in subspaces(p, n):
        k = len(rows)
        require(rows not in profiles, ("Duplicate space", rows))
        stats["spaces"] += 1
        stats["vectors"] += p**k
        dims = intersections(rows, blocks, length, p)
        rhs = [max(r - d * s.bit_count() for s, r in enumerate(dims))
               for d in range(max(widths)+1)]
        bases = {}
        for coords in combinations(range(n), k):
            stats["candidates"] += 1
            if invertible(rows, coords, p):
                counts = tuple(sum(blocks[j] == i for j in coords)
                               for i in range(length))
                bases[frozenset(coords)] = counts
        require(bases, ("No basis", rows))
        stats["bases"] += len(bases)
        cost = {b: sum(c*c for c in cs) for b, cs in bases.items()}
        optimum = min(cost.values())
        best = [b for b in bases if cost[b] == optimum]
        stats["optimal"] += len(best)
        balanced = {tuple(sorted(bases[b], reverse=True)) for b in best}
        require(len(balanced) == 1, ("Profile not unique", rows, balanced))
        profile, = balanced
        profiles[rows] = profile
        # Beyond the largest block size both sides vanish automatically.
        for d, bound in enumerate(rhs):
            require(sum(max(c - d, 0) for c in profile) == bound,
                    ("Threshold", rows, profile, d, bound))
            stats["thresholds"] += 1
        # A shortest-path step is computed for every possible starting basis.
        # Testing the successor map by increasing cost checks every full run.
        steps = {}
        optimal_bases[rows] = {}
        for b in sorted(bases, key=cost.get):
            graph = ordinary_arcs(b, bases, bases[b], blocks)
            after, distance = improve(b, graph, bases[b])
            if distance:
                require(after in bases and cost[after] < cost[b],
                        ("Bad path", rows, b, after))
                stats["moves"] += 1
                stats["indirect"] += int(distance > 1)
                stats["maxpath"] = max(stats["maxpath"], distance)
                steps[b] = 1 + steps[after]
            else:
                require(cost[b] == optimum, ("False stop", rows, b))
                steps[b] = 0
                optimal_bases[rows][b] = (bases[b], graph)
            stats["maxmoves"] = max(stats["maxmoves"], steps[b])
        for lower in hyperplanes(rows, p):
            low = profiles[lower]
            require(all(a <= b for a, b in zip(low, profile)),
                    ("Inclusion", lower, rows, low, profile))
            stats["covers"] += 1
            # Check one canonical shortest augmenting path from every
            # optimal lower basis for every inclusion of codimension one.
            for b, (cs, graph) in optimal_bases[lower].items():
                after, target, distance = augment(b, cs, graph, bases, blocks)
                require(after in optimal_bases[rows],
                        ("Suboptimal or invalid augmentation", lower, rows, b, after))
                expected = tuple(c + int(i == target) for i, c in enumerate(cs))
                require(bases[after] == expected,
                        ("Wrong augmentation counts", lower, rows, b, after))
                stats["augment"] += 1
                stats["augment_indirect"] += int(distance > 1)
                stats["augment_path"] = max(stats["augment_path"], distance)
    require(stats["spaces"] == sum(gaussian(n,k,p) for k in range(n+1)),
            "Subspace count failed")
    require(stats["covers"] ==
            sum(gaussian(n,k,p) * ((p**k - 1)//(p-1)) for k in range(n+1)),
            "Cover count failed")
    require(stats["moves"] + stats["optimal"] == stats["bases"],
            "Unexpected stopping count")
    print(f"F_{p}^{n}, block sizes {widths}")
    for key, name in [
        ("spaces", "Distinct subspaces"),
        ("vectors", "Vectors enumerated across all subspaces"),
        ("candidates", "Coordinate sets tested"),
        ("bases", "Coordinate bases and starting points"),
        ("optimal", "Minimum sum-of-squares bases"),
        ("thresholds", f"Profile equalities tested (d = 0 to {max(widths)})"),
        ("covers", "Codimension-one inclusions"),
        ("augment", "Augmentations from all optimal lower bases"),
        ("augment_indirect", "Augmentations with path length above one"),
        ("augment_path", "Longest selected augmentation path"),
        ("moves", "Distinct nonterminal basis states"),
        ("indirect", "States taking a path of length above one"),
        ("maxpath", "Longest selected exchange path"),
        ("maxmoves", "Most moves from any starting basis"),
    ]:
        print(f"  {name:<49} {stats[key]:>9,}")
    print("  PASS\n")


if __name__ == "__main__":
    run(2, (3, 2, 1))
    run(3, (3, 1, 1))
