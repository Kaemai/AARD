#!/usr/bin/env python3
"""Minimum calibration by sparse monomial evaluation for arbitrary chain order.

Run alongside check_feedback.py and check_drives.py with Python 3.10+.
The only random choices are seeded permutations for additional test cases.
Construction for each specified input and order uses no randomness.
"""
from itertools import product
from pathlib import Path
from random import Random

from check_feedback import Network, Field, rank, require
from check_drives import Binary, nums, function_rank, measured


WORD = '153776227186116438787731332455846728264283645455631584'
CSV = Path('design_F4_interleaved.csv')


def configure(net, word):
    """Assign a zero-based chain word, leaving the ordered state equations fixed."""
    start = net.m + 2
    require(sorted(word) == sorted(net.labels[start:]), 'wrong label counts')
    net.labels[start:] = word


def cyclic(net):
    left = [net.h - (2 if i < 2 else 1) for i in range(net.m)]
    return [i for j in range(net.h - 1) for i in range(net.m) if j < left[i]]


def masked_matrix(net, equal):
    """Sparse B for the vector Delta*N = B (y^alpha)_alpha.

    Keep actual exponents for construction. No reductions modulo field
    equations here. The separate function_rank check reduces exponents.
    """
    F, h = net.F, net.h
    terms = {}
    for row, numerator in enumerate(nums(net, equal)):
        for sign, exps in numerator:
            for factor, shift in ((1, 0), (-1, 1), (1, h-1), (-1, h)):
                a = tuple(e + shift for e in exps)
                column = terms.setdefault(a, {})
                coeff = 1 if sign == factor else F.neg[1]
                val = F.add[column.get(row, 0)][coeff]
                if val:
                    column[row] = val
                else:
                    column.pop(row, None)
    exponents = sorted(a for a in terms if terms[a])
    require(len(exponents) <= 8*net.n, 'support bound')
    require(all(max(a) <= 2*h for a in exponents), 'degree bound')
    return exponents, [terms[a] for a in exponents]


class Basis:
    """Sparse elimination. Keep the original producing settings separately."""
    def __init__(self, F):
        self.F = F
        self.pivots = {}

    def extend(self, vector):
        F = self.F
        work = vector.copy()
        while work:
            i = min(work)
            if i not in self.pivots:
                inverse = F.inv[work[i]]
                self.pivots[i] = {j: F.mul[inverse][a] for j, a in work.items()}
                return True
            scale = F.neg[work[i]]
            for j, a in self.pivots[i].items():
                val = F.add[work.get(j, 0)][F.mul[scale][a]]
                if val:
                    work[j] = val
                else:
                    work.pop(j, None)
        return False


def design(net, equal=False):
    """Return independent regular settings, support size, candidate count, widths."""
    F, m = net.F, net.m
    exponents, B = masked_matrix(net, equal)
    size = len(exponents)
    # Prefix vectors are evaluations of the individual partial monomials.
    # Starting with nonzero scalars gives a deterministic choice of basis.
    limit = min(F.q, 2*net.h + 1)
    alphabet = list(range(1, limit)) + [0]
    powers = {v: [F.power(v, e) for e in range(2*net.h+1)] for v in alphabet}
    kept = [((), dict.fromkeys(range(size), 1))]
    probes, widths = 0, []
    for i in range(m):
        basis, candidates = Basis(F), []
        for prefix, vec in kept:
            for x in alphabet:
                # Every map for fixed x is diagonal, so an omitted prefix
                # stays in the span. The alphabet covers all field values
                # either directly or by interpolation in this gain.
                probes += 1
                v = {}
                for j, a in vec.items():
                    coeff = F.mul[a][powers[x][exponents[j][i]]]
                    if coeff:
                        v[j] = coeff
                if basis.extend(v):
                    candidates.append((prefix + (x,), v))
        kept = candidates
        widths.append(len(kept))
    require(probes <= m * size * limit, 'prefix count')
    # Project only at the end. A zero masked image, including every pole,
    # cannot be retained. At all other settings the multiplier is Delta^2.
    final, settings = Basis(F), []
    for pt, vec in kept:
        image = {}
        for j, a in vec.items():
            for k, b in B[j].items():
                val = F.add[image.get(k, 0)][F.mul[a][b]]
                if val:
                    image[k] = val
                else:
                    image.pop(k, None)
        if final.extend(image):
            settings.append(pt)
    return settings, size, probes, widths


def test_case(net):
    # This second check uses actual original matrix solves for every
    # selected point. Both source choices are tested at the same settings.
    correct = [function_rank(net, mode) for mode in (True, False)]
    suites, measured_ranks = [], []
    for index, equal in enumerate((True, False)):
        trial = design(net, equal)
        points = trial[0]
        regular, attained = measured(net, points)
        require(regular == len(set(points)) == len(points) == attained[index]
                == correct[index], ('failed design', net.m, net.h, net.F.q, index))
        require(all(a <= b for a, b in zip(attained, correct)), 'rank too high')
        suites.append(trial)
        measured_ranks.append(attained)
    return correct, suites, measured_ranks


def main():
    print("Same state equations and gain counts, m=h=8, F4")
    print("Interleaved labels (one-based):", WORD)
    net = Network(8, 8, Field(4))
    words = {'grouped': net.labels[10:], 'cyclic': cyclic(net),
             'interleaved': [int(c)-1 for c in WORD]}
    all_suites = {}
    print("All rank pairs are [equal input, u only].")
    for name, word in words.items():
        configure(net, word)
        correct, suits, attained = test_case(net)
        all_suites[name] = suits
        print(name, 'attainable dimensions', correct)
        for mode, trial, dims in zip(('equal', 'u only'), suits, attained):
            pts, size, probes, widths = trial
            print(f'  {mode} design: {len(pts)} settings, ranks {dims}, '
                  f'{size} monomials, {probes} prefix probes, widths {widths}')

    # Reuse exactly the same 64 settings across all three arrangements
    # and both inputs, then verify the archived design against regeneration.
    points = all_suites['interleaved'][1][0]
    require(len(points) == 64, 'full calibration expected')
    data = 'y1,y2,y3,y4,y5,y6,y7,y8\n' + ''.join(
        ','.join(map(str, pt))+'\n' for pt in points)
    if CSV.exists():
        require(CSV.read_text() == data, 'CSV differs')
    else:
        with CSV.open('x') as out:
            out.write(data)
    print("Same 64 settings over F4, directly solving both drives")
    for name, word in words.items():
        configure(net, word)
        reg, dims = measured(net, points)
        require(reg == 64, 'common regularity')
        print(f'  {name}: {reg} regular, ranks {dims}')

    rng = Random(348175)
    cases = checked = exhaustive = total = 0
    for q, m, h in product((2, 3, 4, 5, 8, 9, 16, 101), (3, 4, 5), (3, 5)):
        F = Binary(q) if q in (8, 16) else Field(q)
        net = Network(m, h, F)
        first, rest = 0, net.labels[m+3:]
        for j in range(3):
            rng.shuffle(rest)
            configure(net, [first] + rest)
            correct, suits, attained = test_case(net)
            cases += 1
            checked += sum(len(t[0]) for t in suits)
            if q**m <= 256:
                regular, exact = measured(net, product(range(q), repeat=m))
                require(exact == correct, 'exhaustive check')
                exhaustive += 1
                total += q**m
    print("Extra permutations: seed 348175, first label 1, three trials per triple")
    print("m in 3,4,5. h in 3,5. q in 2,3,4,5,8,9,16,101.")
    print(f'{cases} trials, {2*cases} minimum designs, {checked} settings with both inputs')
    print(f'{exhaustive} full-grid comparisons, {total} field settings')
    print("PASS")


if __name__ == '__main__':
    main()
