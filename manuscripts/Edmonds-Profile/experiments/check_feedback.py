#!/usr/bin/env python3
"""Exact checks for the repeated-gain feedback example, Python 3.10+.

Block labels 1,...,m in the text are indexed by 0,...,m-1 here.
Sparse rows use integer field encodings. In a quadratic extension a+b*r
is encoded by a+p*b, where r^2+r+1=0 over F2 and r^2+1=0 over F3.
No numerical rank tolerance or random rank algorithm is used.
"""

from itertools import product
from random import Random


def require(test, detail):
    if not test:
        raise AssertionError(detail)


class Field:
    def __init__(self, q):
        require(q in (2, 3, 4, 5, 7, 9, 11, 13, 17, 101), q)
        p = {4: 2, 9: 3}.get(q, q)
        self.q = q
        self.p = p

        def add(x, y):
            return ((x % p + y % p) % p) + p * ((x // p + y // p) % p)

        def mul(x, y):
            b, a = divmod(x, p)
            d, c = divmod(y, p)
            return (a*c - b*d) % p + p * ((a*d+b*c-int(q == 4)*b*d) % p)

        self.add = [[add(i, j) for j in range(q)] for i in range(q)]
        self.mul = [[mul(i, j) for j in range(q)] for i in range(q)]
        self.neg = [row.index(0) for row in self.add]
        self.inv = [None] + [row.index(1) for row in self.mul[1:]]

    def power(self, x, k):
        a = 1
        for _ in range(k):
            a = self.mul[a][x]
        return a


def eliminate(rows, n, F, solve=False):
    """Sparse row reduction. For solve=True, column n is an appended RHS."""
    add, mul, neg = F.add, F.mul, F.neg
    pivot, det, parity, mask = {}, 1, 0, 0
    for source in rows:
        row = source.copy()
        while row:
            j = min(row)
            if j == n:
                break
            c = row[j]
            if j not in pivot:
                inv = mul[F.inv[c]]
                pivot[j] = {k: inv[v] for k, v in row.items()}
                det = mul[det][c]
                parity ^= (mask >> (j+1)).bit_count() & 1
                mask |= 1 << j
                break
            scale = mul[neg[c]]
            for k, v in pivot[j].items():
                value = add[row.get(k, 0)][scale[v]]
                if value:
                    row[k] = value
                else:
                    row.pop(k, None)
    if len(rows) != n or len(pivot) != n:
        det = 0
    elif parity:
        det = neg[det]
    answer = None
    if solve and det:
        answer = [0] * n
        for j in reversed(range(n)):
            row = pivot[j]
            v = row.get(n, 0)
            for k, b in row.items():
                if j < k < n:
                    v = add[v][neg[mul[b][answer[k]]]]
            answer[j] = v
    return len(pivot), det, answer


def rank(rows, n, F):
    return eliminate(rows, n, F)[0]


class Network:
    def __init__(self, m, h, F):
        require(m >= 3 and h >= 3, (m, h))
        self.m, self.h, self.F = m, h, F
        self.n = n = m*h
        # State indices are u,p,v,q,w_3,...,w_m,H_1,...,H_K.
        u, a, v, b, w, first = 0, 1, 2, 3, m+1, m+2
        labels = [0, 0, 1, 1] + list(range(2, m))
        labels += [i for i in range(m) for _ in range(h-(2 if i < 2 else 1))]
        require(len(labels) == n, 'wrong state count')
        self.labels = labels
        self.t = {u: 1, v: 1}
        C = [{w: 1, n-1: 1}, {v: 1}, {w: 1}, {u: 1}, {b: 1}]
        C += [{j-1: 1} for j in range(5, w+1)]
        C += [{a: 1, b: F.neg[1]}]
        C += [{j-1: 1} for j in range(first+1, n)]
        self.C = C
        self.output = [(0, v, 1), (1, u, F.neg[1]), (m-1, w, 1)]
        require(rank(C, n, F) == n, 'singular C')

    def pencil(self, y, constant=1):
        """Return the bordered coefficient combination, including its output."""
        n, F = self.n, self.F
        rows = []
        for i, row in enumerate(self.C):
            gain = F.neg[y[self.labels[i]]]
            terms = {j: F.mul[gain][a] for j, a in row.items()} if gain else {}
            if i in self.t and gain:
                terms[n] = gain
            if constant:
                require(i not in terms, 'unexpected diagonal entry')
                terms[i] = constant
            rows.append(terms)
        rows.append({k: F.mul[a][y[i]] for i, k, a in self.output if y[i]})
        return rows

    def closed_numerator(self):
        m = self.m
        return [((0,), {0: 1}), ((1,), {2: 1}),
                ((0, 1), {1: 1, 3: 1})] + [
                    (tuple(range(i)), {i+1: 1}) for i in range(3, m+1)]

    def formal(self):
        """Expand f=Yt+YCf directly, checking each degree against the formula."""
        m, n, F = self.m, self.n, self.F
        terms = {}
        for j, v in self.t.items():
            key = tuple(int(i == self.labels[j]) for i in range(m))
            terms.setdefault(key, {})[j] = v
        coeffs, numerators = [], self.closed_numerator()
        for degree in range(1, n+1):
            expected = {}
            for support, values in numerators:
                k, rem = divmod(degree-len(support), m)
                if not rem and k >= 0:
                    expected[tuple(k+int(i in support) for i in range(m))] = values
            require(terms == expected, ('formal layer', F.q, degree, terms))
            coeffs.extend(terms.values())
            nxt = {}
            for alpha, vec in terms.items():
                for j, row in enumerate(self.C):
                    a = 0
                    for k, v in row.items():
                        a = F.add[a][F.mul[v][vec.get(k, 0)]]
                    if a:
                        label = self.labels[j]
                        beta = alpha[:label]+(alpha[label]+1,)+alpha[label+1:]
                        out = nxt.setdefault(beta, {})
                        out[j] = F.add[out.get(j, 0)][a]
            terms = {key: {i: a for i, a in row.items() if a}
                     for key, row in nxt.items() if any(row.values())}
        r = rank(coeffs, n, F)
        excess = [0] * (self.h+1)
        for mask in range(1 << m):
            outside = [{i: a for i, a in row.items() if not (mask >> self.labels[i]) & 1}
                       for row in coeffs]
            inside = r-rank(outside, n, F)
            for d in range(len(excess)):
                excess[d] = max(excess[d], inside-d*mask.bit_count())
        require(excess == [m+1, 1]+[0]*(self.h-1), ('profile', excess))
        return r, excess

    def numerical(self, y):
        n, F = self.n, self.F
        B = self.pencil(y)
        # Negate the last column for the RHS of Dz=Yt.
        augmented = [row.copy() for row in B[:-1]]
        for i in self.t:
            if n in augmented[i]:
                augmented[i][n] = F.neg[augmented[i][n]]
        rd, detd, z = eliminate(augmented, n, F, solve=True)
        rb, detb, _ = eliminate(B, n+1, F)
        a, b, c = 1, 1, 1
        for x in y:
            a = F.mul[a][x]
        b = F.add[1][F.neg[a]]
        c = F.add[1][F.power(a, self.h-1)]
        require(detd == F.mul[b][c], ('det D', y, detd))
        require(detb == F.mul[F.mul[y[-1]][a]][c], ('det B', y, detb))
        require((rd, rb) == (n-int(not detd), n+int(bool(detb))), ('rank', y))
        if z is None:
            return bool(detb), None
        expected = [0]*n
        for support, vec in self.closed_numerator():
            value = F.inv[b]
            for j in support:
                value = F.mul[value][y[j]]
            for j in vec:
                expected[j] = value
        require(z == expected, ('regular point', y, z))
        output = 0
        for j, v in B[-1].items():
            output = F.add[output][F.mul[v][z[j]]]
        require(F.mul[output][detd] == detb, ('transfer', y))
        return bool(detb), {k: x for k, x in enumerate(z) if x}

    def pure(self, y):
        s = sum(bool(v) for v in y)
        value = rank(self.pencil(y, 0), self.n+1, self.F)
        require(value == self.h*s+int(bool(y[-1])), ('direction rank', y, value))
        return value


def run(q):
    m = h = 8
    F = Field(q)
    net = Network(m, h, F)
    r, excess = net.formal()
    units = [tuple(int(i == j) for i in range(m)) for j in range(m)]
    ranks = [net.pure(y) for y in units]
    points = units[:2]+[tuple(int(i < k) for i in range(m)) for k in range(2,m)]
    if q in (4,5,9):
        points.append(({4:2, 5:2, 9:3}[q],)+(1,)*(m-1))
    basis = [net.numerical(y)[1] for y in points]
    require(all(z is not None for z in basis), 'singular design')
    require(rank(basis, net.n, F) == len(points), 'dependent design')
    rng = Random(8100+q)
    if q in (2,3):
        pure = ((0,)*i+(1,)+tail for i in range(m)
                for tail in product(range(q), repeat=m-i-1))
        tests = product(range(q), repeat=m)
        mode = 'exhaustive'
    else:
        def random_points(start):
            return [tuple(rng.randrange(start, q) for _ in range(m)) for _ in range(96)]
        pure = random_points(1)+[(1,)+pt[1:] for pt in random_points(0)]
        tests = random_points(1)+random_points(0)+points
        mode = 'seeded samples'
    nd = na = reg = full = both = 0
    for y in pure:
        net.pure(y)
        nd += 1
    for y in tests:
        ok, z = net.numerical(y)
        full += ok
        reg += z is not None
        both += ok and z is not None
        na += 1
        if z is not None:
            require(rank(basis+[z], net.n, F) == len(points), 'span at regular point')
    if q in (2,3):
        require(na == q**m and nd == (q**m-1)//(q-1), 'missing examples')
        require(reg == q**m-(q-1)**m and both == 0, 'small-field count')
    print(f'F_{q}, {mode}: rank C={net.n}, gain ranks={ranks}')
    print(f'  Formal layers 1..{net.n}, r={r}, excesses={excess}, P_1=3')
    print(f'  Direction tests={nd}, affine tests={na}, regular={reg}, '
          f'full border={full}, regular and full={both}')
    print(f'  Independent regular responses={len(points)}')
    print('  Settings:', ' '.join(''.join(map(str, y)) for y in points))


def receivers():
    # A distinct receiver i observes (y_i - 1) w_m. Only gains outside
    # {0,1} are candidates. Verify each candidate by the original equations.
    F = Field(4)
    net = Network(8, 8, F)
    n, w = net.n, net.m+1
    add, mul, neg = F.add, F.mul, F.neg
    count = 0
    for y in product((2,3), repeat=8):
        _, z = net.numerical(y)
        v = 1
        for a in y:
            v = mul[v][a]
        outputs = [mul[add[a][neg[1]]][z.get(w,0)] for a in y] if z is not None else []
        success = bool(outputs) and all(outputs)
        require(success == (v != 1), ('receiver criterion', y))
        if y == (2,)*8:
            require(success, 'uniform design')
        count += int(success)
        rows = net.pencil(y)[:-1]
        for gain in y:
            B = rows + [{w: add[gain][neg[1]]}]
            require((rank(B, n+1, F) == n+1) == success, ('receiver rank', y))
    require(count == 170, count)
    print('F_4: 8 receivers, 256 candidate gain settings, 2048 border ranks, '
          f'{count} successful settings including all omega')
    # Exhaustively test the finite-field existence assertion by attainable
    # products, avoiding exponential enumeration of the original dimension.
    total = 0
    for q in (2,3,4,5,9):
        F = Field(q)
        for m in range(3,11):
            attainable = {1}
            for _ in range(m):
                attainable = {F.mul[a][b] for a in attainable for b in range(2,q)}
            for h in range(3,15):
                ok = any(v != 1 and F.power(v,h-1) != F.neg[1] for v in attainable)
                predicted = (q==3 and m%2==1 and h%2==1) or (
                    q>=4 and (q%2==1 or (h-1)%(q-1)!=0))
                require(ok == predicted, ('existence', q, m, h))
                total += 1
    print(f'Attainable-product comparisons: {total}')


if __name__ == '__main__':
    print('Quadratic encodings: 2 in F4 is omega, 3 in F9 is i.')
    for order in (2, 3, 4, 5, 9):
        run(order)
    receivers()
    print('PASS')
