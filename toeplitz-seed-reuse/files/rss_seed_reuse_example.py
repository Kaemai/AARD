#!/usr/bin/env python3
"""A worked application of the Toeplitz seed-reuse rule: the hash that network cards use to spread
connections over receive queues (receive-side scaling, RSS).  Plain Python 3, no packages; about a minute.

The RSS hash of a connection is a 32-bit Toeplitz hash over F_2 of its addresses and ports, with a secret
key that stays fixed; the low bits of the hash choose the queue.  In the notation of the proof the seed t is
the key, S[i][j] = t[i+j], the inputs are the connections, and k is the number of queue bits.  Here k = 7
(128 queues) and m = 96 (IPv4 addresses and TCP ports).  Probabilities are over a uniformly random key.

 0  The hash below reproduces the published verification values, and equals the matrix of the proof.
 1  Random connections: the exact probability that N of them get independent, uniform queue numbers
    (Theorem 8), and the largest N for which that can happen (Theorem 5).
 2  Connections that differ only in the source port: the same two answers for a 16-bit window.
 3  A block of 16 consecutive source ports: the exact probability that all share one queue (Theorem 1(i)).
 4  Three connections with a hidden relation: every pair is exactly independent, yet given the queues of
    two of them the third is confined to 16 of the 128 queues, for every key (Theorem 1 and Proposition 2).
"""
import random
import socket
import struct
from fractions import Fraction

KEY = bytes([0x6d, 0x5a, 0x56, 0xda, 0x25, 0x5b, 0x0e, 0xc2, 0x41, 0x67, 0x25, 0x3d, 0x43, 0xa3, 0x8f, 0xb0,
             0xd0, 0xca, 0x2b, 0xcb, 0xae, 0x7b, 0x30, 0xb4, 0x77, 0xcb, 0x2d, 0xa3, 0x80, 0x30, 0xf2, 0x0c,
             0x6a, 0x42, 0xb7, 0x3b, 0xbe, 0xac, 0x01, 0xfa])      # the key of the published verification suite
M, K = 96, 7


def bits(b):
    return [(byte >> (7 - i)) & 1 for byte in b for i in range(8)]


def rss(key, data):
    """The reference algorithm: for each input bit from the left, if it is set, xor in the leftmost 32 bits
    of the key; then shift the key left by one."""
    kb, out = bits(key), 0
    for j, bit in enumerate(bits(data)):
        if bit:
            window = 0
            for i in range(32):
                window = (window << 1) | kb[j + i]
            out ^= window
    return out


def poly(data):                       # input bit j (from the left) is the coefficient of x^j
    return sum(1 << j for j, b in enumerate(bits(data)) if b)


def unpoly(u):
    out = bytearray(12)
    for j in range(96):
        if (u >> j) & 1:
            out[j // 8] |= 1 << (7 - j % 8)
    return bytes(out)


def queue_fast(keybits, u):
    """Queue number (7 low bits of the hash) from the key as an integer (bit p = key bit p) and the input polynomial."""
    q = 0
    for i in range(K):                # output bit i of the proof is hash bit 25 + i from the left
        q = (q << 1) | (bin((keybits >> (25 + i)) & u).count('1') & 1)
    return q


def rank2(rows):                      # rank over F_2 of rows given as integers
    basis, r = {}, 0
    for v in rows:
        while v:
            h = v.bit_length() - 1
            if h in basis:
                v ^= basis[h]
            else:
                basis[h] = v
                r += 1
                break
    return r


def D(us, k=K):                       # rank of the shifted inputs x^i u, i < k
    return rank2([u << i for u in us for i in range(k)])


def theorem8(m, k, d):                # probability that d random inputs of length m are jointly uniform at output length k
    if (d - 1) * k > m - 1:
        return Fraction(0)
    p = Fraction(1)
    for i in range(d):
        p *= 1 - Fraction(1, 2 ** (m + i - (d - 1) * k))
    return p


def show(data):
    sp, dp = struct.unpack('>HH', data[8:12])
    return '%s:%d -> %s:%d' % (socket.inet_ntoa(data[0:4]), sp, socket.inet_ntoa(data[4:8]), dp)


def tcp4(src, sport, dst, dport):
    return socket.inet_aton(src) + socket.inet_aton(dst) + struct.pack('>HH', sport, dport)


def pmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def pdivmod(a, b):
    q = 0
    while a and a.bit_length() >= b.bit_length():
        s = a.bit_length() - b.bit_length()
        q ^= 1 << s
        a ^= b << s
    return q, a


def egcd(a, b):                       # g, p, q with p a + q b = g
    p0, q0, p1, q1 = 1, 0, 0, 1
    while b:
        qq, r = pdivmod(a, b)
        a, b = b, r
        p0, p1 = p1, p0 ^ pmul(qq, p1)
        q0, q1 = q1, q0 ^ pmul(qq, q1)
    return a, p0, q0


def main():
    rng = random.Random(2026)
    fails = 0

    # ---- 0
    a = rss(KEY, tcp4('66.9.149.187', 2794, '161.142.100.80', 1766))
    b = rss(KEY, socket.inet_aton('66.9.149.187') + socket.inet_aton('161.142.100.80'))
    same = True
    for _ in range(100):
        key = bytes(rng.randrange(256) for _ in range(40))
        data = bytes(rng.randrange(256) for _ in range(12))
        t, u, h = bits(key), bits(data), rss(key, data)
        same &= [sum(t[i + j] & u[j] for j in range(96)) & 1 for i in range(32)] == [(h >> (31 - i)) & 1 for i in range(32)]
        same &= queue_fast(sum(1 << p for p, x in enumerate(t) if x), poly(data)) == h & 0x7f
    ok = (a, b) == (0x51ccc178, 0x323e8fc2) and same
    fails += not ok
    print('0  published values reproduced (%08x, %08x), and hash bit i = sum_j t[i+j] u[j]: %s' % (a, b, ok))

    # ---- 1
    print('1  N random connections get exactly independent, uniform queue numbers with probability')
    for n in (10, 12, 13, 14, 15):
        p = theorem8(M, K, n)
        print('     N = %2d: %s' % (n, 'never (7 N exceeds 96 + 6)' if p == 0 else '%.6f  (1 - %.1e)' % (float(p), float(1 - p))))
    trials = 20000
    good = sum(D([rng.getrandbits(M) for _ in range(14)]) == 14 * K for _ in range(trials))
    p14 = float(theorem8(M, K, 14))
    ok = abs(good / trials - p14) < 4 * (p14 * (1 - p14) / trials) ** 0.5
    fails += not ok
    print('     check: %d of %d sampled sets of 14 have full rank (%.4f; formula %.4f): %s' % (good, trials, good / trials, p14, ok))

    # ---- 2
    print('2  Connections that differ only in the source port: the queue numbers of N of them are exactly independent')
    for n in (2, 3, 4, 5):
        p = theorem8(16, K, n - 1)
        print('     N = %d: %s' % (n, 'never (7 (N - 1) exceeds 16 + 6)' if p == 0 else '%.4f' % float(p)))
    trials = 20000
    good = sum(D([rng.getrandbits(16) for _ in range(3)]) == 3 * K for _ in range(trials))
    p4 = float(theorem8(16, K, 3))
    ok = abs(good / trials - p4) < 4 * (p4 * (1 - p4) / trials) ** 0.5
    fails += not ok
    print('     check: %d of %d sampled sets of 4 ports have full rank (%.4f; formula %.4f): %s' % (good, trials, good / trials, p4, ok))

    # ---- 3
    flows = [tcp4('192.0.2.17', 40000 + i, '198.51.100.5', 443) for i in range(16)]       # 40000 is a multiple of 16
    diffs = [poly(flows[1 << j]) ^ poly(flows[0]) for j in range(4)]
    d16 = D(diffs)
    hits, keys = 0, 200000
    us = [poly(f) for f in flows]
    for _ in range(keys):
        kb = rng.getrandbits(320)
        q0 = queue_fast(kb, us[0])
        hits += all(queue_fast(kb, u) == q0 for u in us[1:])
    expect = keys / 2 ** d16
    ok = d16 == 10 and abs(hits - expect) < 4 * expect ** 0.5
    fails += not ok
    print('3  Source ports 40000 to 40015: rank of the shifted differences is %d, against 28 for independent hashing;' % d16)
    print('     all 16 on one queue with probability 2^-%d (independent queue numbers: 2^-105).' % d16)
    print('     check with the hash: %d of %d random keys (expected %.0f): %s' % (hits, keys, expect, ok))

    # ---- 4
    f = (0b10011, 0b11001, 0b01011)   # x^4+x+1, x^4+x^3+1, x^3+x+1: coprime, none of them a constant
    g, p0, q0 = egcd(f[0], f[1])
    assert egcd(g, f[2])[0] == 1
    s1 = (pdivmod(f[1], g)[0], pdivmod(f[0], g)[0], 0)          # two generators of the relations of f
    s2 = (pmul(p0, f[2]), pmul(q0, f[2]), g)

    def plain(data):                  # ordinary-looking addresses and ports
        return all(1 <= data[i] <= 223 and data[i] not in (10, 127) for i in (0, 4)) and all(struct.unpack('>HH', data[8:12]))
    while True:
        h1, h2 = rng.getrandbits(88), rng.getrandbits(88)
        us = [pmul(h1, s1[i]) ^ pmul(h2, s2[i]) for i in range(3)]
        if any(u == 0 or u.bit_length() > M for u in us) or not all(plain(unpoly(u)) for u in us):
            continue
        pairs = [D([us[i], us[j]]) for i, j in ((0, 1), (0, 2), (1, 2))]
        if pairs == [14, 14, 14] and rank2(us) == 3:
            break
    dt = D(us)
    rels = [[pmul(h, fl) for fl in f] for h in (1, 2, 4)]       # the relations of degree below 7: h f with deg h < 3

    def broken(qs):                   # does some relation fail?  output bit i of a connection is bit 6 - i of its queue number
        return any(sum(((rel[l] >> i) & 1) & ((qs[l] >> (6 - i)) & 1) for l in range(3) for i in range(K)) & 1 for rel in rels)
    seen, viol, keys = {}, 0, 400000
    for _ in range(keys):
        kb = rng.getrandbits(320)
        qs = [queue_fast(kb, u) for u in us]
        viol += broken(qs)
        seen.setdefault((qs[0], qs[1]), set()).add(qs[2])
    sizes = sorted({len(v) for v in seen.values()})
    slow = all(not broken([rss(key, unpoly(u)) & 0x7f for u in us])
               for key in (bytes(rng.randrange(256) for _ in range(40)) for _ in range(300)))
    ok = dt == 18 and viol == 0 and slow and len(seen) == 128 * 128 and max(sizes) == 16
    fails += not ok
    print('4  Three connections with a hidden relation:')
    for name, u in zip('ABC', us):
        print('     %s  %s' % (name, show(unpoly(u))))
    print('     rank for each pair %s of 14: any two queue numbers are exactly independent.' % pairs)
    print('     rank for the three %d of 21: three parity equations tie the queue numbers together for every key.' % dt)
    print('     check with the hash: %d violations in %d random keys; all %d queue pairs for A and B occur;' % (viol, keys, len(seen)))
    print('     given the queues of A and B, C was seen on at most %d queues (the rule says exactly 16 of 128): %s' % (max(sizes), ok))
    example = [c for c in range(128) if not broken([5, 9, c])]
    print('     for example, A on queue 5 and B on queue 9 leave C the queues %s' % example)
    print('RESULT: every check passed' if not fails else 'RESULT: %d CHECKS FAILED' % fails)
    return 1 if fails else 0


if __name__ == '__main__':
    raise SystemExit(main())
