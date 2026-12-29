"""Finish the degree < 3 elimination for three exceptional blocks.
Input: the nine directed pairs verified by check_couplings.cpp.
Run after that check. No external packages.
"""
from pathlib import Path
from itertools import product
hits={}
for line in Path(__file__).with_name("check_couplings.txt").read_text().splitlines():
    if line.startswith("pair "):
        a,b,p,r=map(int,line.split()[1:])
        assert (a,b) not in hits
        hits[a,b]=r  # p is the incoming edge to the eliminated block a.
assert len(hits)==9 and set(hits)==set(product((3,33,34),repeat=2))

L=[0]
for b in [401,194,100,120]:
    L+=[v^b for v in L]

def nonsingular(blocks):
    basis=[0]*9
    for i in range(3):
        for j in range(3):
            row=sum(((m>>(3*j))&7)<<(3*k) for k,m in enumerate(blocks[i]))
            while row:
                k=row.bit_length()-1
                if not basis[k]:
                    basis[k]=row
                    break
                row^=basis[k]
            else:
                return 0
    return 1

records=[]
for abc in product((3,33,34), repeat=3):
    blocks=[[abc[i] if i==j else hits[abc[i],abc[j]] for j in range(3)] for i in range(3)]
    table=[]
    for mask in range(4096):
        for j in range(3):
            blocks[j][j]=abc[j]^L[(mask>>(4*j))&15]
        table.append(nonsingular(blocks))
    for bit in [1<<i for i in range(12)]:
        for mask in range(4096):
            if mask&bit:
                table[mask]^=table[mask^bit]
    deg=max(j.bit_count() for j,v in enumerate(table) if v)
    records.append(deg)
    assert deg>2
print("Checked all",len(records),"residual triples, degree frequencies",
      {d:records.count(d) for d in sorted(set(records))})
