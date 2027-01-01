"""Reproduce the certificates and validate both distributions offline."""
import csv
from pathlib import Path
import os
import sys
from tempfile import TemporaryDirectory
import subprocess

root=Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Use a standard Python interpreter with assertions enabled.")

def check(name,*args):
    out=subprocess.check_output(
        [sys.executable,str(root/(name+".py")),*args],cwd=root,text=True)
    if out!=(root/(name+".txt")).read_text():
        raise RuntimeError(name+" output differs")
    print(name,"verified",flush=True)

check("polynomial")
check("simple","--wide")
check("terminal")
check("odd")
check("bound")
check("tablecheck")
check("summary")
check("recheck")

def check_csv():
    with (root / "joint.csv").open(newline="") as src, \
            (root / "Anzis-Binary-Joint-Ranks.csv").open(newline="") as public:
        counts, expanded = csv.reader(src), csv.reader(public)
        next(counts)
        assert next(expanded) == [
            "field_order", "pair_count", "width", "prescription", "rank_residue_2",
            "rank_residue_3", "row_intersection_dimension", "combined_rank",
            "combined_corank", "prefix_rank", "last_row_dependent",
            "normalized_input_count", "total_normalized_inputs", "probability",
        ]
        rows = 0
        for raw, details in zip(counts, expanded, strict=True):
            r, a, b, k, h, w = map(int, raw)
            total = 8**r
            assert list(map(int, details[:-1])) == [
                2, r, 2*r, 2*r-2, a, b, a+b-k, k, 2*r-k, h, int(h == k), w, total,
            ]
            assert float(details[-1]) == w / total
            rows += 1
        print(f"Verified {rows} rows in the expanded binary distribution.", flush=True)

check_csv()

if "--enumerate" in sys.argv:
    with TemporaryDirectory() as work:
        dest=Path(work)/"histogram"
        subprocess.run(["g++","-std=c++17","-O3","-fopenmp",str(root/"histogram.cpp"),
                        "-o",str(dest)],check=True)
        env=dict(os.environ)
        env.setdefault("OMP_NUM_THREADS","7")
        table=subprocess.check_output([str(dest),"10"],text=True,env=env)
        if table!=(root/"joint.csv").read_text():
            raise RuntimeError("Different joint counts")
        print("All ten joint count tables reproduced.",flush=True)
