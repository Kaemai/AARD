"""Rebuild all finite certificates and compare them with the enclosed logs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import difflib
import os
import subprocess
import sys

root = Path(__file__).resolve().parent
def run(cmd):
    return subprocess.run(cmd, cwd=root, check=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True).stdout

def verify(work, name):
    stem = "check_" + name
    cpp = root / (stem + ".cpp")
    print("Testing", name, flush=True)
    if cpp.exists():
        exe = str(work / stem)
        subprocess.run([os.environ.get("CXX", "g++"), "-O3", "-std=c++17",
                        str(cpp), "-o", exe], cwd=root, check=True)
        got = run([exe])
    else:
        got = run([sys.executable, str(root / (stem + ".py"))])
    expected = (root / (stem + ".txt")).read_text()
    if got.splitlines() != expected.splitlines():
        print("\n".join(difflib.unified_diff(expected.splitlines(),
                      got.splitlines(), "recorded", "recomputed")))
        raise SystemExit("Output difference in " + stem)
    print("Matched", stem + ".txt", flush=True)

if __name__ == "__main__":
    if sys.version_info < (3,10) or not __debug__:
        sys.exit("Use Python 3.10 or higher with assertions enabled.")
    with TemporaryDirectory() as folder:
        for check in ("couplings", "triples", "scc", "translates", "skew",
                      "border", "windows", "orbit", "extension"):
            verify(Path(folder), check)
    print("All nine logs reproduced.")
