"""Build the 315 proof from sources in an empty directory with Lean 4.29.1.

The default action includes all numerical checks and the expanded statement.
Only the Python standard library and the specified Lean toolchain are used.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
COMPILER_MODULES = set("""
GridCode HighData LowerCode Rows RestoreCode CarryCode TurnCode CloseCode
FlowCode Menus Plans TransferData PriorCode BudgetCode DiagonalData Diagonals
ReserveCode Charges Statement Vertices BankCode CouponCode ChartCode
""".split())
TESTS = ["CubicTest", "GridTest", "ArriveTest", "ReserveTest", "ChartTest"]
FINAL = ["FullNine", "Full315", "Audit"]
BASE = {"propext", "Classical.choice", "Quot.sound"}
SUFFIX = "_evaluation._native.native_decide.ax_1"
NUMERICAL = {"Seven.Grid." + n + SUFFIX for n in
             ("cubic", "grid", "line", "phase", "jobs", "cap")}
NUMERICAL.add("Seven.Five.Check.chart" + SUFFIX)


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def report(log):
    """Handle both one-line and line-wrapped #print axioms results."""
    deps = {}
    pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for name, axioms in re.findall(pattern, log):
        deps[name] = set(re.findall(r"[^,\s]+", axioms))
    return deps


def sources():
    files = sorted(HERE.glob("*.lean")) + sorted((HERE / "data").glob("*.txt"))
    digest = hashlib.sha256()
    for path in files:
        digest.update(path.relative_to(HERE).as_posix().encode() + b"\x00")
        digest.update(path.read_bytes().replace(b"\r\n", b"\n") + b"\x00")
    return digest.hexdigest()


def order():
    """Follow local imports in the noncomputational review, dependencies first."""
    seen = set()
    out = []

    def visit(name):
        if name in seen or name == "Std":
            return
        path = HERE / (name + ".lean")
        require(path.is_file(), "Missing module " + name)
        seen.add(name)
        imports = re.findall(r"^import\s+(\w+)\s*$", path.read_text(encoding="utf8"), re.M)
        for imp in imports:
            visit(imp)
        out.append(name)

    visit("Review")
    require(not seen.intersection(TESTS + FINAL), "The component review imports a numerical proof")
    require(COMPILER_MODULES <= seen, "Incomplete set of executable modules")
    require({p.stem for p in HERE.glob("*.lean")} == seen.union(TESTS, FINAL),
            "Unexpected set of Lean sources")
    return out


def build(args, work):
    begin = time.monotonic()
    env = os.environ.copy()
    env.update(LEAN_PATH=str(work), LEAN_NUM_THREADS="1", LEAN_SRC_PATH=str(HERE))

    def run(argv):
        result = subprocess.run(argv, cwd=HERE, env=env, encoding="utf8", errors="replace",
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            print(result.stdout)
            raise RuntimeError(f"{argv[0]} failed with exit code {result.returncode}")
        return result.stdout.strip()

    first = shutil.which(args.lean)
    require(first, "Cannot find Lean. Use --lean PATH to specify its executable.")
    # Resolve elan shims in the directory containing the pinned lean-toolchain.
    prefix = Path(run([first, "--print-prefix"]).splitlines()[-1])
    tools = prefix / "bin"
    env["PATH"] = os.pathsep.join([str(work), str(tools), env.get("PATH", "")])
    exe = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + exe)
    cc = tools / ("leanc" + exe)
    version = run([lean, "--version"])
    print(version)
    require("version 4.29.1," in version, "Expected Lean 4.29.1")
    fingerprint = sources()
    print("SHA-256 of named Lean and data sources (LF):", fingerprint, flush=True)
    options = [lean, "-j1", "-M1024", "-s65536", "-DElab.async=false"]
    objects = []
    ext = "dll" if os.name == "nt" else ("dylib" if sys.platform == "darwin" else "so")
    lib = work / ("GridCode." + ext)

    def compile_one(module):
        out = work / (module + ".olean")
        extra = []
        if module in COMPILER_MODULES and not args.components_only:
            c_file = work / (module + ".c")
            objects.append(c_file)
            extra += ["-c", c_file]
        if module in TESTS:
            extra += ["--load-dynlib=" + str(lib)]
        print(f"[{time.monotonic()-begin:7.1f}s] Checking {module}", flush=True)
        log = run(options + extra + ["-o", out, HERE / (module + ".lean")])
        require(out.is_file(), "Missing output of " + module)
        require("sorry" not in log and "error:" not in log, "Incomplete proof in " + module)
        deps = report(log)
        allowed = BASE | NUMERICAL if module in TESTS + FINAL else BASE
        for name, used in deps.items():
            require(used <= allowed, f"Unexpected axioms of {name}: {used-allowed}")
        if log and (module in TESTS + FINAL or module == "Review" or "warning:" in log):
            print(log, flush=True)
        return deps

    for module in order():
        reports = compile_one(module)
    require(len(reports) == 131 and reports.get("Seven.Five.finish") == BASE,
            "Unexpected review reports or dependencies of the main implication")
    print("All 131 component reports passed. The numerical premises remain at this stage.")
    if args.components_only:
        print("COMPONENTS ONLY. The final theorem has not been checked in this run.")
        return

    print("Compiling the arithmetic from the Lean sources in this build", flush=True)
    flags = ["-O3", "-shared"]
    if os.name != "nt":
        flags += ["-fPIC"]
    run([cc, *flags, "-o", lib, *objects])
    require(lib.is_file(), "Missing arithmetic library")
    all_reports = {}
    for module in TESTS + FINAL:
        all_reports.update(compile_one(module))
    for name in ["Seven.forcesSeven", "Seven.forces315", "Seven.common_multiple_315",
                 "publicationCheck315"]:
        require(all_reports.get(name) == BASE | NUMERICAL, "Unexpected dependencies of " + name)
    require(all_reports.get("Seven.Grid.forces_nine") ==
            BASE | {x for x in NUMERICAL if ".Grid." in x}, "Unexpected dependencies of the 9 proof")

    require(fingerprint == sources(), "A Lean source or data file changed during the build")
    print("PASS. Every common multiple is divisible by 315. No additional hypotheses.")
    print("Axioms: propext, Classical.choice, Quot.sound and exactly seven native_decide checks.", flush=True)
    if args.replay:
        print("Replaying the declarations with leanchecker --fresh Audit", flush=True)
        print(run([tools / ("leanchecker" + exe), "--fresh", "-v", "Audit"]))
        print("Fresh kernel replay passed. The seven compiler evaluations remain trusted.")
    print(f"Elapsed seconds: {time.monotonic()-begin:.1f}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean executable, possibly an elan shim")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--components-only", action="store_true",
                      help="Stop at the implication from the finite checks")
    mode.add_argument("--replay", action="store_true",
                      help="Also replay the finished declarations in a fresh Lean kernel")
    args = parser.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf8", errors="replace")
    with tempfile.TemporaryDirectory(prefix="odd315-") as tmp:
        build(args, Path(tmp))


if __name__ == "__main__":
    main()
