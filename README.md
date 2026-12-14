# Divisibility by 315 in distinct odd covering systems

Michael Stroud · 13 December 2026 · Unrefereed preprint · Review version 1

[Read the 16-page paper](paper.pdf) · [See the theorem with all hypotheses written out](lean/Audit.lean) · [Reproduce the proof](#reproduce-the-proof) · [Download the release](https://github.com/Stroudmj00/odd-coverings-315/releases/tag/review-v1)

**Theorem.** If finitely many residue classes cover all integers and their moduli are pairwise distinct odd integers greater than one, the least common multiple of the moduli is divisible by **315**.

There is no restriction on the sizes of the moduli, the prime powers in them, or the signs of the residues. In particular, at least one modulus must have a factor of 7. It could be a composite modulus. The existence question in [Erdős problem #7](https://www.erdosproblems.com/7) remains open.

[Dai, Li, Li and Yi, Theorem 1.1](https://arxiv.org/abs/2611.15110) gives divisibility by 45. The main additional step here is divisibility by 7, including the case in which 3 itself is a modulus. The Lean proof also derives the remaining factors, so it needs no assumption about the earlier theorem.

## What makes the comparison work

Assume there is no factor of 7. Write each modulus as $3^a5^j v$ with $v$ coprime to 210. After fixing the powers of 3 and 5, multiple original classes can contribute to the same $v$. A convex cost bounds this multiplicity. The same residue choice influences several depths and several linear pieces of that cost. Retaining a common choice across these terms gives a tighter upper bound.

For the tightest of 3,000 comparisons, the following figures use the same weights with exact rational arithmetic. The first two exclude the allowance for omitted terms.

| Choices allowed at this vertex | Upper estimate divided by the threshold |
| --- | ---: |
| One choice per stored price | 0.997332 |
| A separate choice per hinge | 1.075777 |
| One choice per price, with the tail and upward rounding included | 0.997389 |

The strict comparison requires a ratio below 1. These ratios measure the strength of the bounds. They provide no information about the actual density attained by a covering. Section 7.4 and [the comparison script](checks/grouping.py) give the details.

## Reproduce the proof

Use **Lean 4.29.1** with its bundled `leanc` and **Python 3.10 or later**. The proof uses Lean's standard library. The build driver uses only Python's standard library. With a complete toolchain installed, run from the repository root.

```sh
python -B lean/verify.py
```

The [toolchain file](lean/lean-toolchain) selects the version for elan. To use a standalone installation, add `--lean /path/to/lean`. On Windows the equivalent PowerShell 7 command is

```powershell
pwsh -NoProfile -File ./lean/verify.ps1 -RequireComplete
```

The default run builds the Lean sources in a fresh temporary directory, inspects 131 component dependency reports, compiles the arithmetic, evaluates seven tests and checks the final theorem and the expanded statement. It asks Lean for one thread and a 1024 MiB memory setting per Lean invocation. Allow tens of minutes for a full run. The tested platform is 64-bit Windows. The script does not use prebuilt project modules or fetch proof data.

The full run must exit successfully and print

```text
PASS. Every common multiple is divisible by 315. No additional hypotheses.
Axioms: propext, Classical.choice, Quot.sound and exactly seven native_decide checks.
```

For an additional declaration replay in a fresh Lean kernel, add `--replay` or `-Replay` respectively. This still trusts the compiler evaluations. The shorter `--components-only` mode stops at the implication from the arithmetic tests. It is useful for reviewing the mathematics and does not certify the final conclusion.

### Trust and review

- [Statement.lean](lean/Statement.lean) defines coverage on the integers, validity and the least common multiple. [Full315.lean](lean/Full315.lean) proves `Seven.forcesSeven`, `Seven.forces315` and `Seven.common_multiple_315`. [Audit.lean](lean/Audit.lean) checks the common-multiple conclusion with no project definitions in its type.
- [SevenReady.lean](lean/SevenReady.lean) proves the implication from the arithmetic checks to 315. Its axiom report contains only `propext`, `Classical.choice` and `Quot.sound`.
- The complete theorem also relies on Lean's compiler and runtime through **seven** `native_decide` computations. The driver checks the exact names of these dependencies. No additional mathematical axiom, admitted lemma or externally supplied bound on covering systems is used.
- [Proof guide](VERIFICATION.md) · [Lean build transcript](verification/lean.txt) · [Arithmetic cross-checks](verification/arithmetic.txt) · [File checksums](SHA256SUMS.txt)

## Independent arithmetic checks

These commands use arbitrary-precision integers and run separately from Lean. They read the proposed data and calculate the bounds again. No output from them is imported into the proof.

```sh
python -B checks/exterior.py
python -B checks/vertices.py
python -B checks/grouping.py
python -B checks/direct.py
```

The first checks the prime stages, coefficients, compression maps, reserve and diagonal bounds. The second recomputes all 3,000 final inequalities. The third compares two maximizations at one vertex. The fourth enumerates all 21,037,500 paired choices at that vertex without the faster maximization routine. These checks share coefficient data with Lean. The third reuses the second's routines. They offer a second implementation of the arithmetic. The analytic reductions are proved in Lean.

## Review status and attribution

This is an AI-assisted preprint. OpenAI Codex assisted extensively with arguments, software, computations, Lean and writing. The author carried over the five-cell layout and weights from an earlier computer-assisted draft. A [project board entry by Linden (p0253)](https://github.com/Stroudmj00/erdos-7-research/blob/e9798ae02355efa7b40b6427d2f8cea77131b648/BOARD.md) had already reported a candidate argument for the same divisibility conclusion. The calculation here is different. The paper discusses related results by Gokalp and Eriksson. No claim of priority is made.

Feedback on the statement, Sections 6–7, the arithmetic or prior work is welcome through [GitHub issues](https://github.com/Stroudmj00/odd-coverings-315/issues). Formal verification does not establish novelty or replace refereeing.

To typeset the [LaTeX source](paper.tex), run `tectonic paper.tex` in a separate working copy if you want to preserve the released PDF checksum.
