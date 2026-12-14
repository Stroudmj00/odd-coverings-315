# Reading and checking the 315 proof

Start with [Audit.lean](lean/Audit.lean). It uses a finite list of pairs `(m,a)` with a natural modulus and a signed integer residue. The types of the theorem's hypotheses and conclusion use only standard Lean definitions. In particular, it asks for divisibility of **any** common multiple. Taking the least common multiple gives the result in the paper.

The package contains 165 Lean source files. These are useful entry points for review. The module links lead to the relevant reductions or their final assembly.

| Paper | Question | Lean entry points |
| --- | --- | --- |
| §1 | What does a covering mean, and how is its period defined? | [Statement](lean/Statement.lean), [Full315](lean/Full315.lean), [Audit](lean/Audit.lean) |
| §2.1 | Why do compatible residues induce a cover after removing one prime? | [Sections](lean/Sections.lean), [Deficit](lean/Deficit.lean), [Preserve](lean/Preserve.lean) |
| §2.2 | Why is there a uniform estimate beyond the largest prime used by the program? | [PrimeBlocks](lean/PrimeBlocks.lean), [FarBound](lean/FarBound.lean), [ExteriorTail](lean/ExteriorTail.lean) |
| §2.3 | How can the diagonal be enlarged without losing necessity for arbitrarily large lists? | [Catalogue](lean/Catalogue.lean), [Minorant](lean/Minorant.lean), [Inflation](lean/Inflation.lean), [Spread](lean/Spread.lean) |
| §§3.1–3.2 | How do the pure and mixed prices change under insertion? | [Endpoint](lean/Endpoint.lean), [Young](lean/Young.lean), [Transport](lean/Transport.lean), [Projection](lean/Projection.lean), [GridFill](lean/GridFill.lean) |
| §3.3 | Which coefficients are retained together? | [Packs](lean/Packs.lean), [Carry](lean/Carry.lean), [Close](lean/Close.lean), [Allocate](lean/Allocate.lean) |
| §4 | Why do finite menu tests bound unbounded counts at 13 and 11? | [LocalTest](lean/LocalTest.lean), [MenuLocal](lean/MenuLocal.lean), [Purchase](lean/Purchase.lean), [Coverage](lean/Coverage.lean), [CutPrice](lean/CutPrice.lean) |
| §5 | How do arbitrary systems yield the five cells and their survivor weights? | [Fibers](lean/Fibers.lean), [Slots](lean/Slots.lean), [Vertices](lean/Vertices.lean), [Region](lean/Region.lean) |
| §6 | What enforces the same choices at different heights? | [QuinarySum](lean/QuinarySum.lean), [SharedChoice](lean/SharedChoice.lean), [EntryFee](lean/EntryFee.lean), [JointFee](lean/JointFee.lean), [Partner](lean/Partner.lean) |
| §7 | Where are omitted terms bounded and actual costs compared to the integer table? | [TailLimit](lean/TailLimit.lean), [ChartCode](lean/ChartCode.lean), [Combined](lean/Combined.lean), [AllFees](lean/AllFees.lean), [Surplus](lean/Surplus.lean) |
| §8 | Why are the extra factors 3, 5 and 9 forced? | [Primes](lean/Primes.lean), [Nine](lean/Nine.lean), [Diagonals](lean/Diagonals.lean), [Bridge](lean/Bridge.lean), [NineReady](lean/NineReady.lean) |
| §9 | Where do the arithmetic checks enter the proof? | [SevenReady](lean/SevenReady.lean), [FullNine](lean/FullNine.lean), [Full315](lean/Full315.lean) |

## What is finite

The prime scan up to $2^{24}$ is an intermediate estimate. The dyadic bound above it is proved for arbitrary heights. The limits of 226 in the reserve, 18 in the last mixed depth and 160 in the diagonal calculation also have uniform continuation bounds. None is a limit on a possible covering.

The proof at 7 begins by assuming every modulus is prime to 7. The exterior comparison provides a necessary price with a constant term, 270 groups of hinges, 225 single hinges and a bounded residual family. A covering would force an integrated charge at least as high as the available weighted area. Grouping allows the opposite strict inequality to be checked at all 3,000 vertices. The two-branch contradiction for 9 is separate. Its final upper sum is 1,951,090 millionths, below the threshold of 2,000,000 millionths. The change of digits in [Compress](lean/Compress.lean) and [Primes](lean/Primes.lean) derives the factors 3 and 5 from the universal result at 7.

## Seven computations

The formal implication [`Seven.Five.finish`](lean/SevenReady.lean) takes two premises, `Grid.Confirmed` and `Five.Check.test = true`. The following arithmetic evaluations discharge them. Each name below has the suffix `._native.native_decide.ax_1` in the dependency report.

| Evaluation | Check | Module |
| --- | --- | --- |
| `Seven.Grid.cubic_evaluation` | Cubic estimate from $2^{24}$ to $2^{20}$ | [CubicTest](lean/CubicTest.lean) |
| `Seven.Grid.grid_evaluation` | Prime steps above 211 and upper endpoints | [GridTest](lean/GridTest.lean) |
| `Seven.Grid.line_evaluation` | Supporting lines for every proposed endpoint | [GridTest](lean/GridTest.lean) |
| `Seven.Grid.phase_evaluation` | Transported arrays and both grids down through 17 | [ArriveTest](lean/ArriveTest.lean) |
| `Seven.Grid.jobs_evaluation` | Both compression maps and the plans for 13 and 11 | [ArriveTest](lean/ArriveTest.lean) |
| `Seven.Grid.cap_evaluation` | Remainder bounds and diagonal entries | [ReserveTest](lean/ReserveTest.lean) |
| `Seven.Five.Check.chart_evaluation` | Slope bound, tail cutoff and every final vertex | [ChartTest](lean/ChartTest.lean) |

The dependency test uses the actual `#print axioms` reports. It checks the three standard axioms and six numerical dependencies for the proof of 9, and the three standard axioms and all seven numerical dependencies for 7, 315 and the expanded theorem. The source-level proof implication has only the three standard axioms. Replaying the declarations with `leanchecker` still accepts the numerical axioms. The compiler and runtime are part of the trust assumption.

## Certificate data

All data are text. Integer price coefficients use denominator $10^{18}$, except for the explicitly rounded diagonal table in millionths. Each row of coefficients represents the nonnegative combination of $(n-t)_+$ in increasing order of $t$, starting at 1.

| Input | Meaning |
| --- | --- |
| [GridCode](lean/GridCode.lean), [HighData](lean/HighData.lean) | Proposed threshold schedule and upper grid just before the insertion of 211. |
| [computed17](lean/data/computed17.txt) | Two rows of 1,793 bounds followed by 992 rows of 45 coefficients. The proof recalculates them. The subsequent steps retain the first 25 coefficients. |
| [map17](lean/data/map17.txt), [clients](lean/data/clients.txt) | For each incoming shape, a list of zero-based destination indices alternating with integer shares. The first compression has 331 outputs. |
| [steps](lean/data/steps.txt) | Starting constant, then two lines per prime, giving the three scalar constants and the multiplier vector with an unused entry at zero. |
| [goods13](lean/data/goods13.txt), [goods11](lean/data/goods11.txt) | Four outgoing vectors per incoming vector, followed by the new pure vector. |
| [z13](lean/data/z13.txt), [z11](lean/data/z11.txt) | Local allowances by input vector and endpoint, also with a zero slot. |
| [map11](lean/data/map11.txt), [bundles](lean/data/bundles.txt) | Second compression map and its 270 output shapes. |
| [reserve](lean/data/reserve.txt), [DiagonalData](lean/DiagonalData.lean) | Additional constant and 225 single hinges, then the separate 160 diagonal bounds with a leading zero. |
| [Charges](lean/Charges.lean) | Twelve layouts and five integer weights per layout. The 3,000 costs are computed in the proof. |

## Reproduction records

The [build driver](lean/verify.py) compiles in an empty directory from the imports of [Review.lean](lean/Review.lean), then compiles the five test modules and the three final modules. Its temporary shared library is built from the Lean-generated C code. The final declarations are checked without loading that library directly. See [the build transcript](verification/lean.txt) and [the second arithmetic implementation's results](verification/arithmetic.txt).

For a direct audit of the most restrictive vertex, run `python -B checks/direct.py`. This small program uses the five explicit cell sizes, recomputes integer rewards from the coefficients and tries all 50 by 50 pairs for every price and partner column. It does not use the faster routine in `checks/vertices.py`.

The [file manifest](SHA256SUMS.txt) covers the release files aside from itself. On systems with GNU coreutils, run `sha256sum -c SHA256SUMS.txt` in the extracted folder. On Windows, run `python -B checks/manifest.py`. The manifest detects byte changes. The proof can be checked independently of it using [the reproduction commands](README.md#reproduce-the-proof).

The aggregate source hash at the top of the Lean transcript checks that the inputs stay fixed during one build. The driver sorts paths using the host system’s ordering, so the aggregate can differ across platforms. The Windows transcript starts with `a085cdbb`. Case-sensitive sorting gives `42907900` for the same files. Use the individual SHA-256 digests in the manifest to compare copies across systems.
