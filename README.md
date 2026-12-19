# Proper scores and the joint risk frontier of a discrete LMSR

Read [the paper](main.pdf) or [its source](main.tex). The main result is
Theorem 6 in Section 8, proved in [Markets/Joint.lean](Markets/Joint.lean).
The [assumption ledger](assumptions.tsv) maps the 100 Lean theorems to
their hypotheses and economic scope.

## Result

Start at zero with n mutually exclusive unit claims and LMSR depth b > 0.
Each holding is an integer number of ticks from 0 through K. Let H = Kδ.
An exact external offset is sold at a linear probability quote with each
coordinate at most 1/m. The quote is part of the maximization. Set

    Z(d) = 1 + (n − m) exp(−H/b) + (m − 1) exp(−d/b)
    L(d) = b log(n/Z(d))
    A(d) = L(d) − (m − 1)d/m

For integer 2 ≤ m ≤ n, maximize (1 − θ)L + θA by comparing only
d = 0, δ, …, Kδ. Hold H on one state, H − d on m − 1 others and zero
elsewhere. Quote uniformly on these m states. This gives the exact
support value for 0 ≤ θ ≤ 1, including the separate sharp maxima.
At m = 1 the same peak-only trade attains both. Restriction to positive
external prices preserves the supremum. See the paper for the full model.

The maximum state loss is distinct from guaranteed cross-venue profit.
LMSR alone admits no free lunch. For n > 1, unrestricted finite holdings
approach b log n strictly from below. Only the winning coordinate of a
boundary report attains that amount. Discrete bounded maxima are finite
and attained. The tick is a quantity increment, with exact settlement.
The joint formula is the proposed contribution. No priority or independent
referee certification is implied.

## Rebuild

Use Bash, Git, GNU coreutils, Python 3 (standard library), Poppler tools,
Lean and Mathlib 4.33.1, and Tectonic with its cached bundle. The reference
environment uses Python 3.14.8, Tectonic 0.17.0 and bundle index
`6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c`.
Byte identity is tested in that environment. Different fonts, toolchains
or TeX bundles can change the PDF. The cache must contain built packages
at the Git revisions in [lake-manifest.json](lake-manifest.json).

1. Check the distributed files with `sha256sum -c SHA256SUMS.txt`.
2. Run `./build.sh`. It uses the local package symlink or creates it from
   the sibling cache. Elsewhere set `MATHLIB_PACKAGES` to a directory
   containing the pinned package checkouts and compiled Mathlib files.
   Only project modules are compiled. No package update is performed.
3. Run `./reproduce.sh` to build twice in separate empty directories with
   only the inputs and a link to the shared cache. It compares all four
   output files against one another and the distributed files.

The [audit driver](Audit.lean) requests the kernel dependencies of every
project theorem. [audit.py](audit.py) matches the explicit inventory,
ledger and [kernel output](axioms.txt), failing on unapproved dependencies
or missing results. After intentionally changing the theorem inventory,
regenerate the driver with `python3 audit.py generate` and update the ledger.
[verify.py](verify.py) independently evaluates exact integer and fraction
comparisons. See [verification.txt](verification.txt) for counts and witnesses.

## Proof map

| Module | Main content |
| --- | --- |
| [Core](Markets/Core.lean) | Finite Savage equivalences, Bregman regret and forecast bins |
| [Rules](Markets/Rules.lean) | Quadratic, spherical and logarithmic strict propriety |
| [Regular](Markets/Regular.lean) | Extended expectations and regular Savage equivalences |
| [Dual](Markets/Dual.lean) | Compact duality, market axioms, vertex bounds |
| [LMSR](Markets/LMSR.lean) | Log contacts, settlement, supremum, fixed-trade depth |
| [Frontier](Markets/Frontier.lean) | Exact residual, box and grid bounds with witnesses |
| [Joint](Markets/Joint.lean) | Conditional comparison, discrete support formula and crossovers |

The ledger covers mathematical assumptions. The theorem statements are
authoritative for Lean dependencies and quantification. The paper identifies
additional analytic deductions. Bibliographic links appear in Section 12.
