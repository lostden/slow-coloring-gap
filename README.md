# The order of the gap in balanced bipartite slow coloring

[Paper](paper/Gap.pdf) · [TeX](paper/Gap.tex) · [Results in Lean](Gap.lean) · [Metadata](formalization.yaml) · [Scores to 12,000](diagonal.csv)

In each round Lister marks uncolored vertices and scores the number marked. Painter colors a nonempty independent subset of the mark. Write $\sigma(G)$ for the total score under optimal play. Our main result is

$$4n-\sigma(K_{n,n})=\Theta\big((n\log^2 n)^{1/3}\big).$$

The second arXiv version of [Mahoney, Puleo and West](https://arxiv.org/pdf/1507.06513v2#page=15) reported a close fit by $\sqrt n+\log_3 n$ through $n=1500$. Their conjecture concerned the leading term. Hehui Wu proved that term, as reported in the [later paper](https://dwest.web.illinois.edu/pubs/slowcol.pdf). We determine the order of the gap. Its leading constant remains undetermined.

## Other results

* For fixed positive integers $p,q$, the gap below $(p+q)^2 n$ on $K_{q^2n,p^2n}$ has the same order.
* For $1\le r\le s$, put $\Delta=r+s+2\sqrt{rs}-\sigma(K_{r,s})$ and $z=\sqrt{s/r}$. With $H_r$ the harmonic sum and $\ell(s)$ the binary length,

$$\max\{s^{1/3}/8192,zH_r/4\}\le\Delta\le
2^{39}(s\ell(s)^2)^{1/3}+z(H_r/4+3/2)+H_r/2.$$

The finite bounds are deliberately conservative. The paper explains how an exponential function of the imbalance, a count of nearby rationals and a piecewise linear approximation lead to the results.

## Proofs

Use [elan](https://github.com/leanprover/elan), Lean 4.35.0 and the pinned Mathlib version. In the repository root run

~~~sh
lake exe cache get
lake build Gap
lake env leanchecker --verbose Gap
~~~

[Gap.lean](Gap.lean) prints the axiom dependencies of seven targets. All use only propositional extensionality, classical choice and quotient soundness. The solution contains no proof holes. [Challenge.lean](Challenge.lean) is a separate statement file for the verification pipeline. It has seven intentional placeholders and no solution module imports it. Building this separate file gives expected warnings. [comparator.json](comparator.json) identifies the targets.

| Result | File | Declaration |
| --- | --- | --- |
| Balanced gap | [Order](Gap/Order.lean) | Gap.balanced_order |
| Rational-square aspect ratios | [Squares](Gap/Squares.lean) | Gap.square_order |
| Uniform cube-root lower bound | [Universal](Gap/Universal.lean) | Gap.universal |
| Harmonic and upper bounds | [Uniform](Gap/Uniform.lean) | Gap.uniform |

[Size](Gap/Size.lean) relates the full vertex game to the two counts. [Painter](Gap/Painter.lean) and [Tangent](Gap/Tangent.lean) give the exponential estimates. [Tail](Gap/Tail.lean), [Widths](Gap/Widths.lean) and [Transport](Gap/Transport.lean) lead to the double induction in [Lister](Gap/Lister.lean). [Discount](Gap/Discount.lean) handles arbitrary ratios. The theorem statements use cubes and the binary length. Conversion of finite bounds to asymptotic notation is an informal consequence.

## Exact computations

The C99 program uses a monotone threshold search for both replies. It allocates about 275 MiB and may take a few minutes. Compile with an optimizing compiler. The output contains all diagonal scores and gaps from 1 to 12,000.

~~~sh
cc -O3 -std=c99 diagonal.c -o diagonal
./diagonal > reproduced.csv
python verify.py
~~~

The optional compiler flag `-DHEADERLESS_CRT` is for the Windows Lean compiler without system headers. The only C library call is printf. Compare the rows of reproduced.csv with [diagonal.csv](diagonal.csv) allowing for platform line endings.

The standard-library Python program checks the stored table, computes all 90,000 pairs of positive part sizes through 300 by a separate monotone-crossing algorithm, and compares with direct maximization and minimization through 36. The first error above two points for the old fit is at 1,700. The paper's figure samples the stored gap every 50 steps. Logs and cube roots in the numerical illustration are floating point. The proofs use none of these computations.

## Provenance and licenses

Manas Agarwal directed this research. OpenAI Codex (GPT-6) chose the questions, searched the literature, developed the arguments, wrote the code and proofs, and drafted the manuscript. This preprint has not undergone peer review.

The game definitions and preliminary estimates are adapted under Apache 2.0 from [Slow coloring of complete bipartite graphs with one fixed part](https://github.com/lostden/slow-coloring-bipartite/tree/v1.0.0). The 14 adapted modules are Game, Value, Join, Opening, Rise, Rate, Scale, Round, Lower, Weights, Bipartite, Loss, Window and Deficit. They use the Gap namespace here. The remaining modules give the new estimates.

The source code is licensed under [Apache 2.0](LICENSE). The paper and its TeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
