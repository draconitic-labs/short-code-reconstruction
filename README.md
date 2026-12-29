# Reconstruction with short codes

Can a learner match the accuracy of the best *k* centres if it has extra bits for each data point? For polynomially many statistical queries, the answer can be **no** even with a learned decoder and arbitrary computation.

[Read the nine-page proof](short.pdf) · [Lean theorem](Gain/Main.lean) · [Formal statements and scope](Formal.md)

Fix an integer $q \ge 0$. For odd $m \ge 8q+7$ set

$$d=2^{16m^2}, \qquad k=d+1, \qquad \varepsilon=1/d.$$

A learner may use up to $d^q$ adaptive queries of tolerance $1/d^q$. For some law on the unit sphere and one legal oracle, its probability of getting within $1/d$ of optimal squared error is at most $2/d$. This holds even with up to $\exp(4^m/32)$ reconstruction words including the origin. The bit allowance eventually exceeds any fixed polynomial in $\log d$.

The construction hides useful centres in independent blocks of signs. A correction to a biased product distribution cancels its first *m* Fourier levels. The corrected distribution still contains enough of the original product distribution to reward a decoder that knows the hidden signs.

## What about ordinary samples?

- For a **fixed decoder**, even a learner given the exact law needs a large total message. Appendix A and [`advice_bound`](Gain/Advice.lean) quantify the trade between bits sent after training and bits per point.
- For a **learned decoder**, Sections 6 and 7 bound low-degree tests on raw samples and learners whose evaluated gain has low degree. The [Hazan–Livni question](https://proceedings.mlr.press/v75/hazan18a.html) for unrestricted efficient sample algorithms remains open here.

## Check the proofs

Use [Elan](https://github.com/leanprover/elan) with the pinned Lean 4.36.0 toolchain. From this directory run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker --fresh Gain
```

The audit lists the axioms used by twelve results. The expected set is `propext`, `Classical.choice` and `Quot.sound`. A second replay option is `lake env leanchecker-paranoid --fresh Gain`.

For small exact examples run `python3 check.py` with Python 3.10 or newer. This needs only the standard library. It checks four small cubes, including all 262,144 sign patterns in the largest, and 38 sets of integer parameters.

To rebuild the [paper](short.tex), run `pdflatex short.tex` twice with a TeX Live installation containing Latin Modern and TeX Gyre.
