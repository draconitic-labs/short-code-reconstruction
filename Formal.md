# What the kernel checks

The main statements are [`Gain.polynomial_barrier`](Gain/Main.lean) for statistical queries and [`Gain.advice_bound`](Gain/Advice.lean) for a decoder with a finite training message. They are independent. Both work in sign units and quantify over finite uniform seeds.

## Statistical queries

| Parameter | Lean representation |
| --- | --- |
| Block count *r*, block width *D* | Cardinalities of `J` and `I`, fixed by `rows` and `width` |
| Input | `Points J I`, a Boolean at each pair of indices, interpreted as ±1 |
| Ambient dimension *d* | `dim J I`, equal to `ambient m` under these cardinalities |
| Hidden sign shift | `mask u x` |
| Shifted expectation | `shift F u`, using the density relative to uniform signs |
| Output table | `K → Center J I`, scored by `book` with an extra zero word |
| Strategy | `L c` for seed `c : C`. The predicate `Budget (L c) n` bounds its adaptive depth. |

The oracle answers tests bounded in absolute value by one. In [Decision.lean](Gain/Decision.lean) a strategy either stops with a fixed output or requests one test, then uses an arbitrary continuation chosen by the real reply. Earlier stopping is allowed. Randomness can be chosen in advance, for example as a string of independent fair bits. The witness oracle and hidden sign vector exist outside the average over seeds.

The success predicate is that the output table's gain is within one unit of the explicit witness or better. In normalized coordinates each gain unit saves 1/*d* squared error. The witness has *r* words and zero, at most *d* + 1 in total. Thus matching the best *d* + 1 centres to this accuracy implies the checked success predicate. Given a deterministic decoder, each bit string determines one possible reconstruction and a nearest-word encoder minimizes error. Smaller output tables can be padded by zero. These translations to the learning problem are mathematical deductions in the note.

| Proof step | Modules |
| --- | --- |
| Finite averages and Walsh characters | [Mean](Gain/Mean.lean), [Fourier](Gain/Fourier.lean) |
| Uniform upper bound and squared loss | [Uniform](Gain/Uniform.lean) |
| Biased product and recurrence | [Tilt](Gain/Tilt.lean), [Levels](Gain/Levels.lean) |
| Central interval, tails and density floor | [Scalar](Gain/Scalar.lean), [Positive](Gain/Positive.lean) |
| Gain of the witness table | [Witness](Gain/Witness.lean) |
| Second moment of each shifted query | [Query](Gain/Query.lean) |
| Coupling and average success bound | [Decision](Gain/Decision.lean), [Barrier](Gain/Barrier.lean) |
| Explicit powers of two and final theorem | [Scale](Gain/Scale.lean), [Main](Gain/Main.lean) |

## Decoder with a training message

In [Advice.lean](Gain/Advice.lean) let `A` index the *k* support entries, with repetitions allowed. `T` indexes training messages, `K` indexes labels and `C` indexes public seeds. With `z = k d ε`, the conclusion bounds the fraction of seeds for which **any** choice of message and tuple of labels can attain total squared loss at most `z`. This gives (7) on setting the message and label counts to powers of two. Each point in the tuple can be a centre in the comparator. The theorem even permits different labels on repeated points.

## Scope

Theorem 2 and the low-degree learning consequence are proved analytically in the note. The Python script checks the Fourier identities and a few adaptive transcripts on small examples. These examples have separate parameter choices for which it verifies the density floor directly. They do not instantiate the asymptotic dimension formula.
