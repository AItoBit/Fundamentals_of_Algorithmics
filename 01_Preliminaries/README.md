# Chapter 1 · Preliminaries

*Fundamentals of Algorithmics* by Gilles Brassard and Paul Bratley · Starts on page 1.

## Lean 4

The proof of `sharp_threshold` uses two consecutive Fibonacci values and the quadratic induction step. The numerical interval in Problem 1.47 describes the normal approximation. The probability of covering the exact discrete distribution is a different quantity.

| Module | Verified results |
| --- | --- |
| [Foundations.lean](Foundations.lean) | Notation, quantifiers, logarithms, irrational powers, new primes and prime decomposition. |
| [Multiplication.lean](Multiplication.lean) | Correctness of the product algorithms and a final-row counterexample for the printed Russian multiplication loop. |
| [Tiling.lean](Tiling.lean) | Tromino tilings with a prescribed missing cell and exact covering multiplicities. |
| [Induction.lean](Induction.lean) | Induction principles, sums, exponential comparisons and the missing overlap in the horse argument. |
| [Constructive.lean](Constructive.lean) | Fibonacci identities, the sharp threshold 11 for the base 3/2 and the exact recursive addition count. |
| [InductiveCosts.lean](InductiveCosts.lean) | Problems 1.31–1.33. Factorial bounds for polynomial overhead and a harmonic majorant for expected cost. |
| [Limits.lean](Limits.lean) | Limit laws, polynomial estimates and growth comparisons. |
| [Hopital.lean](Hopital.lean) | Derivative-ratio limits under explicit differentiability and nonvanishing hypotheses. |
| [Series.lean](Series.lean) | Finite sums, series estimates and harmonic bounds. |
| [SeriesExercises.lean](SeriesExercises.lean) | Problems 1.39–1.40 on p-series and alternating series. |
| [Counting.lean](Counting.lean) | Combinatorial counting, Pascal identities and parity. |
| [Probability.lean](Probability.lean) | Finite probability, independence, expectation, variance and rounding of the textbook's normal approximation. |

### Check this chapter

Run these commands from the [project root](../) after installing the dependencies.

```sh
lake build ChapterOne
lake env python3 scripts/check_proofs.py 1
```

## Book sections

| Section | Topic | Printed page |
| --- | --- | ---: |
| 1.1 | Introduction | 1 |
| 1.2 | Algorithms and their specifications | 1 |
| 1.3 | Program notation | 6 |
| 1.4 | Mathematical notation | 7 |
| 1.5 | Proof by contradiction | 13 |
| 1.6 | Mathematical induction | 16 |
| 1.7 | Limits, series, combinatorics and probability | 31 |
| 1.8 | Problems | 48 |
| 1.9 | Further reading | 55 |

[Chapter index](../README.md) · [Chapter 2 →](../02_Elementary_Algorithmics/)
