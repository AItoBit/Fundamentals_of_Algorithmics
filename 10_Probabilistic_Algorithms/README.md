# Chapter 10 · Probabilistic Algorithms

*Fundamentals of Algorithmics* by Gilles Brassard and Paul Bratley · Starts on page 328.

## Lean 4

The integration result uses independent pairs of uniform samples. In the strong primality test, acceptance of primes is proved. The repeated composite-error bound assumes a bound on the density of false witnesses.

| Module | Verified results |
| --- | --- |
| [LasVegas.lean](LasVegas.lean) | Finite-state periodicity, retry correctness, expected cost and hash collisions. |
| [ProbabilisticCounting.lean](ProbabilisticCounting.lean) | A generalized Morris counter with exact first and second moments and a tail estimate. |
| [MonteCarloIntegration.lean](MonteCarloIntegration.lean) | Unbiased integration, variance with pairwise independent uniform samples and a Chebyshev bound. |
| [Freivalds.lean](Freivalds.lean) | Matrix-product verification with a binary test vector, an injection bound and repeated trials. |
| [Amplification.lean](Amplification.lean) | Binomial moments, majority voting, exponential error decay and tie handling. |
| [ModularTests.lean](ModularTests.lean) | Fermat and strong probable-prime tests, prime acceptance and a factorization criterion. |
| [RandomSelection.lean](RandomSelection.lean) | Uniform pivot ranks and a bound of 4n on the expected scan count in the recurrence. |
| [QueensLV.lean](QueensLV.lean) | Reservoir inclusion probabilities and safety of a seed-driven Las Vegas queens solver. |

### Check this chapter

Run these commands from the [project root](../) after installing the dependencies.

```sh
lake build ChapterTen
lake env python3 scripts/check_proofs.py 10
```

## Book sections

| Section | Topic | Printed page |
| --- | --- | ---: |
| 10.1 | Introduction | 328 |
| 10.2 | Randomness and correctness | 329 |
| 10.3 | Expected time and average time | 331 |
| 10.4 | Pseudorandom generation | 331 |
| 10.5 | Numerical applications | 333 |
| 10.6 | Monte Carlo algorithms | 341 |
| 10.7 | Las Vegas algorithms | 353 |
| 10.8 | Problems | 366 |
| 10.9 | Further reading | 373 |

[← Chapter 9](../09_Exploring_Graphs/) · [Chapter index](../README.md) · [Chapter 11 →](../11_Parallel_Algorithms/)
