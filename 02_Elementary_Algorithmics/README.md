# Chapter 2 · Elementary Algorithmics

*Fundamentals of Algorithmics* by Gilles Brassard and Paul Bratley · Starts on page 57.

## Lean 4

Cost theorems use the operations named in each statement. The FFT and determinant examples compare cost models. They do not implement a full FFT or a general determinant library.

| Module | Verified results |
| --- | --- |
| [Elementary.lean](Elementary.lean) | Machine comparisons, cost thresholds, digit costs, Euclid and exhaustive gcd search. |
| [Sorting.lean](Sorting.lean) | Insertion, selection and pigeonhole sorting, with comparison and shift counts. |
| [Fibonacci.lean](Fibonacci.lean) | Primality, determinant cost models and iterative and recursive Fibonacci algorithms. |

### Check this chapter

Run these commands from the [project root](../) after installing the dependencies.

```sh
lake build ChapterTwo
lake env python3 scripts/check_proofs.py 2
```

## Book sections

| Section | Topic | Printed page |
| --- | --- | ---: |
| 2.1 | Introduction | 57 |
| 2.2 | Problems and instances | 58 |
| 2.3 | Measuring efficiency | 59 |
| 2.4 | Average and worst cases | 61 |
| 2.5 | Elementary operations | 64 |
| 2.6 | Why efficiency matters | 66 |
| 2.7 | Examples from sorting, arithmetic and transforms | 67 |
| 2.8 | Algorithm specifications | 74 |
| 2.9 | Problems | 74 |
| 2.10 | Further reading | 78 |

[← Chapter 1](../01_Preliminaries/) · [Chapter index](../README.md) · [Chapter 3 →](../03_Asymptotic_Notation/)
