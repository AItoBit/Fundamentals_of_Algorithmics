# Chapter 7 · Divide-and-Conquer

*Fundamentals of Algorithmics* by Gilles Brassard and Paul Bratley · Starts on page 219.

## Lean 4

Selection counts the lengths of scanned subproblems. The arithmetic results include algebraic correctness and selected operation counts. Full bit-complexity analyses and the average time of quicksort remain outside this selection.

| Module | Verified results |
| --- | --- |
| [DivideArithmetic.lean](DivideArithmetic.lean) | Divide-and-conquer identities and costs, Karatsuba and Strassen block multiplication. |
| [SearchSort.lean](SearchSort.lean) | Binary insertion position, logarithmic probe bound, mergesort, quicksort and a quadratic comparison case. |
| [Median.lean](Median.lean) | Deterministic groups-of-five selection with ties and partial groups. The total measured scan lengths are between n and 20n. |
| [Exponentiation.lean](Exponentiation.lean) | Powering algorithms, modular powers, binary costs and the RSA round-trip identity for distinct primes. |

### Check this chapter

Run these commands from the [project root](../) after installing the dependencies.

```sh
lake build ChapterSeven
lake env python3 scripts/check_proofs.py 7
```

## Book sections

| Section | Topic | Printed page |
| --- | --- | ---: |
| 7.1 | Large integer multiplication | 219 |
| 7.2 | The divide-and-conquer pattern | 223 |
| 7.3 | Binary search | 226 |
| 7.4 | Merge sort and quicksort | 228 |
| 7.5 | Median selection | 237 |
| 7.6 | Matrix multiplication | 242 |
| 7.7 | Exponentiation | 243 |
| 7.8 | Cryptography | 247 |
| 7.9 | Problems | 250 |
| 7.10 | Further reading | 257 |

[← Chapter 6](../06_Greedy_Algorithms/) · [Chapter index](../README.md) · [Chapter 8 →](../08_Dynamic_Programming/)
