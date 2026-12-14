# Chapter 11 · Parallel Algorithms

*Fundamentals of Algorithmics* by Gilles Brassard and Paul Bratley · Starts on page 376.

## Lean 4

The parallel path model uses natural weights with infinity. The network results include the zero-one principle. A full construction proof for an odd-even merger and a complete implementation of the pipelined sorting schedule are outside this selection.

| Module | Verified results |
| --- | --- |
| [ParallelWork.lean](ParallelWork.lean) | Brent's simulation with a processor assignment, work bounds and concurrent access examples. |
| [PointerDoubling.lean](PointerDoubling.lean) | Tree reduction, pointer doubling, flattening, distance and associative path products. |
| [ParallelPaths.lean](ParallelPaths.lean) | Parallel min-plus squaring, cycle removal and shortest paths with infinite distances. |
| [ParallelComponents.lean](ParallelComponents.lean) | Component labels and convergence after a logarithmic number of coarsening rounds. |
| [ParallelExpressions.lean](ParallelExpressions.lean) | Four-coefficient transformations for contraction of rational expressions away from poles. |
| [SortingNetworks.lean](SortingNetworks.lean) | The zero-one principle for sorting and merging networks, permutation, size and depth. |
| [ParallelMerge.lean](ParallelMerge.lean) | Cross-ranks, the six-key gap bound and sampling every fourth key for distinct inputs. |
| [Distributed.lean](Distributed.lean) | Memory access conditions, pipelined merging bounds and distributed search. |

### Check this chapter

Run these commands from the [project root](../) after installing the dependencies.

```sh
lake build ChapterEleven
lake env python3 scripts/check_proofs.py 11
```

## Book sections

| Section | Topic | Printed page |
| --- | --- | ---: |
| 11.1 | A parallel computation model | 376 |
| 11.2 | Binary trees and pointer doubling | 379 |
| 11.3 | Work and efficiency | 383 |
| 11.4 | Graph algorithms | 386 |
| 11.5 | Parallel expression evaluation | 392 |
| 11.6 | Sorting networks | 397 |
| 11.7 | Parallel sorting | 402 |
| 11.8 | EREW and CRCW memory access | 406 |
| 11.9 | Distributed computation | 408 |
| 11.10 | Problems | 409 |
| 11.11 | Further reading | 412 |

[← Chapter 10](../10_Probabilistic_Algorithms/) · [Chapter index](../README.md) · [Chapter 12 →](../12_Computational_Complexity/)
