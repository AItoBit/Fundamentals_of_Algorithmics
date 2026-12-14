# Fundamentals of Algorithmics

Lean 4 proofs and algorithms based on *Fundamentals of Algorithmics* by Gilles Brassard and Paul Bratley.

Chapters 1–12 contain **77 modules and 866 named theorem and lemma declarations**. The guides link each file to the results it covers, alongside the book's printed page numbers. This is a selection of results and exercises. Chapter 13 currently has a section index only.

## Where to start

- [Fibonacci growth](01_Preliminaries/Constructive.lean) proves that 11 is the first threshold from which the strict lower bound $(3/2)^n < F_n$ always holds.
- [Minimum spanning trees](06_Greedy_Algorithms/SpanningTree.lean) proves the exchange step and correctness of Kruskal and Prim with ties and zero-length edges.
- [Selection](07_Divide-and-Conquer/Median.lean) implements groups of five, proves the rank of the returned value and bounds the scan count.
- [CNF to graph coloring](12_Computational_Complexity/CnfColor.lean) composes two reductions and proves their satisfiability equivalence. The [machine model](12_Computational_Complexity/Complexity.lean) states the additional assumptions used for computational complexity results.

## Build and verify

With Elan and Python 3 installed, run the following from the repository root. Lean and Mathlib are pinned to 4.24.0.

```sh
lake exe cache get
lake build
lake env python3 scripts/check_proofs.py
```

To focus on the last formalized chapter, run `lake build ChapterTwelve` and `lake env python3 scripts/check_proofs.py 12`. Lake builds the required imports, including the asymptotic definitions from Chapter 3.

The [audit script](scripts/check_proofs.py) checks that the modules import together, rechecks each file with warnings treated as errors and runs `#print axioms` for named theorems and lemmas, including private ones. It permits only `propext`, `Quot.sound` and `Classical.choice`. The counts exclude anonymous examples and definitions. Theorems with explicit hypotheses, such as a compiler specification or a probability bound, verify the stated implication.

## Chapter index

The last two columns count Lean modules and named proofs. The other numbers are printed page references.

| Chapter | Title | First page | Problems | Modules | Named proofs |
| ---: | --- | ---: | ---: | ---: | ---: |
| 1 | [Preliminaries](01_Preliminaries/) | 1 | 48 | 12 | 121 |
| 2 | [Elementary Algorithmics](02_Elementary_Algorithmics/) | 57 | 74 | 3 | 59 |
| 3 | [Asymptotic Notation](03_Asymptotic_Notation/) | 79 | 92 | 2 | 70 |
| 4 | [Analysis of Algorithms](04_Analysis_of_Algorithms/) | 98 | 139 | 8 | 111 |
| 5 | [Some Data Structures](05_Some_Data_Structures/) | 147 | 181 | 4 | 64 |
| 6 | [Greedy Algorithms](06_Greedy_Algorithms/) | 187 | 214 | 8 | 80 |
| 7 | [Divide-and-Conquer](07_Divide-and-Conquer/) | 219 | 250 | 4 | 40 |
| 8 | [Dynamic Programming](08_Dynamic_Programming/) | 259 | 278 | 5 | 42 |
| 9 | [Exploring Graphs](09_Exploring_Graphs/) | 285 | 319 | 6 | 44 |
| 10 | [Probabilistic Algorithms](10_Probabilistic_Algorithms/) | 328 | 366 | 8 | 71 |
| 11 | [Parallel Algorithms](11_Parallel_Algorithms/) | 376 | 409 | 8 | 63 |
| 12 | [Computational Complexity](12_Computational_Complexity/) | 413 | 464 | 9 | 101 |
| 13 | [Heuristic and Approximate Algorithms](13_Heuristic_and_Approximate_Algorithms/) | 474 | 496 | — | — |

## Sources

The section numbers refer to the textbook. Code adapted from [AItoBit's algorithm design project](https://github.com/AItoBit/algorithm-desing-kleinberg/tree/28b6b7b1fc958d4e54f7cfc6bcf5a212826a7930) is credited in the affected files and chapter guides. The project is distributed under the [Apache License 2.0](LICENSE).
