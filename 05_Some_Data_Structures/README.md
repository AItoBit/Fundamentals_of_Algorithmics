# Chapter 5 · Some Data Structures

*Fundamentals of Algorithmics* by Gilles Brassard and Paul Bratley · Starts on page 147.

## Lean 4

Heapsort uses a tree with vacancies. Binomial-heap cost bounds count links and roots, and deletion locates a maximum by scanning. The inverse-Ackermann bound for union-find is outside the present development.

| Module | Verified results |
| --- | --- |
| [ElementaryStructures.lean](ElementaryStructures.lean) | Array addresses, stacks, queues, lazy clearing, tree representations and search. |
| [HeapSort.lean](HeapSort.lean) | Heap restoration, bottom-up construction, sorted permutation and work bounds for complete shapes. |
| [BinomialHeaps.lean](BinomialHeaps.lean) | Linking, merging, an amortized insertion bound and verified maximum deletion. |
| [DisjointSets.lean](DisjointSets.lean) | Representatives, union by rank, path compression and a logarithmic rank bound. |

### Check this chapter

Run these commands from the [project root](../) after installing the dependencies.

```sh
lake build ChapterFive
lake env python3 scripts/check_proofs.py 5
```

## Book sections

| Section | Topic | Printed page |
| --- | --- | ---: |
| 5.1 | Arrays, stacks and queues | 147 |
| 5.2 | Records and pointers | 150 |
| 5.3 | Lists | 151 |
| 5.4 | Graphs | 152 |
| 5.5 | Trees | 154 |
| 5.6 | Associative tables | 159 |
| 5.7 | Heaps | 162 |
| 5.8 | Binomial heaps | 170 |
| 5.9 | Disjoint sets | 175 |
| 5.10 | Problems | 181 |
| 5.11 | Further reading | 186 |

[← Chapter 4](../04_Analysis_of_Algorithms/) · [Chapter index](../README.md) · [Chapter 6 →](../06_Greedy_Algorithms/)
