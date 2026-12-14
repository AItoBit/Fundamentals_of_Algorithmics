# Chapter 6 · Greedy Algorithms

*Fundamentals of Algorithmics* by Gilles Brassard and Paul Bratley · Starts on page 187.

## Lean 4

The spanning-tree model minimizes the number of edges after minimizing length. Deadline scheduling treats unit jobs with natural-valued rewards. The payment examples show how changing the available denominations can defeat greedy choice.

| Module | Verified results |
| --- | --- |
| [Coins.lean](Coins.lean) | US coin optimality for all amounts, the 289-cent example and counterexamples in Problems 6.2–6.5. |
| [RadixCoins.lean](RadixCoins.lean) | Problem 6.6. An optimal payment for every base greater than one and every finite denomination cutoff. |
| [SpanningTree.lean](SpanningTree.lean) | Lemma 6.3.1 and Theorems 6.3.2–3. Light-edge exchange, termination, Kruskal and rooted Prim, including ties and zero costs. |
| [Dijkstra.lean](Dijkstra.lean) | Theorem 6.4.1. Shortest routes on reachable nonnegative graphs, incremental keys, scan counts and a negative-edge counterexample. |
| [Fractional.lean](Fractional.lean) | Theorem 6.5.1. Feasibility and optimality by density, plus the unlimited-supply variant. |
| [Service.lean](Service.lean) | Theorem 6.6.1 and Problem 6.19. Extremal total completion times by adjacent exchanges. |
| [Deadlines.lean](Deadlines.lean) | Lemma 6.6.2 and Theorem 6.6.3. Deadline-order realizability, an exchange lemma and maximum profit for unit jobs. |
| [LateSlots.lean](LateSlots.lean) | Lemma 6.6.4. A latest-free-slot scheduler with a necessary and sufficient capacity condition. |

The graph modules adapt the [earlier greedy algorithms](https://github.com/AItoBit/algorithm-desing-kleinberg/tree/28b6b7b1fc958d4e54f7cfc6bcf5a212826a7930/04_Greedy_Algorithms) under Apache-2.0. The exchange proof now handles ties and zero weights. The shortest-path module adds the signed counterexample from Problem 6.15.

### Check this chapter

Run these commands from the [project root](../) after installing the dependencies.

```sh
lake build ChapterSix
lake env python3 scripts/check_proofs.py 6
```

## Book sections

| Section | Topic | Printed page |
| --- | --- | ---: |
| 6.1 | Making change | 187 |
| 6.2 | Greedy choices | 188 |
| 6.3 | Minimum spanning trees with Kruskal and Prim | 190 |
| 6.4 | Shortest paths | 198 |
| 6.5 | Knapsack | 202 |
| 6.6 | Scheduling and deadlines | 205 |
| 6.7 | Problems | 214 |
| 6.8 | Further reading | 217 |

[← Chapter 5](../05_Some_Data_Structures/) · [Chapter index](../README.md) · [Chapter 7 →](../07_Divide-and-Conquer/)
