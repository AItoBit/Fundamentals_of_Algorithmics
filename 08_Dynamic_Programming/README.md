# Chapter 8 · Dynamic Programming

*Fundamentals of Algorithmics* by Gilles Brassard and Paul Bratley · Starts on page 259.

## Lean 4

The tables use functional representations. The proofs cover the values and witnesses returned by these algorithms. Cache lookup and allocation costs depend on the chosen implementation.

| Module | Verified results |
| --- | --- |
| [Diagonals.lean](Diagonals.lean) | Rolling Pascal diagonals and World Series probabilities, including symmetry and boundary values. |
| [Packing.lean](Packing.lean) | Exact change with bounded or unlimited supply, and rolling-array 0/1 knapsack. |
| [Floyd.lean](Floyd.lean) | Shortest paths by intermediate vertices and the Boolean reachability version of Warshall's algorithm. |
| [Chains.lean](Chains.lean) | Optimal matrix-chain parenthesization, reconstruction and exact operation counts. |
| [Memory.lean](Memory.lean) | Correctness of memoized matrix-chain optimization from an empty or valid cache. |

### Check this chapter

Run these commands from the [project root](../) after installing the dependencies.

```sh
lake build ChapterEight
lake env python3 scripts/check_proofs.py 8
```

## Book sections

| Section | Topic | Printed page |
| --- | --- | ---: |
| 8.1 | Binomial coefficients and the World Series | 260 |
| 8.2 | Making change | 263 |
| 8.3 | The principle of optimality | 265 |
| 8.4 | Knapsack | 266 |
| 8.5 | Shortest paths | 268 |
| 8.6 | Matrix-chain multiplication | 271 |
| 8.7 | Recursive solutions | 274 |
| 8.8 | Memoization | 276 |
| 8.9 | Problems | 278 |
| 8.10 | Further reading | 283 |

[← Chapter 7](../07_Divide-and-Conquer/) · [Chapter index](../README.md) · [Chapter 9 →](../09_Exploring_Graphs/)
