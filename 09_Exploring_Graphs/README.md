# Chapter 9 · Exploring Graphs

*Fundamentals of Algorithmics* by Gilles Brassard and Paul Bratley · Starts on page 285.

## Lean 4

The low-link criteria assume structural properties of a DFS tree. The connection from the worklist traversal to those hypotheses remains a separate proof obligation. The directed topological-sort theorem uses a decreasing rank certificate.

| Module | Verified results |
| --- | --- |
| [Games.lean](Games.lean) | Nim, dynamic evaluation and the minimax characterization by forced outcomes. |
| [TreeTraversal.lean](TreeTraversal.lean) | Traversal identities and ancestor tests on binary trees. |
| [GraphTraversal.lean](GraphTraversal.lean) | DFS and BFS worklists, reachable vertices, duplicate avoidance and mark-test counts. |
| [LowLinks.lean](LowLinks.lean) | Low-link calculation and articulation tests under explicit DFS-tree conditions. |
| [DirectedSearch.lean](DirectedSearch.lean) | Reverse postorder on rank-certified acyclic graphs and shortest paths by layers. |
| [Backtracking.lean](Backtracking.lean) | Knapsack, queens enumeration, admissible pruning and the optimum of 61 in Figure 9.13. |

### Check this chapter

Run these commands from the [project root](../) after installing the dependencies.

```sh
lake build ChapterNine
lake env python3 scripts/check_proofs.py 9
```

## Book sections

| Section | Topic | Printed page |
| --- | --- | ---: |
| 9.1 | Graphs and games | 285 |
| 9.2 | Tree traversal | 291 |
| 9.3 | Undirected depth-first search | 294 |
| 9.4 | Directed depth-first search | 298 |
| 9.5 | Breadth-first search | 302 |
| 9.6 | Backtracking | 305 |
| 9.7 | Branch and bound | 312 |
| 9.8 | Minimax | 317 |
| 9.9 | Problems | 319 |
| 9.10 | Further reading | 326 |

[← Chapter 8](../08_Dynamic_Programming/) · [Chapter index](../README.md) · [Chapter 10 →](../10_Probabilistic_Algorithms/)
