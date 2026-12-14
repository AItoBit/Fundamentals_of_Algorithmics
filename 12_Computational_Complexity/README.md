# Chapter 12 · Computational Complexity

*Fundamentals of Algorithmics* by Gilles Brassard and Paul Bratley · Starts on page 413.

## Lean 4

The book uses polynomial Turing reductions for completeness. The machine model makes its closure laws explicit. `cook_levin` assumes a uniform verifier-to-circuit compiler. `cnf_to_coloring` proves an unconditional equivalence of witnesses, including empty inputs. Its finite renumbering is noncomputable. The end-to-end running time of a concrete encoder, Cook's theorem for an actual machine and P versus NP remain outside these results.

| Module | Verified results |
| --- | --- |
| [DecisionBounds.lean](DecisionBounds.lean) | Decision-tree entropy, sorting bounds, weighing and adversary arguments. |
| [LinearReductions.lean](LinearReductions.lean) | Matrix products, block inverses, Boolean encodings and time inequalities under growth hypotheses. |
| [WeightedClosure.lean](WeightedClosure.lean) | Theorem 12.4.12. Both directions between weighted multiplication and closure preserve all attainable costs. |
| [Complexity.lean](Complexity.lean) | P, NP, coNP, Cook and many-one reductions, certificate trees, RP, BPP and a conditional circuit completeness theorem. |
| [HamSearch.lean](HamSearch.lean) | Theorem 12.5.5. Cycle reconstruction from a decision oracle and bounds on the number and size of queries. |
| [Tours.lean](Tours.lean) | Theorem 12.5.9. A tour costs at most the number of cities exactly when the original graph has a Hamiltonian cycle. |
| [ClauseChain.lean](ClauseChain.lean) | Theorem 12.5.17. A clause chain of width at most three, with a satisfiability equivalence and size bound. |
| [ThreeColor.lean](ThreeColor.lean) | Theorem 12.5.19. The six vertices and twelve constraints of the clause gadget in Figure 12.9. |
| [CnfColor.lean](CnfColor.lean) | Composition from arbitrary CNF to three-colorability, including empty clauses, fresh names and finite variable bounds. |

The machine model, tour construction and parts of the coloring proof adapt [earlier reduction modules](https://github.com/AItoBit/algorithm-desing-kleinberg/tree/28b6b7b1fc958d4e54f7cfc6bcf5a212826a7930/08_NP_and_Computational_Intractability) under Apache-2.0. This chapter adds choice trees, fair tapes, a clause-chain compiler and the specific six-vertex gadget of Figure 12.9.

### Check this chapter

Run these commands from the [project root](../) after installing the dependencies.

```sh
lake build ChapterTwelve
lake env python3 scripts/check_proofs.py 12
```

## Book sections

| Section | Topic | Printed page |
| --- | --- | ---: |
| 12.1 | An introductory example | 414 |
| 12.2 | Information-theoretic lower bounds | 414 |
| 12.3 | Adversary arguments | 423 |
| 12.4 | Linear reductions | 427 |
| 12.5 | NP-completeness | 441 |
| 12.6 | Complexity classes | 460 |
| 12.7 | Problems | 464 |
| 12.8 | Further reading | 471 |

[← Chapter 11](../11_Parallel_Algorithms/) · [Chapter index](../README.md) · [Chapter 13 →](../13_Heuristic_and_Approximate_Algorithms/)
