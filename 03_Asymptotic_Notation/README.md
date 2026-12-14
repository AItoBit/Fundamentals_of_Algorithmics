# Chapter 3 · Asymptotic Notation

*Fundamentals of Algorithmics* by Gilles Brassard and Paul Bratley · Starts on page 79.

## Lean 4

Costs are real functions of natural input sizes. Asymptotic notation records the constants and thresholds explicitly. The complete lists of function rankings in Problems 3.21–3.22 remain outside this selection.

| Module | Verified results |
| --- | --- |
| [Asymptotic.lean](Asymptotic.lean) | Explicit O, Ω and Θ bounds, conditional estimates, smoothness and several-variable costs. |
| [GrowthExercises.lean](GrowthExercises.lean) | Exact versus rounded powers, conditional growth, factorial staircases and failures of subtraction. |

### Check this chapter

Run these commands from the [project root](../) after installing the dependencies.

```sh
lake build ChapterThree
lake env python3 scripts/check_proofs.py 3
```

## Book sections

| Section | Topic | Printed page |
| --- | --- | ---: |
| 3.1 | Introduction | 79 |
| 3.2 | Orders of growth | 79 |
| 3.3 | Asymptotic bounds | 85 |
| 3.4 | Conditional bounds | 88 |
| 3.5 | Multiple parameters | 91 |
| 3.6 | Operations on bounds | 91 |
| 3.7 | Problems | 92 |
| 3.8 | Further reading | 97 |

[← Chapter 2](../02_Elementary_Algorithmics/) · [Chapter index](../README.md) · [Chapter 4 →](../04_Analysis_of_Algorithms/)
