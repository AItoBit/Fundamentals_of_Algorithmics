# Chapter 4 · Analysis of Algorithms

*Fundamentals of Algorithmics* by Gilles Brassard and Paul Bratley · Starts on page 98.

## Lean 4

The average analysis uses uniformly distributed partial ranks. The master theorem treats floor division under the stated positivity and growth assumptions. It imports the growth definitions from Chapter 3.

| Module | Verified results |
| --- | --- |
| [Control.lean](Control.lean) | Loops, comparison counts, binary search, Euclid, Hanoi and expansion by cofactors. |
| [Average.lean](Average.lean) | Uniform partial ranks and the exact average comparison count for insertion sort. |
| [Amortized.lean](Amortized.lean) | Potential and accounting arguments for the binary counter, including saturation. |
| [Guesswork.lean](Guesswork.lean) | Equations 4.4–4.6. A closed form on powers of two and explicit bounds for every positive input. |
| [Characteristic.lean](Characteristic.lean) | Shift operators, characteristic roots, repeated roots and homogenization. |
| [RecurrenceExamples.lean](RecurrenceExamples.lean) | Closed forms for worked recurrence examples, checked against their recurrences. |
| [Changes.lean](Changes.lean) | Variable changes and the three geometric growth regimes in Example 4.7.13. |
| [Master.lean](Master.lean) | A floor-division master theorem with real exponents and applications to divide-and-conquer costs. |

### Check this chapter

Run these commands from the [project root](../) after installing the dependencies.

```sh
lake build ChapterFour
lake env python3 scripts/check_proofs.py 4
```

## Book sections

| Section | Topic | Printed page |
| --- | --- | ---: |
| 4.1 | Introduction | 98 |
| 4.2 | Loops, sequences and recursive calls | 98 |
| 4.3 | Counting a representative operation | 104 |
| 4.4 | Worked examples | 106 |
| 4.5 | Average-case analysis | 111 |
| 4.6 | Amortized analysis | 112 |
| 4.7 | Solving recurrences | 116 |
| 4.8 | Problems | 139 |
| 4.9 | Further reading | 146 |

[← Chapter 3](../03_Asymptotic_Notation/) · [Chapter index](../README.md) · [Chapter 5 →](../05_Some_Data_Structures/)
