# Axioms and inputs

The main theorems take no unproved input. None of the five main declarations assumes a published theorem: no hypothesis structure stands in for one, and the project declares no `axiom`.

Each main theorem depends only on the three standard axioms of Lean and Mathlib:

| Axiom | Content |
| --- | --- |
| `propext` | Propositional extensionality |
| `Classical.choice` | The axiom of choice |
| `Quot.sound` | Soundness of quotient types (implies function extensionality) |

`AxiomCheck.lean` checks each main theorem and rejects any axiom outside this list, so the build fails on any other.
