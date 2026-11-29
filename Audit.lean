module

import Solution

/-!
# Axiom audit

Prints the axioms of the two compared theorems `ClarFries.fusene_A` and `ClarFries.fusene_B` and
of the main lemmas they rest on. Every report must name only `propext`, `Classical.choice` and
`Quot.sound` (or fewer):

    lake build Audit
-/

#print axioms ClarFries.fusene_A
#print axioms ClarFries.fusene_B
#print axioms ClarFries.Fusene.theoremA
#print axioms ClarFries.Fusene.theoremB
#print axioms ClarFries.HexSystem.theoremA_of_heights
#print axioms ClarFries.HexSystem.theoremB_of_heights
#print axioms ClarFries.Fusene.coreHyp
#print axioms ClarFries.Fusene.altProper
#print axioms ClarFries.Fusene.heightSystem
