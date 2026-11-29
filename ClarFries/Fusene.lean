module

public import ClarFries.Defs
public import ClarFries.Spec
public import ClarFries.Plane.Proper
public import ClarFries.Plane.Heights
public import ClarFries.Core.Theorems

/-!
# The theorems for fusenes

For every fusene `X` (`Spec.Fusene`, the definitions of `ClarFries/Spec.lean`):

* `ClarFries.fusene_A`: every maximum Clar set `Y` and every Kekulé structure `N` in which every
  hexagonal face of `Y` is benzene-like give a Fries structure `Spec.flip N S`, for some `S ⊆ Y`,
  in which every face of `Y` is again benzene-like (the converse of the strong Clar–Fries
  conjecture);
* `ClarFries.fusene_B`: the benzene-like hexagonal faces of every Fries structure include a
  maximum Clar set (the strong Clar–Fries conjecture).

They are proved for library fusenes (`Fusene.theoremA`, `Fusene.theoremB`) by applying the
hexagon-system theorems `HexSystem.theoremA_of_heights` and `HexSystem.theoremB_of_heights` to the
core hypotheses (`Fusene.coreHyp`), the fact that two benzene-like hexagons share at most one bond
(`Fusene.altProper`) and the signed heights (`Fusene.heightSystem`), and transferred along
`Spec.Fusene.toLib`, which gives a fusene of the specification its hexagonal faces as designated
hexagons.
-/

@[expose] public section

namespace ClarFries

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Statement A for library fusenes.** -/
theorem Fusene.theoremA (X : Fusene G) (Y : Finset (Finset G.Dart))
    (hY : X.IsMaximumClarSet Y) (N : G.Subgraph) (hN : N.IsPerfectMatching)
    (hYN : Y ⊆ X.friesSet N) :
    ∃ S ⊆ Y, X.IsFriesOptimal (flip N S) ∧ Y ⊆ X.friesSet (flip N S) :=
  HexSystem.theoremA_of_heights X.coreHyp X.altProper (fun _ hF => X.heightSystem hF) hY hN hYN

/-- **Statement B for library fusenes.** -/
theorem Fusene.theoremB (X : Fusene G) (M : G.Subgraph)
    (hM : X.IsFriesOptimal M) : ∃ Y ⊆ X.friesSet M, X.IsMaximumClarSet Y :=
  HexSystem.theoremB_of_heights X.coreHyp X.altProper (fun _ hF => X.heightSystem hF) hM

/-- The library fusene with the fields of a fusene of the specification: its designated hexagons
are the hexagonal faces `X.hexFaces`, so `hexes_eq` holds by definition. -/
noncomputable def Spec.Fusene.toLib (X : Spec.Fusene G) : ClarFries.Fusene G where
  rot := X.rot
  rot_fst := X.rot_fst
  rot_sameCycle := X.rot_sameCycle
  hexes := X.hexFaces
  hexagon := X.hexagon
  euler := X.euler
  outer := X.outer
  outer_mem := X.outer_mem
  hexes_eq := rfl
  twoConnected := X.twoConnected
  degree_two_or_three := X.degree_two_or_three
  degree_two := X.degree_two

/-- **Statement A for fusenes** (converse of the strong Clar–Fries conjecture). In a fusene, let
`Y` be a Clar set of maximum size and `N` a Kekulé structure in which every hexagonal face of `Y`
is benzene-like. Then flipping some subset `S` of `Y` turns `N` into a Fries structure, in which
every face of `Y` is again benzene-like. -/
theorem fusene_A (X : Spec.Fusene G) (Y : Finset (Finset G.Dart))
    (hY : X.IsMaximumClarSet Y) (N : G.Subgraph) (hN : N.IsPerfectMatching)
    (hYN : Y ⊆ X.friesSet N) :
    ∃ S ⊆ Y, X.IsFriesOptimal (Spec.flip N S) ∧ Y ⊆ X.friesSet (Spec.flip N S) :=
  X.toLib.theoremA Y hY N hN hYN

/-- **Statement B for fusenes** (the strong Clar–Fries conjecture). In a fusene, the Fries set of
every Fries structure `M` contains a Clar set of maximum size. -/
theorem fusene_B (X : Spec.Fusene G) (M : G.Subgraph)
    (hM : X.IsFriesOptimal M) : ∃ Y ⊆ X.friesSet M, X.IsMaximumClarSet Y :=
  X.toLib.theoremB M hM

end ClarFries
