module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Hexagon systems, fusenes, Fries structures and Clar sets

The basic definitions of the library. The core results (`ClarFries/Core`) are proved for a
*hexagon system* (`HexSystem`): a rotation system with a designated set `hexes` of dart sets, each
a hexagon (six darts with six distinct tails), under hypotheses that include that the hexagons are
faces (`HexesAreFaces`). A library *fusene* (`Fusene`) is a hexagon system in the plane whose
hexagons are exactly the faces other than the outer face (`hexes_eq`). The statements of
`fusene_A` and `fusene_B` use the definitions of `ClarFries/Spec.lean` instead, in which a fusene
has no designated hexagons and the hexagon condition is stated on its faces; `Spec.Fusene.toLib`
(in `ClarFries/Fusene.lean`) relates the two.
-/

@[expose] public section

namespace ClarFries

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ## Rotation systems and faces -/

/-- Reversal of darts, sending `d` to `d.symm`, as a permutation of the darts of `G`. -/
def dartReverse (G : SimpleGraph V) : Equiv.Perm G.Dart :=
  Function.Involutive.toPerm _ SimpleGraph.Dart.symm_involutive

/-- The face permutation of a rotation `rot`: `faceNext rot d = rot d.symm`. If `d` runs along
the boundary of a face, `faceNext rot d` is the next dart along that boundary. -/
def faceNext (rot : Equiv.Perm G.Dart) : Equiv.Perm G.Dart :=
  (dartReverse G).trans rot

open Classical in
/-- The face through the dart `d`: the set of darts on its boundary (the orbit of `d` under
`faceNext rot`). -/
noncomputable def faceOf (rot : Equiv.Perm G.Dart) (d : G.Dart) : Finset G.Dart :=
  {d' | (faceNext rot).SameCycle d d'}

/-- The set of faces of the drawing given by `rot`. -/
noncomputable def faces (rot : Equiv.Perm G.Dart) : Finset (Finset G.Dart) :=
  univ.image (faceOf rot)

/-- A *hexagon system*: a drawing of `G`, given by a rotation system, with a designated set `hexes`
of sets of darts, each a hexagon (six darts with six distinct tails).

* `rot` maps every dart to a dart with the same tail (`rot_fst`), and the darts leaving a vertex
  form a single cycle of `rot` (`rot_sameCycle`): a cyclic order of the bonds at each atom.
* every hexagon is bounded by six darts with six distinct tails (`hexagon`).

The structure does not require the hexagons to be faces: `Fusene` does (`hexes_eq`), and the
results stated for hexagon systems assume it where they need it (`HexesAreFaces`). -/
structure HexSystem (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- The rotation: the next dart around the common tail. -/
  rot : Equiv.Perm G.Dart
  /-- `rot` preserves the tail of a dart. -/
  rot_fst : ∀ d : G.Dart, (rot d).fst = d.fst
  /-- The darts leaving a vertex form one cycle of `rot`. -/
  rot_sameCycle : ∀ d d' : G.Dart, d.fst = d'.fst → rot.SameCycle d d'
  /-- The designated hexagons, as sets of darts. -/
  hexes : Finset (Finset G.Dart)
  /-- Every designated hexagon has six darts with six distinct tails. -/
  hexagon : ∀ H ∈ hexes, H.card = 6 ∧ (H.image (fun d : G.Dart => d.fst)).card = 6

namespace HexSystem

variable (P : HexSystem G)

/-- The successor of a dart along the boundary of its face. -/
def next : Equiv.Perm G.Dart := faceNext P.rot

/-! ## Kekulé structures, Fries structures and Clar sets -/

/-- The face `H` is *benzene-like* in `M` (`M`-alternating): for every boundary dart `d` of `H`,
exactly one of the bond of `d` and the next bond along the boundary is a double bond of `M`. -/
def IsAlternating (M : G.Subgraph) (H : Finset G.Dart) : Prop :=
  ∀ d ∈ H, (M.Adj d.fst d.snd ↔ ¬ M.Adj (P.next d).fst (P.next d).snd)

open Classical in
/-- The *Fries set* of `M`: the set of hexagons that are benzene-like in `M`. -/
noncomputable def friesSet (M : G.Subgraph) : Finset (Finset G.Dart) :=
  {H ∈ P.hexes | P.IsAlternating M H}

/-- `M` is a *Fries structure*: a Kekulé structure (perfect matching) such that no Kekulé
structure has more benzene-like hexagons. -/
def IsFriesOptimal (M : G.Subgraph) : Prop :=
  M.IsPerfectMatching ∧
    ∀ M' : G.Subgraph, M'.IsPerfectMatching → (P.friesSet M').card ≤ (P.friesSet M).card

/-- A *Clar set*: a set of hexagons, no two sharing an atom, that are all benzene-like in one Kekulé
structure. -/
def IsClarSet (Y : Finset (Finset G.Dart)) : Prop :=
  Y ⊆ P.hexes ∧
    (∀ H ∈ Y, ∀ H' ∈ Y, H ≠ H' →
      Disjoint (H.image (fun d : G.Dart => d.fst)) (H'.image (fun d : G.Dart => d.fst))) ∧
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ ∀ H ∈ Y, P.IsAlternating M H

/-- A *maximum* Clar set: no Clar set is larger. -/
def IsMaximumClarSet (Y : Finset (Finset G.Dart)) : Prop :=
  P.IsClarSet Y ∧ ∀ Y' : Finset (Finset G.Dart), P.IsClarSet Y' → Y'.card ≤ Y.card

end HexSystem

/-- The bond joining `u` and `v` lies on the boundary of a face of the set `S`. -/
def OnBoundary (S : Finset (Finset G.Dart)) (u v : V) : Prop :=
  ∃ H ∈ S, ∃ d ∈ H, (d.fst = u ∧ d.snd = v) ∨ (d.fst = v ∧ d.snd = u)

/-- The *flip* of `N` along `S`: the bonds of `G` on the boundary of a face of `S` are double
exactly when they are single in `N`, and all other bonds are as in `N`. For a set `S` of pairwise
disjoint benzene-like hexagons of a Kekulé structure `N`, this exchanges the three double bonds of
every hexagon of `S` for the three single bonds between them. -/
def flip (N : G.Subgraph) (S : Finset (Finset G.Dart)) : G.Subgraph where
  verts := Set.univ
  Adj u v := G.Adj u v ∧ (N.Adj u v ↔ ¬ OnBoundary S u v)
  adj_sub h := h.1
  edge_vert _ := Set.mem_univ _
  symm := { symm := fun u v h => And.intro h.1.symm (by
    have hS : OnBoundary S v u ↔ OnBoundary S u v :=
      exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
        and_congr_right fun _ => or_comm
    rw [N.adj_comm, hS]; exact h.2) }

/-! ## Fusenes: polycyclic aromatic hydrocarbons in the plane -/

/-- `G` is *2-connected*: it has at least three vertices, it is connected, and it stays connected
after the removal of any single vertex. -/
def TwoConnected (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.Connected ∧ ∀ v : V, (G.induce {w : V | w ≠ v}).Connected

/-- A *fusene*: the graph of the carbon atoms and carbon-carbon bonds of a polycyclic aromatic
hydrocarbon, drawn in the plane.

* Euler's formula `|V| + |faces| = |E| + 2` holds (`euler`): the drawing is in the plane.
* `outer` is a face, the outer face; the designated hexagons are exactly the other faces
  (`hexes_eq`), each with six darts and six distinct tails (`HexSystem.hexagon`).
* `G` is 2-connected, every atom has two or three neighbours, and an atom with two neighbours lies
  on the outer face. -/
structure Fusene (G : SimpleGraph V) [DecidableRel G.Adj] extends HexSystem G where
  /-- Euler's formula: the drawing is in the plane. -/
  euler : Fintype.card V + (faces rot).card = G.edgeFinset.card + 2
  /-- The outer face. -/
  outer : Finset G.Dart
  outer_mem : outer ∈ faces rot
  /-- The hexagons are the faces other than the outer face. -/
  hexes_eq : hexes = (faces rot).erase outer
  /-- `G` is 2-connected. -/
  twoConnected : TwoConnected G
  /-- Every atom has two or three neighbours. -/
  degree_two_or_three : ∀ v : V, G.degree v = 2 ∨ G.degree v = 3
  /-- An atom with two neighbours lies on the outer face. -/
  degree_two : ∀ v : V, G.degree v = 2 → v ∈ outer.image (fun d : G.Dart => d.fst)

end ClarFries
