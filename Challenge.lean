module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Challenge: the strong Clar–Fries conjecture and its converse for fusenes

This file is the statement a reader should audit; it imports only Mathlib. A *fusene*
(`Spec.Fusene`) is a finite, simple, 2-connected graph drawn in the plane (a rotation system
satisfying Euler's formula) with a designated outer face, such that every other face is a hexagon
(six darts with six distinct tails; these faces are `Spec.Fusene.hexFaces`), every vertex has two
or three neighbours, and every vertex with two neighbours lies on the outer face: the graph of the
carbon atoms and carbon–carbon bonds of a polycyclic aromatic hydrocarbon. Kekulé structures are
perfect matchings; a hexagonal face is benzene-like in a Kekulé structure when its bonds
alternate. For every fusene:

* **Statement A** (converse of the strong Clar–Fries conjecture). For every maximum Clar set `Y`
  and every Kekulé structure `N` in which every face of `Y` is benzene-like, exchanging the single
  and double bonds within some of the faces of `Y` turns `N` into a Fries structure in which every
  face of `Y` is still benzene-like (`fusene_A`). In particular, every maximum Clar set consists of
  benzene-like hexagonal faces of some Fries structure.
* **Statement B** (the strong Clar–Fries conjecture; Conjecture 2 of Fowler, Myrvold and Bird,
  2012). The benzene-like hexagonal faces of every Fries structure include a maximum Clar set
  (`fusene_B`).

When no Kekulé structure exists, both statements hold vacuously. The definitions below are those
of `ClarFries/Spec.lean`, verbatim; the theorems are those of `ClarFries/Fusene.lean`, with
`sorry`. The comparator checks that every constant used by the statements is the same kernel
constant in the solution's environment.
-/

@[expose] public section

namespace ClarFries

namespace Spec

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

/-- The bond joining `u` and `v` lies on the boundary of a face of the set `S`. -/
def OnBoundary (S : Finset (Finset G.Dart)) (u v : V) : Prop :=
  ∃ H ∈ S, ∃ d ∈ H, (d.fst = u ∧ d.snd = v) ∨ (d.fst = v ∧ d.snd = u)

/-- The *flip* of `N` along `S`: the bonds of `G` on the boundary of a face of `S` are double
exactly when they are single in `N`, and all other bonds are as in `N`. For a set `S` of pairwise
disjoint benzene-like hexagonal faces of a Kekulé structure `N`, this exchanges the three double
bonds of every face of `S` for the three single bonds between them. -/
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

/-! ## 2-connectivity -/

/-- `G` is *2-connected*: it has at least three vertices, it is connected, and it stays connected
after the removal of any single vertex. -/
def TwoConnected (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.Connected ∧ ∀ v : V, (G.induce {w : V | w ≠ v}).Connected

/-! ## Fusenes -/

/-- A *fusene*: a finite simple graph drawn in the plane (a rotation system satisfying Euler's
formula) with a designated outer face, such that every other face is a hexagon. In chemical
terms, the graph of the carbon atoms and carbon–carbon bonds of a polycyclic aromatic hydrocarbon.

* Euler's formula `|V| + |faces| = |E| + 2` holds (`euler`): the drawing is in the plane.
* `outer` is a face, the outer face, and every other face has six darts with six distinct tails
  (`hexagon`).
* `G` is 2-connected, every vertex has two or three neighbours, and a vertex with two neighbours
  lies on the outer face. -/
structure Fusene (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- The rotation: the next dart around the common tail. -/
  rot : Equiv.Perm G.Dart
  /-- `rot` preserves the tail of a dart. -/
  rot_fst : ∀ d : G.Dart, (rot d).fst = d.fst
  /-- The darts leaving a vertex form one cycle of `rot`. -/
  rot_sameCycle : ∀ d d' : G.Dart, d.fst = d'.fst → rot.SameCycle d d'
  /-- Euler's formula: the drawing is in the plane. -/
  euler : Fintype.card V + (faces rot).card = G.edgeFinset.card + 2
  /-- The outer face. -/
  outer : Finset G.Dart
  outer_mem : outer ∈ faces rot
  /-- Every face other than the outer face is a hexagon: six darts with six distinct tails. -/
  hexagon : ∀ H ∈ (faces rot).erase outer,
    H.card = 6 ∧ (H.image (fun d : G.Dart => d.fst)).card = 6
  /-- `G` is 2-connected. -/
  twoConnected : TwoConnected G
  /-- Every vertex has two or three neighbours. -/
  degree_two_or_three : ∀ v : V, G.degree v = 2 ∨ G.degree v = 3
  /-- A vertex with two neighbours lies on the outer face. -/
  degree_two : ∀ v : V, G.degree v = 2 → v ∈ outer.image (fun d : G.Dart => d.fst)

namespace Fusene

variable (X : Fusene G)

/-- The hexagonal faces: the faces other than the outer face. -/
noncomputable def hexFaces : Finset (Finset G.Dart) := (faces X.rot).erase X.outer

/-- The successor of a dart along the boundary of its face. -/
def next : Equiv.Perm G.Dart := faceNext X.rot

/-! ## Kekulé structures, Fries structures and Clar sets -/

/-- The face `H` is *benzene-like* in `M` (`M`-alternating): for every boundary dart `d` of `H`,
exactly one of the bond of `d` and the next bond along the boundary is a double bond of `M`. -/
def IsAlternating (M : G.Subgraph) (H : Finset G.Dart) : Prop :=
  ∀ d ∈ H, (M.Adj d.fst d.snd ↔ ¬ M.Adj (X.next d).fst (X.next d).snd)

open Classical in
/-- The *Fries set* of `M`: the set of hexagonal faces that are benzene-like in `M`. -/
noncomputable def friesSet (M : G.Subgraph) : Finset (Finset G.Dart) :=
  {H ∈ X.hexFaces | X.IsAlternating M H}

/-- `M` is a *Fries structure*: a Kekulé structure (perfect matching) such that no Kekulé
structure has more benzene-like hexagonal faces. -/
def IsFriesOptimal (M : G.Subgraph) : Prop :=
  M.IsPerfectMatching ∧
    ∀ M' : G.Subgraph, M'.IsPerfectMatching → (X.friesSet M').card ≤ (X.friesSet M).card

/-- A *Clar set*: a set of hexagonal faces, no two sharing a vertex, that are all benzene-like in
one Kekulé structure. -/
def IsClarSet (Y : Finset (Finset G.Dart)) : Prop :=
  Y ⊆ X.hexFaces ∧
    (∀ H ∈ Y, ∀ H' ∈ Y, H ≠ H' →
      Disjoint (H.image (fun d : G.Dart => d.fst)) (H'.image (fun d : G.Dart => d.fst))) ∧
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ ∀ H ∈ Y, X.IsAlternating M H

/-- A *maximum* Clar set: no Clar set is larger. -/
def IsMaximumClarSet (Y : Finset (Finset G.Dart)) : Prop :=
  X.IsClarSet Y ∧ ∀ Y' : Finset (Finset G.Dart), X.IsClarSet Y' → Y'.card ≤ Y.card

end Fusene

end Spec

/-! ## The theorems -/

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Statement A for fusenes** (converse of the strong Clar–Fries conjecture). In a fusene, let
`Y` be a Clar set of maximum size and `N` a Kekulé structure in which every hexagonal face of `Y`
is benzene-like. Then flipping some subset `S` of `Y` turns `N` into a Fries structure, in which
every face of `Y` is again benzene-like. -/
theorem fusene_A (X : Spec.Fusene G) (Y : Finset (Finset G.Dart))
    (hY : X.IsMaximumClarSet Y) (N : G.Subgraph) (hN : N.IsPerfectMatching)
    (hYN : Y ⊆ X.friesSet N) :
    ∃ S ⊆ Y, X.IsFriesOptimal (Spec.flip N S) ∧ Y ⊆ X.friesSet (Spec.flip N S) := by
  sorry

/-- **Statement B for fusenes** (the strong Clar–Fries conjecture). In a fusene, the Fries set of
every Fries structure `M` contains a Clar set of maximum size. -/
theorem fusene_B (X : Spec.Fusene G) (M : G.Subgraph)
    (hM : X.IsFriesOptimal M) : ∃ Y ⊆ X.friesSet M, X.IsMaximumClarSet Y := by
  sorry

end ClarFries
