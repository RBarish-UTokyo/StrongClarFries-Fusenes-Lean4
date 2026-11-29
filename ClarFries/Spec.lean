module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Specification: the strong Clar–Fries conjecture and its converse for fusenes

The definitions used by the statements of `ClarFries.fusene_A` and `ClarFries.fusene_B`, in the
namespace `ClarFries.Spec`; `Challenge.lean` copies them verbatim. This module imports only
Mathlib. The library has its own definitions (`ClarFries/Defs.lean`), in which the core results
are proved for hexagon systems; `Spec.Fusene.toLib` (in `ClarFries/Fusene.lean`) turns a fusene of
this file into a library fusene, and the two sets of definitions agree by unfolding.

A *fusene* (`Spec.Fusene`) is a finite simple graph with a rotation system satisfying Euler's
formula `|V| + |F| = |E| + 2` (`F` the set of faces), with a designated outer face, such that
every other face is a hexagon: six darts with six distinct tails (the field `hexagon`; these faces
are `Fusene.hexFaces`). It is 2-connected, every vertex has degree two or three, and a vertex of
degree two lies on the outer face. In chemical terms it is the graph of the carbon atoms and
carbon–carbon bonds of a polycyclic aromatic hydrocarbon, drawn in the plane.

A Kekulé structure is a perfect matching (its edges are the double bonds). A hexagonal face is
*benzene-like* in `M` (`Fusene.IsAlternating`) if its bonds alternate between bonds of `M` and
other bonds; the *Fries set* of `M` (`Fusene.friesSet`) is the set of hexagonal faces that are
benzene-like in `M`; a *Fries structure* (`Fusene.IsFriesOptimal`) is a Kekulé structure whose
Fries set is as large as possible; a *Clar set* (`Fusene.IsClarSet`) is a set of hexagonal faces,
no two sharing a vertex, all benzene-like in one Kekulé structure; a *maximum Clar set*
(`Fusene.IsMaximumClarSet`) is a Clar set of the largest size. `flip N S` exchanges the double
and single bonds of `N` on the boundaries of the faces in `S`.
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

end ClarFries
