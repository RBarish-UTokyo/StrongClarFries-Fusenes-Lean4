# A proof of the strong Clar–Fries conjecture and its converse for fusenes, in Lean 4

A Lean 4 and Mathlib proof of the strong Clar–Fries conjecture and its converse for fusenes. A
*fusene* is the graph of the carbon atoms and carbon-carbon bonds of a polycyclic aromatic
hydrocarbon, drawn in the plane: it is 2-connected, every face other than the outer face is a
hexagon, every carbon atom has two or three neighbours, and an atom with two neighbours lies on the
outer face (precise definition below). For every fusene, Lean proves:

* **(A) Converse of the strong Clar–Fries conjecture.** For every maximum Clar set `Y` and every
  Kekulé structure `N` in which every hexagonal face of `Y` is benzene-like, exchanging the single
  and double bonds within some of the faces of `Y` turns `N` into a Fries structure in which `Y` is
  still benzene-like. In particular, every maximum Clar set consists of benzene-like hexagonal faces
  of some Fries structure.
* **(B) The strong Clar–Fries conjecture** (Conjecture 2 of Fowler, Myrvold and Bird, 2012). The
  benzene-like hexagonal faces of every Fries structure include a maximum Clar set.

When a fusene has no Kekulé structure, both statements hold vacuously. Fusenes are finite graphs
with a rotation system satisfying Euler's formula; Kekulé structures are Mathlib perfect
matchings. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

The Lean proof is based on a prose proof (by Robert D. Barish), which will appear in a forthcoming
manuscript.

Author and maintainer: Robert D. Barish ([rbarish@ims.u-tokyo.ac.jp](mailto:rbarish@ims.u-tokyo.ac.jp)).

## Contents

* `Challenge.lean`: the fixed statement (2 theorems, each `sorry`), SHA-256 `78f358b88cc4ad3d1dde5c6be15f0b15d468b30e17d181f6e41e9b462042be6e` (193 lines).
* `ClarFries/Spec.lean`: the definitions of `Challenge.lean`, verbatim, as a library module
  (namespace `ClarFries.Spec`; it imports only Mathlib).
* `ClarFries/Fusene.lean`: the 2 theorems, stated exactly as in `Challenge.lean`, and the map
  `Spec.Fusene.toLib` to the library's own definitions (`ClarFries/Defs.lean`).
* `Solution.lean`: imports `ClarFries.Fusene` (never `Challenge`), which states and proves the 2
  theorems.
* `ClarFries/`: the library modules (24); `ClarFries.lean` imports all of them.
* `Audit.lean`: prints the axioms of the 2 theorems and of the main lemmas they rest on.
* `comparator.json`: the configuration of `lake comparator`.
* `formalization.yaml`: metadata (schema v0.4).

## Compared theorems

| Lean | Statement |
|---|---|
| `ClarFries.fusene_A` | (A) Converse of the strong Clar–Fries conjecture, for fusenes |
| `ClarFries.fusene_B` | (B) The strong Clar–Fries conjecture, for fusenes |

## What is proved, exactly

This section states every notion used by `Challenge.lean` in mathematical language, next to the
Lean definition that encodes it (all in `ClarFries/Spec.lean`, namespace `ClarFries.Spec`, copied
verbatim into `Challenge.lean`).

### Graphs, darts and drawings

* **Molecular graph.** `G : SimpleGraph V` is a finite simple graph (`[Fintype V]`): its vertices
  are the carbon atoms and its edges the carbon–carbon bonds; hydrogen atoms are omitted.
* **Darts.** A dart is an ordered pair `d = (u, v)` of adjacent atoms (Mathlib's `G.Dart`), a bond
  with a direction; `d.fst = u` is its tail, `d.snd = v` its head, and `d.symm = (v, u)` the
  reverse dart (`dartReverse`).
* **Rotation system.** A plane drawing is recorded combinatorially by the cyclic order of the
  bonds around each atom: a permutation `rot` of the darts such that `rot d` has the same tail as
  `d` (`rot_fst`) and the darts leaving any atom form a single cycle of `rot` (`rot_sameCycle`).
* **Faces.** The face permutation is `faceNext rot d = rot d.symm`: walking along the boundary of
  a face, the dart after `d` is obtained by turning at the head of `d`. A *face* is an orbit of
  `faceNext rot`, i.e. the set of darts that run along its boundary (`faceOf`, `faces`).
* **The plane.** For a connected graph, a rotation system describes a drawing on a closed
  orientable surface whose faces are the orbits above, and the surface is the sphere exactly when
  Euler's formula `|V| + |faces| = |E| + 2` holds; choosing one face as the unbounded *outer face*
  then gives a drawing in the plane, without crossings. This classical correspondence between
  rotation systems and drawings (Heffter, Edmonds) is the modelling step of the formalization and
  is not itself proved in Lean: in Lean, "drawn in the plane" *means* "a rotation system satisfying
  Euler's formula, with a designated outer face".
* **Hexagonal faces.** In a fusene (below) every face other than the outer face has exactly six
  darts whose six tails are distinct atoms (the field `hexagon`); these faces are
  `Fusene.hexFaces`. Each is a face bounded by a cycle through six carbon atoms.

### Kekulé structures, Fries structures and Clar sets

* **Kekulé structure.** A perfect matching `M : G.Subgraph` (`M.IsPerfectMatching`, Mathlib): a
  set of bonds such that every atom lies on exactly one of them. Its bonds are the double bonds;
  all other bonds are single.
* **Benzene-like face.** A hexagonal face `H` is benzene-like in `M` (`Fusene.IsAlternating M H`) if
  its bonds alternate around it: for every boundary dart `d` of `H`, the bond of `d` is double
  exactly when the next bond along the boundary is single. For a hexagon and a perfect matching this
  says precisely that three of its six bonds, every other one, are double bonds of `M`.
* **Fries set.** `friesSet M` is the set of hexagonal faces that are benzene-like in `M`, written
  Fr(M).
* **Fries structure.** `IsFriesOptimal M`: `M` is a Kekulé structure and no Kekulé structure has
  more benzene-like faces, i.e. |Fr(M)| = F, the *Fries number* (the maximum of |Fr(M')| over all
  Kekulé structures `M'`).
* **Clar set.** `IsClarSet Y`: `Y` is a set of hexagonal faces, no two of which share an atom,
  and some Kekulé structure `M` makes all of them benzene-like (`Y ⊆ Fr(M)`; `M` *shows* `Y`). The
  faces of a Clar set are its *sextets*. A Clar set is a set of faces, not a Kekulé structure.
* **Maximum Clar set.** `IsMaximumClarSet Y`: `Y` is a Clar set and no Clar set has more faces;
  its size is the *Clar number* C.
* **Flip.** `flip N S` is the set of bonds obtained from `N` by exchanging double and single bonds
  on the boundaries of the faces of `S` (a bond on the boundary of a face of `S` is double in
  `flip N S` exactly when it is single in `N`; every other bond is as in `N`). For a set `S` of
  pairwise atom-disjoint hexagonal faces that are benzene-like in `N`, this replaces the three
  double bonds of every face of `S` by the three single bonds between them.

### Fusenes

A **fusene** (`ClarFries.Spec.Fusene G`) is a molecular graph `G` with a rotation system such that

1. Euler's formula `|V| + |faces| = |E| + 2` holds (`euler`), so `G` is drawn in the plane;
2. one face `outer` is designated as the outer face (`outer`, `outer_mem`);
3. every face other than the outer face has six darts with six distinct atoms (`hexagon`): every
   bounded face is a hexagon;
4. `G` is 2-connected (`twoConnected`, `TwoConnected`: at least three atoms, connected, and still
   connected after the removal of any one atom);
5. every atom has two or three neighbours (`degree_two_or_three`);
6. every atom with two neighbours lies on the boundary of the outer face (`degree_two`).

Equivalently: a 2-connected plane graph in which every bounded face is a hexagon, every vertex has
degree 2 or 3, and every vertex not on the boundary of the outer face has degree 3. This is exactly
the working definition of a benzenoid in Fowler, Myrvold and Bird (2012, Section 2). It includes the
benzenoids in the narrower sense (fusenes drawn on the honeycomb lattice) and the helicenes with six
or more hexagonal faces, which cannot be drawn on the lattice. These identifications of molecules
with fusenes are chemistry, not part of the Lean development.

### The two theorems

Let `X : Spec.Fusene G`.

* **(A) `ClarFries.fusene_A`.** For every maximum Clar set `Y` and every Kekulé structure `N`
  showing it (`Y ⊆ Fr(N)`), there is `S ⊆ Y` such that `flip N S` is a Fries structure and every
  face of `Y` is still benzene-like in it (`Y ⊆ Fr(flip N S)`). Since every Clar set is shown by
  some Kekulé structure, every maximum Clar set consists of benzene-like faces of some Fries
  structure, and that Fries structure is reached from *any* Kekulé structure showing the set by
  flipping some of its sextets.
* **(B) `ClarFries.fusene_B`.** For every Fries structure `M` there is a maximum Clar set
  `Y ⊆ Fr(M)`: the benzene-like hexagonal faces of every Fries structure include a maximum Clar set.
  This is the strong Clar–Fries conjecture, Conjecture 2 of Fowler, Myrvold and Bird (2012), for the
  class of graphs they define. For a fusene with a Kekulé structure it implies their Conjecture 1
  (the weak form), since a Fries structure then exists; that implication is not stated in Lean.

If a fusene has no Kekulé structure, it has no Clar set and no Fries structure, and both
statements hold vacuously. No hypothesis beyond `X : Fusene G` is assumed.

## Checking

Toolchain `leanprover/lean4:v4.35.0-rc2`; Mathlib `065356127b1d` (`lakefile.toml`).

```bash
lake exe cache get && lake build
lake env lean Audit.lean          # every theorem: [propext, Classical.choice, Quot.sound] or fewer
lake comparator --config comparator.json --paranoid
```

Comparator needs `bwrap` and the toolchain's `bin` directory (which holds `nanoda_bin`) on
`PATH`. It checks that `Solution.lean` proves exactly the statements of `Challenge.lean` and
replays the proof with the toolchain's independent kernels.

## License

Apache-2.0 (`LICENSE`).
