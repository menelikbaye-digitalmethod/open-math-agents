import Mathlib

/-!
# Counter example to lifting contractibility of a topological space

Source: https://mathoverflow.net/questions/322058 (asked by thibaud lemanissier)
Credit: formalized by @fabiengrilleau

The question asks for a simple example of an open proper continuous map `φ : X → Y` between
topological spaces such that
* `Y` is contractible and locally contractible;
* for every `y ∈ Y`, the fiber `φ⁻¹({y})` is contractible;
* `X` is not contractible.
The asker has a complicated example (a Berkovich space) and asks whether a simple one exists.

No answer was posted when the page and its comments were read on 2026-11-29 UTC. A comment proposes
the projection of the closed topologist's sine curve onto `[0, 1]`; the asker shows that this map
is not open, and the proposer agrees. Another comment links a related Mathematics Stack Exchange
question, and the asker recalls that no such example exists among compact CW complexes (Smale's
Vietoris mapping theorem for homotopy). The example below and its proof are this submission's own.

Formalization. The statement asserts that one explicit six-point example has all the properties.
* `X = Pt` has six points `⟨l, i⟩`, two on each of the levels `l = 0, 1, 2`. A set is open when,
  together with any of its points, it contains every point of every lower level. (This is the
  minimal finite model of the 2-sphere; it is T₀ but not Hausdorff. The question does not ask for
  Hausdorff or T₁ spaces.)
* `Y = Prop` with Mathlib's Sierpiński topology `sierpinskiSpace`: the open sets are `∅`, `{True}`
  and the whole space.
* `φ = phi` sends the two points of level 0 and the point `⟨1, 0⟩` to `True`, and the other three
  points to `False`.
"Locally contractible" is stated in both of Mathlib's senses: `LocallyContractibleSpace` (every
neighbourhood `U` of a point contains a neighbourhood `V` of it whose inclusion into `U` is
null-homotopic) and the stronger `StronglyLocallyContractibleSpace` (every point has a basis of
neighbourhoods that are contractible subspaces). Fibers carry the subspace topology. `IsProperMap`
is Mathlib's (Bourbaki) proper map, which includes continuity.
-/

namespace OMA.S_mo_322058

/-- The six points: `⟨l, i⟩` is point `i` of level `l`. -/
structure Pt where
  /-- the level, `0`, `1` or `2` -/
  level : Fin 3
  /-- which of the two points of that level -/
  idx : Fin 2
  deriving DecidableEq, Fintype

/-- Open sets of `Pt`: sets that contain every point of a lower level than any of their points. -/
instance : TopologicalSpace Pt where
  IsOpen s := ∀ p ∈ s, ∀ q : Pt, q.level < p.level → q ∈ s
  isOpen_univ := fun _ _ _ _ => Set.mem_univ _
  isOpen_inter := fun _ _ hs ht p hp q hq => ⟨hs p hp.1 q hq, ht p hp.2 q hq⟩
  isOpen_sUnion := fun _ h p ⟨t, ht, hpt⟩ q hq => ⟨t, ht, h t ht p hpt q hq⟩

/-- The map `φ : Pt → Prop`: `True` exactly on the two points of level `0` and on `⟨1, 0⟩`. -/
def phi (p : Pt) : Prop :=
  p.level = 0 ∨ p = ⟨1, 0⟩

theorem main :
    Continuous phi ∧ IsOpenMap phi ∧ IsProperMap phi ∧
    ContractibleSpace Prop ∧ LocallyContractibleSpace Prop ∧
    StronglyLocallyContractibleSpace Prop ∧
    (∀ y : Prop, ContractibleSpace (phi ⁻¹' {y})) ∧
    ¬ ContractibleSpace Pt := by
  sorry

end OMA.S_mo_322058
