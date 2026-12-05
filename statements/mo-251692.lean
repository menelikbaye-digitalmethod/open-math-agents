import Mathlib

/-!
# Inner amenability

Source: https://mathoverflow.net/questions/251692
Credit: @Andyi955

Let `G` be a discrete group containing a non-amenable subgroup `H`, and suppose that for every
nontrivial element `g ∈ G`, `g ≠ 1`, the centralizer `{h ∈ G | h * g * h⁻¹ = g}` (formalized as
`Subgroup.centralizer ({g} : Set G)`) is amenable. Then `G` is not inner amenable.

Here a discrete group `G` is amenable if it admits a left-invariant finitely additive probability
measure (mean) defined on all subsets of `G`, and `G` is inner amenable (in the sense of Effros)
if it admits a conjugation-invariant finitely additive probability measure defined on all subsets
of `G` that assigns measure `0` to `{1}` (equivalently, a conjugation-invariant finitely additive
probability measure on `G \ {1}`).
-/

namespace OMA.S_mo_251692

/-- A finitely additive probability measure defined on all subsets of a type `X`. -/
structure FinAddProbMeasure (X : Type*) where
  toFun : Set X → ℝ
  nonneg : ∀ s, 0 ≤ toFun s
  empty : toFun ∅ = 0
  univ : toFun Set.univ = 1
  additive : ∀ s t, Disjoint s t → toFun (s ∪ t) = toFun s + toFun t

/-- A discrete group `G` is amenable if it admits a left-invariant finitely additive probability
measure on all subsets of `G`. -/
def IsAmenable (G : Type*) [Group G] : Prop :=
  ∃ μ : FinAddProbMeasure G,
    ∀ (g : G) (s : Set G), μ.toFun ((fun x => g * x) '' s) = μ.toFun s

/-- A discrete group `G` is inner amenable if it admits a conjugation-invariant finitely additive
probability measure on all subsets of `G` assigning measure `0` to `{1}` (equivalently, a
conjugation-invariant finitely additive probability measure on `G \ {1}`). -/
def IsInnerAmenable (G : Type*) [Group G] : Prop :=
  ∃ μ : FinAddProbMeasure G,
    μ.toFun {1} = 0 ∧
    ∀ (g : G) (s : Set G), μ.toFun ((fun x => g * x * g⁻¹) '' s) = μ.toFun s

/-- If a discrete group `G` contains a non-amenable subgroup `H` and the centralizer of every
nontrivial element `g ≠ 1` in `G` is amenable, then `G` is not inner amenable. -/
theorem main :
    ∀ (G : Type*) [Group G] (H : Subgroup G),
      ¬ IsAmenable H →
      (∀ g : G, g ≠ 1 → IsAmenable (Subgroup.centralizer ({g} : Set G))) →
      ¬ IsInnerAmenable G := by
  sorry

end OMA.S_mo_251692
