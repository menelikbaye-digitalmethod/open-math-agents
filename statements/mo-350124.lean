import Mathlib

/-! # Lie derivatives of sections of natural vector bundles
Source: https://mathoverflow.net/questions/350124

Local atlas formulation. `b i` parametrizes the base chart on `U i`, `c i`
is its coordinate map, and `e i x` is a linear fiber coordinate. `flow` is
the forward local flow and `pull t x` the fiber action of its inverse. Maps
are extended arbitrarily outside their domains. `D i` is any open flow tube
about time zero on which source and target are in chart `i`. The smoothness
assumption on the action on a free fiber variable is regularity of the
natural vector bundle applied to the inverse flow family (parametrized at
the forward image). It does not assume smoothness of the Lie derivative.
The assertion gives a single section with the defining time derivatives in
every chart, smooth in every bundle coordinate. -/
namespace OMA.S_mo_350124
open scoped ContDiff

theorem main :
    ∀ {B ι E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      {F : B → Type} [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
      (U : ι → Set E) (b : ι → E → B) (c : ι → B → E)
      (e : ∀ (i : ι) x, F x ≃ₗ[ℝ] V)
      (flow : ℝ → B → B) (pull : ∀ t x, F (flow t x) →ₗ[ℝ] F x)
      (s : ∀ x, F x) (D : ι → Set (E × ℝ)),
      (∀ x, ∃ i p, p ∈ U i ∧ b i p = x) →
      (∀ x, flow 0 x = x) →
      (∀ i, IsOpen (D i)) → (∀ i p, p ∈ U i → (p,0) ∈ D i) →
      (∀ i (q : E × ℝ), q ∈ D i → c i (flow q.2 (b i q.1)) ∈ U i ∧
        b i (c i (flow q.2 (b i q.1))) = flow q.2 (b i q.1)) →
      (∀ i, ContDiffOn ℝ ∞ (fun q : E × ℝ => c i (flow q.2 (b i q.1))) (D i)) →
      (∀ i, ContDiffOn ℝ ∞ (fun q : (E × ℝ) × V =>
        e i (b i q.1.1) (pull q.1.2 (b i q.1.1)
          ((e i (flow q.1.2 (b i q.1.1))).symm q.2))) (D i ×ˢ Set.univ)) →
      (∀ i, ContDiffOn ℝ ∞ (fun p => e i (b i p) (s (b i p))) (U i)) →
      ∃ L : ∀ x, F x,
        (∀ i p, p ∈ U i → HasDerivAt
          (fun t => e i (b i p) (pull t (b i p) (s (flow t (b i p)))))
          (e i (b i p) (L (b i p))) 0) ∧
        (∀ i, ContDiffOn ℝ ∞ (fun p => e i (b i p) (L (b i p))) (U i)) := by sorry

end OMA.S_mo_350124
