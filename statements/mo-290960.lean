import Mathlib
/-! # Analytic Space with No Regular Points
https://mathoverflow.net/questions/290960

We describe the closed analytic subspace of the complex line defined by the
single equation z² = 0 in its local-model (support and stalk) presentation.
Its stalk at each point of the support is the analytic germ ring modulo the
principal equation. Nonisomorphism to every manifold stalk obstructs every
regular chart. -/
namespace OMA.S_mo_290960
open Filter Topology
abbrev G {E : Type} [NormedAddCommGroup E] (p : E) := Germ (𝓝 p) ℂ
def analyticRing {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (p : E) : Subring (G p) where
  carrier := {g | ∃ f : E → ℂ, AnalyticAt ℂ f p ∧ (↑f : G p) = g}
  one_mem' := ⟨1, analyticAt_const, rfl⟩
  zero_mem' := ⟨0, analyticAt_const, rfl⟩
  add_mem' := by rintro _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩; exact ⟨f+g,h.add k,rfl⟩
  mul_mem' := by rintro _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩; exact ⟨f*g,h.mul k,rfl⟩
  neg_mem' := by rintro _ ⟨f,h,rfl⟩; exact ⟨-f,h.neg,rfl⟩
noncomputable def z (p : ℂ) : analyticRing p := ⟨↑(id : ℂ → ℂ), id, analyticAt_id, rfl⟩
abbrev stalk (p : ℂ) := (analyticRing p) ⧸ Ideal.span ({z p ^ 2} : Set (analyticRing p))
theorem main : (Set.Nonempty {p : ℂ | p^2 = 0}) ∧ ∀ p : ℂ, p^2 = 0 → ∀ (n : ℕ) (q : Fin n → ℂ), IsEmpty (stalk p ≃+* analyticRing q) := by sorry
end OMA.S_mo_290960
