import Mathlib
/-! # Time-dependent Sobolev spaces
https://mathoverflow.net/questions/249652
-/
namespace OMA.S_mo_249652
open MeasureTheory Set
noncomputable abbrev X := Lp ℝ 2 (volume : Measure ℝ)
abbrev Jet := X × X × X
noncomputable def weakX (u v : X) : Prop := ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → (∫ x, deriv φ x * u x) = -(∫ x, φ x * v x)
def spatial (j : Jet) : Prop := weakX j.1 j.2.1 ∧ weakX j.2.1 j.2.2
noncomputable def H1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) (u v : ℝ → E) : Prop :=
 let μ := volume.restrict (Ioo a b)
 MemLp u 2 μ ∧ MemLp v 2 μ ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b → Integrable (fun t => deriv φ t • u t) μ ∧ Integrable (fun t => φ t • v t) μ ∧ (∫ t, deriv φ t • u t ∂μ) = -(∫ t, φ t • v t ∂μ)
/-- For any H¹ curve in the graph realization of H² (in particular the product curve in the question), its Laplacian has the projected weak derivative. -/
theorem main : ∀ a b : ℝ, a < b → ∀ u v : ℝ → Jet, (∀ᵐ t ∂volume.restrict (Ioo a b), spatial (u t) ∧ spatial (v t)) → H1 a b u v → H1 a b (fun t => (u t).2.2) (fun t => (v t).2.2) := by sorry
end OMA.S_mo_249652
