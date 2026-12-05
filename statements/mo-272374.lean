import Mathlib
/-! # When is the exponential map injective on generic subspaces?
https://mathoverflow.net/questions/272374

A sufficient condition: the exponential in tangent coordinates is an additive homomorphism with countable kernel. Genericity is expressed locally in every Grassmannian graph chart: graphs of maps from the d coordinates to the complementary k coordinates, k > 0, in arbitrary linear coordinates. -/
namespace OMA.S_mo_272374
abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev graphParam {d k : ℕ} (A : Vec d →L[ℝ] Vec k) (x : Vec d) : Vec d × Vec k := (x, A x)
theorem main : ∀ (d k : ℕ) [NeZero k] (E G : Type) [AddCommGroup E] [Module ℝ E] [AddGroup G] (exp : E →+ G), (exp.ker : Set E).Countable → ∀ (c : (Vec d × Vec k) ≃ₗ[ℝ] E), ∀ᶠ A : Vec d →L[ℝ] Vec k in residual _, Function.Injective (fun x => exp (c (graphParam A x))) := by sorry
end OMA.S_mo_272374
