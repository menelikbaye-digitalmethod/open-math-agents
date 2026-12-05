import Mathlib

/-! # Equivalence between integrals over a reduced space
https://mathoverflow.net/questions/363166 -/
namespace OMA.S_mo_363166
/-- Localized even cohomology of a connected reduced surface. -/
abbrev Coh := TrivSqZeroExt (RatFunc ℚ) (RatFunc ℚ)
noncomputable def equivIntegral (v : ℚ) (a : Coh) : RatFunc ℚ := algebraMap ℚ (RatFunc ℚ) v * a.snd
/-- The Euler classes are `am` and `ap` times the surface generators, whose
ordinary integrals are `vm` and `vp`. The localization identity equates the
fixed-point sum with the difference of Euler integrals divided by the square
of the equivariant parameter. Vanishing requires that difference to vanish;
it does not follow from localization alone. -/
theorem main : ∀ (n : ℕ) (d : Fin n → ℕ) (w₁ w₂ : Fin n → ℤ)
    (am ap vm vp : ℚ) (um up : Coh),
    (show Coh from (RatFunc.X, algebraMap ℚ (RatFunc ℚ) am)) * um = 1 →
    (show Coh from (-RatFunc.X, -algebraMap ℚ (RatFunc ℚ) ap)) * up = 1 →
    let S : RatFunc ℚ := ∑ p : Fin n, 1 / ((d p : RatFunc ℚ) * (w₁ p : RatFunc ℚ) * (w₂ p : RatFunc ℚ) * RatFunc.X ^ 2)
    let E : RatFunc ℚ := algebraMap ℚ (RatFunc ℚ) (vm * am - vp * ap)
    equivIntegral vm um = -algebraMap ℚ (RatFunc ℚ) (vm * am) / RatFunc.X ^ 2 ∧
    equivIntegral vp up = algebraMap ℚ (RatFunc ℚ) (vp * ap) / RatFunc.X ^ 2 ∧
    (0 = S + equivIntegral vm um + equivIntegral vp up ↔ S = E / RatFunc.X ^ 2) ∧
    (0 = S + equivIntegral vm um + equivIntegral vp up → (S = 0 ↔ E = 0)) := by sorry
end OMA.S_mo_363166
