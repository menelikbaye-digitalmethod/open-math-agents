import Mathlib
/-! # What circumstances guarantee a p-adic affine conjugacy map will be a rational function?
https://mathoverflow.net/questions/471827
-/
namespace OMA.S_mo_471827
abbrev K := ℚ_[2]
noncomputable def step (a b x : K) : K := by classical exact if x = 0 then 0 else a*x + b * (2 : K)^x.valuation
/-- Normalized conjugacy: each nonzero point retains its valuation, so that the successive binary digit positions along the orbit are preserved. -/
def Normalized (b : K) (T : K ≃ₜ K) : Prop := T 0 = 0 ∧ (∀ x, (T x).valuation = x.valuation) ∧ (∀ x, T (2*x) = 2*T x) ∧ ∀ x, T (step 1 b x) = step 1 (-1) (T x)
/-- Eventually periodic expansions correspond to embedded rationals. -/
def Periodic (x : K) : Prop := ∃ r : ℚ, x = r
theorem main : ∀ (b : ℚ) (hb : (b : K) ≠ 0) (hu : (b : K).valuation = 0), ∃ T : K ≃ₜ K, (∀ x, T x = -x / b) ∧ Normalized b T ∧ ∀ x, Periodic x → Periodic (T x) := by sorry
end OMA.S_mo_471827
