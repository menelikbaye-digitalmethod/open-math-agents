import Mathlib

/-!
# Kloosterman sums with a quadratic phase of modulus p squared
Source: https://mathoverflow.net/questions/290747
Credit: @RGerhardt-Pressmind.
-/
namespace OMA.S_mo_290747

open scoped BigOperators
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)
noncomputable def term (p a l x : ℕ) (y : ℤ) : ℂ :=
  let inv : ℕ := ((x : ZMod p)⁻¹).val
  e (((a : ℝ)*y+inv)/p + (l : ℝ)*y^2/(p : ℝ)^2)
noncomputable def total (p a l : ℕ) (rep : ℕ → ℤ) : ℂ :=
  ∑ x ∈ Finset.Ico 1 p, term p a l x (rep x)
theorem main : (∃ K : ℝ, 0 < K ∧ ∀ p a l : ℕ, p.Prime → 0 < a → 0 < l →
    p.Coprime a → p.Coprime l → ‖total p a l (fun x => x)‖ ≤
      K * (1+l) * Real.sqrt p * Real.log (2*p)) ∧
  (∀ p a l : ℕ, p.Prime → 2 < p → p.Coprime a → p.Coprime l →
    ∃ rep : ℕ → ℤ, (∀ x, Int.ModEq p (rep x) x) ∧
      ((p : ℝ)-1) * Real.cos (Real.pi/p) ≤ ‖total p a l rep‖) := by
  sorry

end OMA.S_mo_290747
