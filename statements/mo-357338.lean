import Mathlib
/-! # FLT and integral points on elliptic curves: elementary constraint
https://mathoverflow.net/questions/357338 -/
namespace OMA.S_mo_357338
theorem main : ∀ (x y t : ℤ) (n : ℕ), 0 < n → IsCoprime x y → x*y*(x+y) = t^n →
 (2^n ∣ x ∧ ¬ 2 ∣ y ∧ ¬ 2 ∣ x+y) ∨ (2^n ∣ y ∧ ¬ 2 ∣ x ∧ ¬ 2 ∣ x+y) ∨ (2^n ∣ x+y ∧ ¬ 2 ∣ x ∧ ¬ 2 ∣ y) := by sorry
end OMA.S_mo_357338
