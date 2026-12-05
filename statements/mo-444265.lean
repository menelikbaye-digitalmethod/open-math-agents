import Mathlib

/-!
Yanjun Han asks how to certify positivity of the difference kernel with
nonnegative coefficients (https://mathoverflow.net/questions/444265).
A criterion using the points alone is to check the unweighted sum on
every finite list. Entries of a list may coincide.
-/

namespace OMA.S_mo_444265

theorem main : ∀ f : ℝ → ℝ,
    (∀ (n : ℕ) (x c : Fin n → ℝ), (∀ i, 0 ≤ c i) →
      0 ≤ ∑ i, ∑ j, c i * c j * f (x i - x j)) ↔
    (∀ (n : ℕ) (x : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, f (x i - x j)) := by sorry

end OMA.S_mo_444265
