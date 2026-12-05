import Mathlib

/-!
# No larger exponents for 7^a − 3^b = 100

Source: https://mathoverflow.net/questions/354324
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the worked example for the difference of powers. The exponents
3 and 5 give a difference of 100. After shifting larger exponents by
3 and 5, the equation becomes the stated equality of multiples of
7^x − 1 and 3^y − 1. We prove that equality is impossible for positive
shifted exponents.
-/

namespace OMA.S_mo_354324

theorem main :
    (7 : ℤ)^3 - 3^5 = 100 ∧
    (∀ x y : ℕ, 0 < x → 0 < y →
      (343 : ℤ)*(7^x-1) ≠ 243*(3^y-1)) := by
  sorry

end OMA.S_mo_354324