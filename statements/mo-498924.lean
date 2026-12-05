import Mathlib

/-!
# Diophantine approximation by ratios of powers

Stanley Yao Xiao, https://mathoverflow.net/questions/498924.

The question asks for an exponent strictly below the bound 2n from
Roth's theorem. Both powers are nontrivial and their exponents are
coprime. The exponent depends only on the two powers, and the constant
in the lower bound may depend on the algebraic integer and ε.
-/

namespace OMA.S_mo_498924

theorem main : ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → Nat.Coprime m n →
    ∃ η : ℝ, η < 2 * (n : ℝ) ∧
      ∀ α : ℝ, IsIntegral ℤ α → 2 ≤ (minpoly ℚ α).natDegree →
        ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
          ∀ x y : ℤ, 0 < y →
            c / Real.rpow (y : ℝ) (η + ε) ≤
              |α - (x : ℝ) ^ m / (y : ℝ) ^ n| := by
  sorry

end OMA.S_mo_498924
