import Mathlib

/-!
# A307512: a(n) is the smallest k > 2^n such that 2^(k-1) == 1 (mod (2^n-1)*k).

Source: https://oeis.org/A307512
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A307512 (Thomas Ordowski, Apr 12 2019): Conjecture:
a(n) is composite if and only if n = 2^j and 2^(2^j) + 1 is composite (presumably for all j > 4).

Conventions:
* The sequence has offset 1 (data 3, 5, 13, 17, 41, 67, 197, 257, 523, 1031, 2069, 4129, ...).
* a(n) is the least k > 2^n with 2^(k-1) == 1 (mod (2^n-1)*k) (`IsLeast`, congruence `Nat.ModEq`);
  since a(n) > 2, it is composite exactly when it is not prime. Likewise 2^(2^j) + 1 > 1 is
  composite exactly when it is not prime. The statement is for all n >= 1; the parenthetical
  remark is not part of the statement.
-/

namespace OMA.S_oeis_a307512

/-- The conjecture recorded in A307512. -/
theorem main : ∀ n k : ℕ, 1 ≤ n → IsLeast {k : ℕ | 2 ^ n < k ∧ 2 ^ (k - 1) ≡ 1 [MOD (2 ^ n - 1) * k]} k →
    (¬ k.Prime ↔ ∃ j : ℕ, n = 2 ^ j ∧ ¬ (2 ^ 2 ^ j + 1).Prime) := by
  sorry

end OMA.S_oeis_a307512
