import Mathlib

/-!
# OEIS A335817 / A208884: A208884 contains every odd number

Source: https://oeis.org/A335817

Credit: @max-otc

Conjecture: the sequence A208884 (a(1)=1, a(n) = (a(n-1)+n)/2^k with 2^k the largest power of 2 dividing a(n-1)+n) contains every odd positive integer. Equivalently, every term 2*k-1 occurs, so A335817(k) > 0 for all k.
Conventions: offset 1, so n ranges over n ≥ 1. The value at index 0 is an unused placeholder and is never referenced for n ≥ 1.
-/

namespace OMA.S_oeis_a335817

/-- A208884 with offset 1: a(1)=1, a(n) = (a(n-1)+n)/2^(v2(a(n-1)+n)). The value at 0 is an unused placeholder. -/
def A : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | (n+2) => (A (n+1) + (n+2)) / 2 ^ (padicValNat 2 (A (n+1) + (n+2)))

theorem main : ∀ m : ℕ, Odd m → ∃ n : ℕ, 1 ≤ n ∧ A n = m := by
  sorry

end OMA.S_oeis_a335817
