import Mathlib

/-!
# A252666: Let k be the smallest number such that s(k) = odd part of digital sum of 2^k is multiple of prime(n); then a(n)=k, if s(k) = prime(n). Otherwise, or if there is no such k, a(n)=0.

Source: https://oeis.org/A252666
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A252666 (Vladimir Shevelev, Dec 20 2014): We conjecture
that k in the definition exists for every n>=3.

Conventions:
* The sequence has offset 3 (data 5, 4, 7, 8, 47, 12, 42, 19, 20, 24, 23, 28, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* The digital sum of 2^k is `(Nat.digits 10 (2^k)).sum` and its odd part is obtained by dividing
  by the largest power of 2 dividing it (`padicValNat 2`); this is the helper `s`. The conjecture
  says that for every n >= 3 some k with s(k) a multiple of prime(n) exists.
-/

namespace OMA.S_oeis_a252666

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- s(k): the odd part of the digital sum of 2^k. -/
def s (k : ℕ) : ℕ :=
  (Nat.digits 10 (2 ^ k)).sum / 2 ^ padicValNat 2 (Nat.digits 10 (2 ^ k)).sum

/-- The conjecture recorded in A252666. -/
theorem main : ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, pr n ∣ s k := by
  sorry

end OMA.S_oeis_a252666
