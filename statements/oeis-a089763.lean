import Mathlib

/-!
# OEIS A089763: no term is zero

Source: https://oeis.org/A089763
Credit: @max-otc

Claim: for every n ≥ 2 there is an n-digit prime whose leading digit is 1 and whose k-th digit from the left (2 ≤ k ≤ n) is a prime digit exactly when k is prime. This is the conjecture 'No term is zero'.
Conventions: a 'composite' digit is read as any non-prime digit, so 0 and 1 are allowed. This matches the data (e.g. 12203 has a 0 in position 4). a(1) = 1 is given by definition, so n starts at 2.
Not stated here: the remark that the last digit is 9 when n is composite. The source's digit convention for it is ambiguous.
-/

namespace OMA.S_oeis_a089763

/-- `Good n p`: p is a prime with n digits, leading digit 1, and for 2 ≤ k ≤ n the k-th digit
from the most significant side is prime iff k is prime. -/
def Good (n p : ℕ) : Prop :=
  p.Prime ∧ (Nat.digits 10 p).length = n ∧ (Nat.digits 10 p).getD (n - 1) 0 = 1 ∧
  ∀ k, 2 ≤ k → k ≤ n → (((Nat.digits 10 p).getD (n - k) 0).Prime ↔ k.Prime)

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ p : ℕ, Good n p := by
  sorry

end OMA.S_oeis_a089763
