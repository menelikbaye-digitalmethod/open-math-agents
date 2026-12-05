import Mathlib

/-!
# OEIS A381003: lexicographically earliest sequence with a(0) = 0 and a(n) = a(n + a(n)) - a(n - a(n)) > 0

Source: https://oeis.org/A381003
Credit: @max-otc

Claim (conjecture in the comments): a(n) < n for all n > 1, where a(m) = 0 for m < 0.
Conventions: offset 0; the recurrence is required for n ≥ 1 (it is stated as a(n) + a(n - a(n)) = a(n + a(n)) with a(<0) = 0, and a(n) > 0).
The sequence is characterized as a lexicographically least valid sequence, so the claim is about any such sequence. It is vacuous if none exists.
-/

namespace OMA.S_oeis_a381003

/-- Value of `b` at `n - k`, taken as 0 when `n - k < 0`. -/
def shiftVal (b : ℕ → ℕ) (n k : ℕ) : ℕ := if k ≤ n then b (n - k) else 0

/-- `b` is a valid sequence: b 0 = 0 and for n ≥ 1, b n > 0 and b n = b (n + b n) - b (n - b n). -/
def Valid (b : ℕ → ℕ) : Prop :=
  b 0 = 0 ∧ ∀ n, 1 ≤ n → 0 < b n ∧ b n + shiftVal b n (b n) = b (n + b n)

/-- `b` is the lexicographically earliest valid sequence. -/
def LexLeast (b : ℕ → ℕ) : Prop :=
  Valid b ∧ ∀ c, Valid c → ∀ m, (∀ i < m, b i = c i) → b m ≤ c m

theorem main : ∀ b : ℕ → ℕ, LexLeast b → ∀ n, 1 < n → b n < n := by
  sorry

end OMA.S_oeis_a381003
