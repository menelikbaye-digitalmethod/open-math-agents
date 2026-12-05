import Mathlib

/-!
# OEIS A246780: strictly increasing terms of A246778

Source: https://oeis.org/A246780

Credit: @max-otc

Claim: a(n) = n + 5 for all n > 15, where A246778(n) = floor(prime(n)^(1+1/n)) - prime(n).
Conventions: offset 1. `b n` is A246778(n) for n ≥ 1, with prime(n) = Nat.nth Nat.Prime (n-1).
`a 1 = b 1`, and a(k+1) is the first term of b, positioned after the first occurrence of a(k), that is greater than a(k).
`a 0` is a junk value and is not used in the claim.
-/

namespace OMA.S_oeis_a246780

/-- A246778(n) = floor(prime(n)^(1+1/n)) - prime(n), for n ≥ 1. -/
noncomputable def b (n : ℕ) : ℕ :=
  ⌊((Nat.nth Nat.Prime (n - 1) : ℕ) : ℝ) ^ (1 + 1 / (n : ℝ))⌋₊ - Nat.nth Nat.Prime (n - 1)

/-- Position of the first appearance of value v in b (indices ≥ 1). -/
noncomputable def firstPos (v : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ b m = v}

/-- Next value: first term of b after the first occurrence of v that exceeds v. -/
noncomputable def nextVal (v : ℕ) : ℕ := b (sInf {m : ℕ | firstPos v < m ∧ v < b m})

/-- Zero-based recursion for the strictly increasing terms. -/
noncomputable def seq : ℕ → ℕ
  | 0 => b 1
  | k + 1 => nextVal (seq k)

/-- A246780 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := seq (n - 1)

theorem main : ∀ n : ℕ, 15 < n → a n = n + 5 := by
  sorry

end OMA.S_oeis_a246780
