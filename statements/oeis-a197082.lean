import Mathlib

/-!
# A197082: smallest number with n prime factors not divisible by an earlier term

Source: https://oeis.org/A197082
Credit: @jarrettbranch

A197082: `a(n)` is the smallest number with `n` prime divisors (counted with multiplicity) which
is not divisible by `a(k)` for any `k < n`: `2, 9, 75, 625, 5145, 42875, ...` (offset 1). The
entry records: *Conjecture: every proper divisor of a member of this sequence divides infinitely
many numbers in the sequence.*

Conventions:
* "`n` prime divisors counted with multiplicity" is `ArithmeticFunction.cardFactors m = n`
  (`Ω(m) = n`).
* `terms n` is the list `[a(1), ..., a(n+1)]`, and `a n` is its last entry, `a(n+1)`. A suitable
  number always exists (e.g. `p^(n+2)` for a prime `p` larger than every earlier term), so `sInf`
  is the actual minimum.
* A proper divisor of `a(n)` is a divisor `d ≠ a(n)` (this includes `d = 1`).
-/

namespace OMA.S_oeis_a197082

/-- `terms n = [a(1), ..., a(n+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | n + 1 =>
    let L := terms n
    L ++ [sInf {m | ArithmeticFunction.cardFactors m = n + 2 ∧ ∀ x ∈ L, ¬ x ∣ m}]

/-- `a n = a(n+1)`, the `(n+1)`-th term of A197082. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getLast?.getD 0

/-- OEIS A197082 conjecture: every proper divisor of a term divides infinitely many terms. -/
theorem main : ∀ n d : ℕ, d ∣ a n → d ≠ a n → {k : ℕ | d ∣ a k}.Infinite := by
  sorry

end OMA.S_oeis_a197082
