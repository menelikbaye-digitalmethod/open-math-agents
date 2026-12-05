import Mathlib

/-!
# OEIS A351243: Counterexamples to a conjecture of Selfridge and Lacampagne

Source: https://oeis.org/A351243
Credit: @YevhenDiachenko0

The entry records the conjecture of Selfridge and Lacampagne: every natural number `k` not
divisible by 3 can be written as the quotient of two terms chosen from A147991.
A147991 is the sequence `S` such that 1 is in `S` and if `x` is in `S`, then `3x - 1` and `3x + 1`
are in `S` (1, 2, 4, 5, 7, 11, 13, 14, 16, 20, 22, ...); here it is the inductive predicate `S`
(the smallest such set; `3 * x - 1` is natural subtraction, harmless because every term is >= 1).
`main` states the conjecture as written: for every `k >= 1` with `3` not dividing `k` there are
terms `a`, `b` of A147991 with `b = k * a`. (A351243 lists the counterexamples 247, 277, ...)
-/

namespace OMA.S_oeis_a351243

/-- Membership in A147991: the smallest set containing `1` and closed under
`x ↦ 3x - 1` and `x ↦ 3x + 1`. -/
inductive S : ℕ → Prop
  | one : S 1
  | minus (x : ℕ) : S x → S (3 * x - 1)
  | plus (x : ℕ) : S x → S (3 * x + 1)

theorem main : ∀ k : ℕ, 0 < k → ¬ 3 ∣ k → ∃ a b : ℕ, S a ∧ S b ∧ b = k * a := by
  sorry

end OMA.S_oeis_a351243
