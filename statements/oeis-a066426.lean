import Mathlib

/-!
# A066426: least k with phi(n+k) = phi(n) + phi(k)

Source: https://oeis.org/A066426
Credit: @jarrettbranch

A066426 gives conjectured values of `a(n)`, the least natural number `k` such that
`phi(n+k) = phi(n) + phi(k)` if such `k` exists, and `0` otherwise:
`2, 1, 0, 4, 4, 4, 14, ...`. The entry records: *The values of a(3), a(15) and a(21) listed above,
namely 0, are conjectural. There is no natural number k < 10^6 satisfying the "homomorphic
condition" phi(n+k) = phi(n) + phi(k) for n = 3, 15, 21.*

Conventions:
* "Natural number `k`" means `k ≥ 1`, as in the data (e.g. `a(2) = 1`). For `k = 0` the condition
  holds trivially, since `phi(0) = 0` in Mathlib.
* `main` states the conjectured zeros: for `n = 3, 15, 21` no `k ≥ 1` satisfies the condition.
-/

namespace OMA.S_oeis_a066426

/-- `k` satisfies the homomorphic condition for `n`: `phi(n+k) = phi(n) + phi(k)`. -/
def Homomorphic (n k : ℕ) : Prop := Nat.totient (n + k) = Nat.totient n + Nat.totient k

/-- OEIS A066426 conjecture: `a(3) = a(15) = a(21) = 0`, i.e. for `n ∈ {3, 15, 21}` there is no
natural number `k ≥ 1` with `phi(n+k) = phi(n) + phi(k)`. -/
theorem main : ∀ n ∈ ({3, 15, 21} : Finset ℕ), ¬ ∃ k : ℕ, 1 ≤ k ∧ Homomorphic n k := by
  sorry

end OMA.S_oeis_a066426
