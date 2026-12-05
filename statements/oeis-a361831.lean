import Mathlib

/-!
# OEIS A361831: first member of A106843 with digit sum n

Source: https://oeis.org/A361831
Credit: Sudharsan Rajendiran

A361831(n) (offset 2) is the first member of A106843 (numbers of the form `3^i * prime(j)`,
`i ≥ 0`, `j > 0`) whose sum of decimal digits is `n`. The entry records two conjectures: `a(n) ≡ 9
(mod 10)` for all `n > 25`, and (Chai Wah Wu, Mar 30 2023) all terms are zeroless. We state both as a
conjunction.

Conventions: `IsFirst n m` says that `m` is the least member of A106843 with digit sum `n`, i.e.
`m = a(n)` whenever such an `m` exists; the conjectures are stated for every such `m`, so they make no
existence claim. Zeroless means that `0` does not occur among the decimal digits `Nat.digits 10 m`.
-/

namespace OMA.S_oeis_a361831

/-- Membership in A106843: `m = 3^i * p` with `i ≥ 0` and `p` prime. -/
def InA106843 (m : ℕ) : Prop := ∃ i p : ℕ, p.Prime ∧ m = 3 ^ i * p

/-- `IsFirst n m`: `m` is the least member of A106843 with decimal digit sum `n`, i.e. `m = a(n)`. -/
def IsFirst (n m : ℕ) : Prop :=
  InA106843 m ∧ (Nat.digits 10 m).sum = n ∧
    ∀ k < m, InA106843 k → (Nat.digits 10 k).sum ≠ n

theorem main :
    (∀ n m : ℕ, 25 < n → IsFirst n m → m % 10 = 9) ∧
      (∀ n m : ℕ, 2 ≤ n → IsFirst n m → 0 ∉ Nat.digits 10 m) := by
  sorry

end OMA.S_oeis_a361831
