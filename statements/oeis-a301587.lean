import Mathlib

/-!
# OEIS A301587: multipliers preserving the set of totient values

Source: https://oeis.org/A301587
Credit: Sudharsan Rajendiran

A301587 lists the positive integers `m` such that whenever `n` is in the range of the Euler totient
function, so is `m * n`. Jianing Song conjectured (Dec 12 2021) that defining the sequence as the
positive integers `m` such that whenever `n > 1` is in the range of the Euler totient function, so
is `m * n`, would give the same terms; i.e. if `m` is a nontotient number, then there exists a
totient number `n > 1` such that `m * n` is a nontotient.

Conventions: the range of the totient function is taken over positive arguments, `IsTotient n` iff
`n = φ(x)` for some `x ≥ 1` (Mathlib has `φ 0 = 0`, which is excluded). The conjecture is stated as
the equivalence of the two defining properties for every positive `m`.
-/

namespace OMA.S_oeis_a301587

/-- `n` is a totient value: `n = φ(x)` for some positive `x`. -/
def IsTotient (n : ℕ) : Prop := ∃ x : ℕ, 0 < x ∧ Nat.totient x = n

/-- The defining property of A301587: multiplication by `m` maps totient values to totient values. -/
def InSeq (m : ℕ) : Prop := 0 < m ∧ ∀ n : ℕ, IsTotient n → IsTotient (m * n)

/-- The alternative property: multiplication by `m` maps totient values `n > 1` to totient values. -/
def InSeq' (m : ℕ) : Prop := 0 < m ∧ ∀ n : ℕ, 1 < n → IsTotient n → IsTotient (m * n)

theorem main : ∀ m : ℕ, InSeq m ↔ InSeq' m := by
  sorry

end OMA.S_oeis_a301587
