import Mathlib

/-!
# OEIS A330532: triangular multiply-perfect numbers

Source: https://oeis.org/A330532
Credit: Sudharsan Rajendiran

A330532 lists the triangular multiply-perfect numbers (the intersection of A000217 and A007691):
1, 6, 28, 120, 496, 8128, 523776, ... Writing a term as `h(h+1)/2`, the entry (Jaroslav Krizek)
states two conjectures:
1. the numbers `h` are numbers from A066175, i.e. `sigma(phi(sigma(h))) = h`;
2. the sequence is the union of the even perfect numbers (A000396) and the 3-perfect numbers
   120 and 523776.
We state both, as a conjunction. In 2 the initial term 1 (which is triangular and multiply-perfect
but not an even perfect number) is set aside: we state the characterization for terms `n ≥ 2`.

Conventions: `n` is multiply-perfect if `n > 0` and `n ∣ sigma n`; `n` is triangular if
`n = h(h+1)/2` for some `h`; an even perfect number is an even `n > 0` with `sigma n = 2n`.
`sigma n = ∑ d ∈ Nat.divisors n, d` and `phi = Nat.totient`.
-/

namespace OMA.S_oeis_a330532

/-- The sum of divisors. -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ Nat.divisors n, d

/-- `n` is multiply-perfect. -/
def Multiperfect (n : ℕ) : Prop := 0 < n ∧ n ∣ sigma n

theorem main :
    (∀ h : ℕ, 1 ≤ h → Multiperfect (h * (h + 1) / 2) → sigma (Nat.totient (sigma h)) = h) ∧
    (∀ n : ℕ, 2 ≤ n →
      ((∃ h : ℕ, n = h * (h + 1) / 2) ∧ Multiperfect n ↔
        (Even n ∧ sigma n = 2 * n) ∨ n = 120 ∨ n = 523776)) := by
  sorry

end OMA.S_oeis_a330532
