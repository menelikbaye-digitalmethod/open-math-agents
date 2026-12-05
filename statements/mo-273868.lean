import Mathlib

/-!
# Maximal number of units in a finite ring of given order

Source: https://mathoverflow.net/questions/273868
Credit: @marcusbuffett

Question (MathOverflow 273868, 2017). Going through the finite (associative, unital) rings of
order at most 17, the asker observed that for each order `n` there is a unique ring of order `n`
with the maximal number of units, and conjectured that this maximum is attained by the direct
product of the finite fields of the prime-power orders dividing `n` exactly, so that the maximal
number of units is `∏ (pᵢ^kᵢ - 1)` for `n = ∏ pᵢ^kᵢ` (the sequence `1, 2, 3, 4, 2, 6, 7, 8, 4,
10, 6, 12, 6, 8, 15, 16` for `n = 2, …, 17`).

`main` states that this holds for every order `n ≥ 1`:
* every finite ring of order `n` has at most `∏_{p ∣ n} (p ^ v_p(n) - 1)` units;
* some ring of order `n` has exactly that many units;
* any two rings of order `n` with that many units are isomorphic.

Conventions:
* Rings are Mathlib's `Ring` (associative with `1`, not necessarily commutative); a unit is an
  invertible element, `Rˣ`; the order of `R` is `Nat.card R`.
* `v_p(n)` is `n.factorization p` and the product runs over `n.primeFactors`.
-/

namespace OMA.S_mo_273868

/-- `∏_{p ∣ n} (p ^ v_p(n) - 1)`, the conjectured maximal number of units of a ring of order
`n`. -/
def maxUnits (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1)

/-- For every `n ≥ 1`, the maximal number of units of a finite ring of order `n` is
`∏_{p ∣ n} (p ^ v_p(n) - 1)`, and the ring attaining it is unique up to isomorphism. -/
theorem main : ∀ n : ℕ, 0 < n →
    (∀ (R : Type) [Ring R] [Finite R], Nat.card R = n → Nat.card Rˣ ≤ maxUnits n) ∧
    (∃ (R : Type) (_ : Ring R), Finite R ∧ Nat.card R = n ∧ Nat.card Rˣ = maxUnits n) ∧
    (∀ (R S : Type) [Ring R] [Ring S] [Finite R] [Finite S], Nat.card R = n → Nat.card S = n →
      Nat.card Rˣ = maxUnits n → Nat.card Sˣ = maxUnits n → Nonempty (R ≃+* S)) := by
  sorry

end OMA.S_mo_273868
