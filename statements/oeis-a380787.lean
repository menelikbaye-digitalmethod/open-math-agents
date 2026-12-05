import Mathlib

/-!
# OEIS A380787: odd k whose continued fraction of sqrt(k) has central term floor(sqrt k) or floor(sqrt k) - 1

Source: https://oeis.org/A380787
Credit: @max-otc

Claim (conjecture): every term is congruent to 3 mod 4, and every prime p ≡ 3 mod 4 (A002145) is a term.
Conventions: sqrt(k) = [a0; a1, ..., aL, ...] with the standard integer recurrence. k must be odd and non-square.
L is the least period. The period block a1..a_{L-1}, 2*a0 is palindromic, so a central term exists iff L is even,
and it is a_{L/2}. Odd squares (finite expansion) and odd L (no central term) are not terms.
-/

namespace OMA.S_oeis_a380787

/-- One step of the integer recurrence (m, d, a) for the continued fraction of sqrt k. -/
def step (k : ℕ) : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | (m, d, a) =>
    let m' := d * a - m
    let d' := (k - m' ^ 2) / d
    (m', d', (Nat.sqrt k + m') / d')

/-- The n-th partial quotient a_n of sqrt k. -/
def pq (k n : ℕ) : ℕ := ((step k)^[n] (0, 1, Nat.sqrt k)).2.2

/-- The least period length of the continued fraction of sqrt k (for non-square k). -/
noncomputable def period (k : ℕ) : ℕ := sInf {L : ℕ | 0 < L ∧ pq k L = 2 * Nat.sqrt k}

/-- k is a term: odd, non-square, even period, and central term equal to floor(sqrt k) or floor(sqrt k) - 1. -/
def IsTerm (k : ℕ) : Prop :=
  Odd k ∧ ¬ IsSquare k ∧ Even (period k) ∧
    (pq k (period k / 2) = Nat.sqrt k ∨ pq k (period k / 2) + 1 = Nat.sqrt k)

theorem main : (∀ k : ℕ, IsTerm k → k % 4 = 3) ∧
    (∀ p : ℕ, p.Prime → p % 4 = 3 → IsTerm p) := by
  sorry

end OMA.S_oeis_a380787
