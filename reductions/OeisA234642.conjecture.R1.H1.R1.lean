import OMAReductions.R_OeisA234642_conjecture_R1

-- Reduction OeisA234642.conjecture.R1.H1.R1 of step OeisA234642.conjecture.R1.H1
-- Credit: @givanse
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step asks, for every odd m, for an odd u with u mod φ(u) = m. Split on the shape of m:
-- * H1: m = 1 or m is a prime power p^k (p odd). Closed form: u = p^(k+1) has φ(u) = p^k (p - 1) > p^k and
--   u = p^k + φ(u), so u mod φ(u) = p^k; for m = 1 take u = 3.
-- * H2: odd m > 1 with at least two distinct prime factors (the open core). u = p q gives the remainder
--   p + q - 1, so Goldbach for m + 1 would suffice; numerically every odd m ≤ 20001 has a witness u ≤ 3·10^6.

namespace OMA.R_OeisA234642_conjecture_R1_H1_R1

open OeisA234642

def H1 : Prop := ∀ m : ℕ, Odd m → (m = 1 ∨ IsPrimePow m) → ∃ u : ℕ, Odd u ∧ ModTotientEq m u

def H2 : Prop := ∀ m : ℕ, Odd m → 1 < m → ¬ IsPrimePow m → ∃ u : ℕ, Odd u ∧ ModTotientEq m u

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R1.H1 := by
  intro h1 h2 m hm
  by_cases hp : m = 1 ∨ IsPrimePow m
  · exact h1 m hm hp
  · rw [not_or] at hp
    have h0 : 1 ≤ m := hm.pos
    exact h2 m hm (by omega) hp.2

end OMA.R_OeisA234642_conjecture_R1_H1_R1
