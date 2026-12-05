import OMAReductions.R_OeisA234642_conjecture_R1

-- Reduction OeisA234642.conjecture.R1.H2.R1 of step OeisA234642.conjecture.R1.H2
-- Credit: @givanse
-- Draft: Credit: @givanse (Blueprinter split #3, reductions-2026-11-30)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- Half-totient version: for every odd m, an odd u > 2 with u mod (φ(u)/2) = m. Split on the shape of m:
-- * H1: m = 1 or a prime power p^k (p odd). Closed forms: u = p^(k+1) for p ≥ 5 (φ(u)/2 = p^k (p-1)/2 > p^k),
--   u = 5·3^k for p = 3 (φ(u)/2 = 4·3^(k-1)), u = 5 for m = 1.
-- * H2: odd m > 1 with at least two distinct prime factors (the open core; u = p q gives remainder p + q - 1).

namespace OMA.R_OeisA234642_conjecture_R1_H2_R1

open OeisA234642

/-- Prime-power (and `m = 1`) case: `u = p^(k+1)` for `p ≥ 5`, `u = 5·3^k` for `p = 3`, `u = 5`
for `m = 1`. -/
def H1 : Prop := ∀ m : ℕ, Odd m → (m = 1 ∨ IsPrimePow m) →
  ∃ u : ℕ, Odd u ∧ 2 < u ∧ u % (u.totient / 2) = m

/-- Odd `m > 1` with at least two distinct prime factors (the open core). -/
def H2 : Prop := ∀ m : ℕ, Odd m → 1 < m → ¬ IsPrimePow m →
  ∃ u : ℕ, Odd u ∧ 2 < u ∧ u % (u.totient / 2) = m

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R1.H2 := by
  intro h1 h2 m hm
  by_cases hp : m = 1 ∨ IsPrimePow m
  · exact h1 m hm hp
  · rw [not_or] at hp
    have h0 : 1 ≤ m := hm.pos
    exact h2 m hm (by omega) hp.2

end OMA.R_OeisA234642_conjecture_R1_H2_R1
