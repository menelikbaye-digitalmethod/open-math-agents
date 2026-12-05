import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2

-- Reduction BealConjecture.beal_conjecture.R1.H2.R2.H3.R1 of step BealConjecture.beal_conjecture.R1.H2.R2.H3
-- Credit: @Oceanswave

/-!
# Parity, Mod-4, Coprimality, and Cyclotomic Sum-of-Two-Squares Descent for `u^(2p) + v^(2p) = 2w^p`

Reduces `OMA.R_BealConjecture_beal_conjecture_R1_H2_R2.H3` (impossibility of
`(u ^ 2) ^ p + (v ^ 2) ^ p = 2 * w ^ p` for prime `p ≥ 5`, `0 < v < u`, `0 < w`, `u.Coprime v`)
by isolating the unconditional local-congruence and cyclotomic-factorization descent invariants:

* `H1`: **Local Congruence & Sum-of-Two-Squares Descent Invariants** — any solution to
  `(u ^ 2) ^ p + (v ^ 2) ^ p = 2 * w ^ p` with prime `p ≥ 5`, `0 < v < u`, `0 < w`, and
  `u.Coprime v` satisfies:
  1. `u % 2 = 1`, `v % 2 = 1`, `w % 4 = 1`, `u.Coprime w`, and `v.Coprime w`;
  2. Writing `M = (u ^ 2 + v ^ 2) / 2` and `(u ^ 2) ^ p + (v ^ 2) ^ p = (u ^ 2 + v ^ 2) * Q`, we
     have `M * Q = w ^ p`, `Nat.gcd M Q ∣ p`, and if `p ∣ M` then `p % 4 = 1`, `p ∣ w`, and
     `p ∥ Q` (exact `p`-adic valuation `1`). Consequently, there exists `a ∣ w` (`0 < a`) with
     either `u ^ 2 + v ^ 2 = 2 * a ^ p` (first case, `¬ p ∣ u ^ 2 + v ^ 2`) or
     `p % 4 = 1 ∧ p ∣ w ∧ u ^ 2 + v ^ 2 = 2 * p ^ (p - 1) * a ^ p` (second case, `p ∣ u ^ 2 + v ^ 2`).
* `H2`: **Equipped Darmon–Merel Square-Endpoint Core** — impossibility of
  `(u ^ 2) ^ p + (v ^ 2) ^ p = 2 * w ^ p` equipped with all local congruence, pairwise coprimality,
  and sum-of-two-squares descent invariants from `H1`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H3_R1

/-- Local parity/mod-4 congruences, pairwise coprimality, and exact cyclotomic sum-of-two-squares
descent (`u ^ 2 + v ^ 2 = 2 * a ^ p` or `2 * p ^ (p - 1) * a ^ p` with `p % 4 = 1`) for any
solution to `(u ^ 2) ^ p + (v ^ 2) ^ p = 2 * w ^ p`. -/
def H1 : Prop :=
  ∀ {p u v w : ℕ}, p.Prime → 5 ≤ p → 0 < v → v < u → 0 < w → u.Coprime v →
    (u ^ 2) ^ p + (v ^ 2) ^ p = 2 * w ^ p →
    u % 2 = 1 ∧ v % 2 = 1 ∧ w % 4 = 1 ∧ u.Coprime w ∧ v.Coprime w ∧
    ∃ a : ℕ, 0 < a ∧ a ∣ w ∧
      (u ^ 2 + v ^ 2 = 2 * a ^ p ∨
       (p % 4 = 1 ∧ p ∣ w ∧ u ^ 2 + v ^ 2 = 2 * p ^ (p - 1) * a ^ p))

/-- Impossibility of `(u ^ 2) ^ p + (v ^ 2) ^ p = 2 * w ^ p` equipped with oddness, `w % 4 = 1`,
pairwise coprimality, and exact sum-of-two-squares descent. -/
def H2 : Prop :=
  ∀ {p u v w : ℕ}, p.Prime → 5 ≤ p → 0 < v → v < u → 0 < w → u.Coprime v →
    u % 2 = 1 → v % 2 = 1 → w % 4 = 1 → u.Coprime w → v.Coprime w →
    (∃ a : ℕ, 0 < a ∧ a ∣ w ∧
      (u ^ 2 + v ^ 2 = 2 * a ^ p ∨
       (p % 4 = 1 ∧ p ∣ w ∧ u ^ 2 + v ^ 2 = 2 * p ^ (p - 1) * a ^ p))) →
    (u ^ 2) ^ p + (v ^ 2) ^ p ≠ 2 * w ^ p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R2.H3 := by
  intro h1 h2 p u v w hp hp5 hv hvu hw huv heq
  obtain ⟨hu, hv', hw4, huw, hvw, ha⟩ := h1 hp hp5 hv hvu hw huv heq
  exact h2 hp hp5 hv hvu hw huv hu hv' hw4 huw hvw ha heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H3_R1
