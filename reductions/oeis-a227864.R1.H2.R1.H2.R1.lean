import OMAReductions.R_oeis_a227864_R1_H2_R1
import Mathlib

/-! Reduce the surviving dyadic Pell branch to indices j ≥ 24 outside three excluded
infinite progressions, equipped with row-3 exact gcd exposure, row-4 inertness,
quartic residue 24, and third-base non-power structure. -/

namespace OMA.R_oeis_a227864_R1_H2_R1_H2_R1

open OMA.S_oeis_a227864

/-- Exclude one infinite periodic progression in each surviving class mod 20, forcing j ≥ 24. -/
def H1 : Prop :=
  ∀ j : ℕ, 4 ≤ j → (j % 20 = 0 ∨ j % 20 = 4 ∨ j % 20 = 8) →
    let u : Pell.Solution₁ 2 := .mk 3 2 (by decide)
    (u ^ (2 ^ j)).x.toNat.Prime → (2 * (u ^ (2 ^ j)).y.toNat + 1).Prime →
    24 ≤ j ∧ j % 11 ≠ 8 ∧ j % 83232 ≠ 4 ∧ j % 260 ≠ 20

/-- For every dyadic Pell index j ≥ 4 with prime real coordinate q, row 3 exposes q
with exact gcd equal to q while row 4 is universally inert. -/
def H2 : Prop :=
  ∀ j : ℕ, 4 ≤ j →
    let u : Pell.Solution₁ 2 := .mk 3 2 (by decide)
    let q := (u ^ (2 ^ j)).x.toNat
    let y := (u ^ (2 ^ j)).y.toNat
    let p := 2 * y + 1
    q.Prime →
    (∃ B : ℕ, p < B ∧ p ^ 2 < 4 * B ∧ 3 * B ≤ p ^ 2 ∧
      (2 * y ^ 2 + 1).gcd (reversal B (p ^ 2)) = q) ∧
    (∀ C : ℕ, p ^ 2 < 5 * C → 4 * C ≤ p ^ 2 → ¬ q ∣ reversal C (p ^ 2))

/-- For every surviving dyadic Pell index j ≥ 4 with q and p prime, 24 is a fourth power
modulo p, 3 divides y, and the third lower reversal is coprime to q and no e-th power for 2 ≤ e ≤ 18. -/
def H3 : Prop :=
  ∀ j : ℕ, 4 ≤ j → (j % 20 = 0 ∨ j % 20 = 4 ∨ j % 20 = 8) →
    let u : Pell.Solution₁ 2 := .mk 3 2 (by decide)
    let q := (u ^ (2 ^ j)).x.toNat
    let y := (u ^ (2 ^ j)).y.toNat
    let p := 2 * y + 1
    q.Prime → p.Prime →
    (∃ s : ZMod p, s ^ 4 = 24) ∧
    3 ∣ y ∧
    q.Coprime (reversal (2 * (y / 3) + 1) (p ^ 2)) ∧
    (∀ r e : ℕ, 2 ≤ e → e ≤ 18 → r ^ e ≠ reversal (2 * (y / 3) + 1) (p ^ 2))

/-- Find a lower prime witness on surviving dyadic Pell indices j ≥ 24 equipped with
row-3 exposure, row-4 inertness, quartic residue 24, and third-base non-power structure. -/
def H4 : Prop :=
  ∀ j B : ℕ, 24 ≤ j → (j % 20 = 0 ∨ j % 20 = 4 ∨ j % 20 = 8) →
    j % 11 ≠ 8 → j % 83232 ≠ 4 → j % 260 ≠ 20 →
    let u : Pell.Solution₁ 2 := .mk 3 2 (by decide)
    let q := (u ^ (2 ^ j)).x.toNat
    let y := (u ^ (2 ^ j)).y.toNat
    let p := 2 * y + 1
    q.Prime → 2000 < p → p.Prime →
    p < B → p ^ 2 < 4 * B → 3 * B ≤ p ^ 2 →
    (2 * y ^ 2 + 1).gcd (reversal B (p ^ 2)) = q →
    (∀ C : ℕ, p ^ 2 < 5 * C → 4 * C ≤ p ^ 2 → ¬ q ∣ reversal C (p ^ 2)) →
    (∃ s : ZMod p, s ^ 4 = 24) →
    3 ∣ y →
    q.Coprime (reversal (2 * (y / 3) + 1) (p ^ 2)) →
    (∀ r e : ℕ, 2 ≤ e → e ≤ 18 → r ^ e ≠ reversal (2 * (y / 3) + 1) (p ^ 2)) →
    (∀ C : ℕ, p < C → C ≤ p ^ 2 → ¬ ((p ^ 2 % C) * C + p ^ 2 / C).Prime) →
    ∃ b : ℕ, 2 ≤ b ∧ b ≤ p ∧ (reversal b (p ^ 2)).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a227864_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 j hj hmod
  dsimp only
  intro hqp hbig hpp hfail
  obtain ⟨hj24, h11, h83232, h260⟩ := h1 j hj hmod hqp hpp
  obtain ⟨⟨B, hBp, hB4, hB3, hBgcd⟩, hrow4⟩ := h2 j hj hqp
  obtain ⟨h24, h3y, hcop, hnp⟩ := h3 j hj hmod hqp hpp
  exact h4 j B hj24 hmod h11 h83232 h260 hqp hbig hpp hBp hB4 hB3 hBgcd hrow4 h24 h3y hcop hnp hfail

end OMA.R_oeis_a227864_R1_H2_R1_H2_R1
