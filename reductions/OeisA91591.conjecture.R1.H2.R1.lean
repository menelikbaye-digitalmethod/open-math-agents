import OMAReductions.R_OeisA91591_conjecture_R1

-- Reduction OeisA91591.conjecture.R1.H2.R1 of step OeisA91591.conjecture.R1.H2
-- Credit: @Alewawa

/-!
# A reduction to gaps between twin prime pairs

A finite initial range supplies a pair below each later square. The next pair
lies in the required interval if consecutive starts satisfy the gap bound.
-/

namespace OMA.R_OeisA91591_conjecture_R1_H2_R1

private abbrev TwinStart (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime

/-- Twin prime pairs occur arbitrarily far out. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ p : ℕ, B < p ∧ TwinStart p

/-- A square-root bound on gaps between consecutive twin prime starts. -/
def H2 : Prop :=
  ∀ p q : ℕ, 450 ^ 2 ≤ p → p < q → TwinStart p → TwinStart q →
    (∀ r : ℕ, p < r → r < q → ¬ TwinStart r) →
    q + 2 ≤ p + 2 * p.sqrt

/-- The finite range up to the gap threshold, including a pair to start from. -/
def H3 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 450 →
    ∃ p : ℕ, n ^ 2 < p ∧ TwinStart p ∧ p + 2 < (n + 1) ^ 2

private theorem count_pos_of_pair {n p : ℕ}
    (hl : n ^ 2 < p) (hp : TwinStart p) (hu : p + 2 < (n + 1) ^ 2) :
    0 < OeisA91591.a n := by
  unfold OeisA91591.a
  exact Finset.card_pos.mpr
    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hl, by omega⟩, hp.1, hp.2, hu⟩⟩

theorem main : H1 → H2 → H3 → OMA.R_OeisA91591_conjecture_R1.H2 := by
  intro hUnbounded hGap hInitial
  change ∀ n : ℕ, 400 < n → 0 < OeisA91591.a n
  intro n hn
  by_cases hSmall : n ≤ 450
  · obtain ⟨p, hl, hp, hu⟩ := hInitial n hn hSmall
    exact count_pos_of_pair hl hp hu
  · obtain ⟨s, hsLower, hsTwin, hsUpper⟩ := hInitial 450 (by decide) (by decide)
    have hsLe : s ≤ n ^ 2 := by
      have hSq : (450 + 1 : ℕ) ^ 2 ≤ n ^ 2 :=
        Nat.pow_le_pow_left (by omega) _
      omega
    let p := Nat.findGreatest TwinStart (n ^ 2)
    have hpLe : p ≤ n ^ 2 := Nat.findGreatest_le _
    have hpTwin : TwinStart p := Nat.findGreatest_spec hsLe hsTwin
    have hsp : s ≤ p := by
      by_contra! h
      exact (Nat.findGreatest_is_greatest h hsLe) hsTwin
    let q := Nat.find (hUnbounded (n ^ 2))
    have hqSpec : n ^ 2 < q ∧ TwinStart q := Nat.find_spec (hUnbounded (n ^ 2))
    have hConsecutive (r : ℕ) (hpr : p < r) (hrq : r < q) : ¬ TwinStart r := by
      intro hrTwin
      by_cases hrLe : r ≤ n ^ 2
      · exact (Nat.findGreatest_is_greatest hpr hrLe) hrTwin
      · exact (Nat.find_min (hUnbounded (n ^ 2)) hrq) ⟨by omega, hrTwin⟩
    have hBound := hGap p q (by omega) (by omega) hpTwin hqSpec.2 hConsecutive
    have hSqrt : p.sqrt ≤ n := by
      simpa using Nat.sqrt_le_sqrt hpLe
    have hSquare : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    exact count_pos_of_pair hqSpec.1 hqSpec.2 (by omega)

end OMA.R_OeisA91591_conjecture_R1_H2_R1
