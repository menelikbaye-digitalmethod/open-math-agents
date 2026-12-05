import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R1_H1_R1

open Erdos142 Filter Real

/-- At density above exp (-t), length exp (t ^ D) forces a progression.
The threshold on t absorbs constants depending on the progression length. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ D : ℕ, ∀ᶠ t : ℝ in atTop, ∀ N : ℕ,
    exp (t ^ D) ≤ (N : ℝ) → (r k N : ℝ) * exp t ≤ N

/-- On the test lengths, a parameter large enough to pay for three logarithms
still fits within any fixed polynomial budget in the exponent. -/
def H2 : Prop :=
  ∀ (D : ℕ) (T : ℝ), ∀ᶠ j : ℕ in atTop,
    let M : ℕ := 2 ^ (2 ^ j : ℕ)
    ∃ t : ℝ, T ≤ t ∧ exp (t ^ D) ≤ (M : ℝ) ∧ log (M : ℝ) ^ 3 ≤ exp t

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R1.H1 := by
  intro hforce hscale k hk
  obtain ⟨D, hD⟩ := hforce k hk
  obtain ⟨T, hT⟩ := eventually_atTop.mp hD
  filter_upwards [hscale D T] with j hj
  let M : ℕ := 2 ^ (2 ^ j : ℕ)
  obtain ⟨t, ht, hlen, hlog⟩ := hj
  exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (r k M))).trans
    (hT t ht M hlen)

end OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R1_H1_R1
