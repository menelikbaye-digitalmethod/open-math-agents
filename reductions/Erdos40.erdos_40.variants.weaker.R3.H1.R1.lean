import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R3
import Mathlib

/-! Extract large annular increments rather than assuming a pointwise real density estimate. -/

open Set AdditiveCombinatorics Filter Asymptotics

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R3_H1_R1

/-- A sequence with an exponential lower bound has exponentially large increments arbitrarily late. -/
def H1 : Prop := ∀ (F : ℕ → ℕ) (C J : ℕ), (∀ j ≥ J, 2 ^ j ≤ C * F j) →
  ∃ D : ℕ, 0 < D ∧ ∀ t : ℕ, ∃ j ≥ t, 2 ^ j ≤ D * (F (j+1) - F j)

/-- The representation conclusion follows from a cofinal supply of large annuli. -/
def H2 : Prop := ∀ A : Set ℕ, 0 ∈ A → 1 ∈ A → A.IsAddBasisOfOrder 3 →
  (∃ D : ℕ, 0 < D ∧ ∀ t : ℕ, ∃ j ≥ t,
    2 ^ j ≤ D * ((A ∩ Icc 1 (2 ^ (2*(j+1)))).ncard - (A ∩ Icc 1 (2 ^ (2*j))).ncard)) →
  ∀ K : ℕ, ∃ n : ℕ, K < sumRep A n

theorem main : H1 → H2 → OMA.R_Erdos40_erdos_40_variants_weaker_R3.H1 := by
  intro hann h A h0 h1 hb hd
  apply h A h0 h1 hb
  obtain ⟨c,hc⟩ := isBigO_iff.mp hd
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hc
  obtain ⟨C,hC⟩ := exists_nat_gt (max 0 c)
  apply hann (fun j => (A ∩ Icc 1 (2 ^ (2*j))).ncard) C J
  intro j hj
  have hJ' : J ≤ (2 : ℕ) ^ (2*j) := (hj.trans (by omega : j ≤ 2*j)).trans Nat.lt_two_pow_self.le
  have hx := hJ _ hJ'
  have heq : ((2 ^ (2 * j) : ℕ) : ℝ) = ((2 : ℝ)^j)^2 := by
    push_cast
    rw [mul_comm 2 j, pow_mul]
  have hn : (0 : ℝ) ≤ (A ∩ Icc 1 ((2 : ℕ) ^ (2*j))).ncard := Nat.cast_nonneg _
  rw [heq, Real.sqrt_sq (by positivity), Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ (2 : ℝ)^j by positivity), abs_of_nonneg hn] at hx
  have hcr : c ≤ (C : ℝ) := (le_max_right _ _).trans hC.le
  exact_mod_cast hx.trans (mul_le_mul_of_nonneg_right hcr hn)

end OMA.R_Erdos40_erdos_40_variants_weaker_R3_H1_R1
