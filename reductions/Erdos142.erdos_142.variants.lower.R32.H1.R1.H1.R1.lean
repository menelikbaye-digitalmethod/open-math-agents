import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R1

/-! A dyadic density threshold implies the local interval witness. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R1

open Erdos142 Filter Real

/-- A quasipolynomial threshold for finding a progression at dyadic density. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → 5 ∣ k → ∃ C J : ℕ, ∀ j ≥ J, ∀ N : ℕ,
    2 ^ (j ^ C) ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    N < A.card * 2 ^ j → ¬ (A : Set ℕ).IsAPOfLengthFree k

/-- Exponential growth absorbs a cubic loss while leaving room for any fixed
power of the dyadic density exponent. -/
def H2 : Prop :=
  ∀ C J : ℕ, ∀ᶠ m : ℕ in atTop, ∃ j ≥ J, m ^ 3 ≤ 2 ^ j ∧ j ^ C ≤ m

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1.H1 := by
  intro hprog hgrowth k hk hd
  obtain ⟨C, J, hC⟩ := hprog k hk hd
  filter_upwards [hgrowth C J] with m hm
  obtain ⟨j, hj, hpow, hscale⟩ := hm
  let N : ℕ := 2 ^ (j ^ C)
  refine ⟨N, pow_pos (by decide) _, ?_, ?_⟩
  · simp only [N, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    calc
      _ ≤ (j : ℝ) ^ C * 1 := by
        gcongr
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      _ ≤ _ := by rw [mul_one]; exact_mod_cast hscale
  · apply (Nat.mul_le_mul_left (r k N) hpow).trans
    apply Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ j) |>.mp
    apply csSup_le
    · refine ⟨0, ∅, by simp, ?_, rfl⟩
      have hpos : 0 < k := by omega
      simp [Set.IsAPOfLengthFree, Set.not_isAPOfLength_empty (show 0 < (k : ℕ∞) by exact_mod_cast hpos)]
    · rintro n ⟨A, hA, hfree, rfl⟩
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      exact le_of_not_gt fun hdense ↦ hC j hj N le_rfl A hA hdense hfree

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R1
