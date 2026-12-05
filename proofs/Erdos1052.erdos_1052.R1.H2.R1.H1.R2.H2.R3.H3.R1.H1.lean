import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1

-- Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R3.H3.R1.H1
-- Credit: @tsik2011-dev

/-!
Direct proof of `H1` (small repeated odd prime witness from Kobayashi-Wall admissibility).
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1.H1 := by
  intro K
  refine ⟨528 * K * (K + 3), fun S hSne hK hnot => ?_⟩
  by_contra! hgt
  have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hbound : ∀ z ∈ S, 528 * S.card * (S.card + 3) < z := by
    intro z hz
    have hmul : 528 * S.card * (S.card + 3) ≤ 528 * K * (K + 3) := by nlinarith
    exact lt_of_le_of_lt hmul (hgt z hz)
  have hlower : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z := by
    intro z hz
    have hzgt := hbound z hz
    constructor <;> nlinarith
  apply hnot
  refine ⟨hlower, ?_⟩
  have hterm : ∀ z ∈ S, ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤
      1 + 1 / (526 * (S.card : ℚ)) := by
    intro z hz
    have hzgt : ((528 * S.card * (S.card + 3) + 1 : ℕ) : ℚ) ≤ (z : ℚ) := by
      exact_mod_cast hbound z hz
    have hk1 : (1 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard_pos
    have hden1 : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by push_cast at hzgt; nlinarith
    have hden2 : 0 < 526 * (S.card : ℚ) := by linarith
    have h1 : (z : ℚ) + 1 ≤ (1 + 1 / (526 * (S.card : ℚ))) * ((z : ℚ) - 2 - (S.card : ℚ)) := by
      rw [one_add_div hden2.ne', div_mul_eq_mul_div, le_div_iff₀ hden2]
      push_cast at hzgt
      nlinarith
    exact (div_le_iff₀ hden1).mpr h1
  have hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤
      (1 + 1 / (526 * (S.card : ℚ))) ^ S.card := by
    calc
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))
          ≤ ∏ _z ∈ S, (1 + 1 / (526 * (S.card : ℚ))) := by
            refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => hterm z hz)
            have hzgt : ((528 * S.card * (S.card + 3) + 1 : ℕ) : ℚ) ≤ (z : ℚ) := by
              exact_mod_cast hbound z hz
            have hk1 : (1 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard_pos
            have hden1 : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by push_cast at hzgt; nlinarith
            positivity
      _ = (1 + 1 / (526 * (S.card : ℚ))) ^ S.card := by
            rw [Finset.prod_const]
  refine hprod.trans ?_
  set k : ℚ := (S.card : ℚ)
  have hk1 : (1 : ℚ) ≤ k := by
    dsimp [k]
    exact_mod_cast hcard_pos
  set x : ℚ := -(1 / (526 * k + 1))
  have h1x_pos : 0 < 1 + x := by
    dsimp [x]
    rw [← sub_eq_add_neg, sub_pos, div_lt_one (by linarith)]
    linarith
  have hbern : ∀ m : ℕ, 1 + (m : ℚ) * x ≤ (1 + x) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have hmul := mul_le_mul_of_nonneg_right ih h1x_pos.le
      rw [← pow_succ] at hmul
      have hstep : 1 + ((m + 1 : ℕ) : ℚ) * x ≤ (1 + (m : ℚ) * x) * (1 + x) := by
        push_cast
        nlinarith [mul_self_nonneg x]
      exact hstep.trans hmul
  have hlow : (525 / 526 : ℚ) ≤ (1 + x) ^ S.card := by
    have hb := hbern S.card
    have hfrac : (525 / 526 : ℚ) ≤ 1 + k * x := by
      dsimp [x]
      have hpos : 0 < 526 * k + 1 := by linarith
      rw [← sub_nonneg]
      have hid : 1 + k * -(1 / (526 * k + 1)) - 525 / 526 =
          1 / (526 * (526 * k + 1)) := by
        field_simp
        ring
      rw [hid]
      positivity
    exact hfrac.trans (by simpa [k] using hb)
  have hinv : 1 + 1 / (526 * k) = 1 / (1 + x) := by
    dsimp [x]
    field_simp
    ring
  rw [hinv, one_div, inv_pow, ← one_div]
  have hrecip : 1 / (1 + x) ^ S.card ≤ 526 / 525 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 525 / 526) hlow
    simpa using this
  exact hrecip.trans (by norm_num)
