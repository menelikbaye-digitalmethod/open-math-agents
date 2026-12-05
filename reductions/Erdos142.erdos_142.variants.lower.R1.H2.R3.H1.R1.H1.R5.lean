import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R5 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1
-- Credit: @drdedge

/-! Cyclic progression-free extraction and cyclic window-sampling to ternary `r k (3 ^ m)` bridge. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R5

open Erdos142 Finset Real

def H1 : Prop :=
  (∀ (p : ℕ) (hp : p.Prime), let _ : NeZero p := ⟨hp.ne_zero⟩
    ∀ k : ℕ, 2 ≤ k → ∀ A : Finset (ZMod p), ∃ B ⊆ A,
      (∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ B) → d = 0) ∧
      A.card ^ 2 ≤ B.card * (Finset.univ.filter fun u : ZMod p × ZMod p =>
        ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A).card) ∧
  (∀ (k p M : ℕ) (hp : p.Prime), let _ : NeZero p := ⟨hp.ne_zero⟩
    4 ≤ k → 1 ≤ M → M ≤ p → ∀ B : Finset (ZMod p),
      (∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ B) → d = 0) →
      M * B.card ≤ p * Erdos142.r k M)

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ m : ℕ, 2 ≤ m → (Erdos142.r k (3 ^ m) : ℝ) ≤ C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1.H1 := by
  classical
  intro h1 h2 k hk
  obtain ⟨C, c, ε, hC, hc, hε, htern⟩ := h2 k hk
  let c₁ : ℝ := c / (6 : ℝ) ^ ε
  have h6ε_pos : (0 : ℝ) < (6 : ℝ) ^ ε := Real.rpow_pos_of_pos (by norm_num) ε
  have hc₁ : 0 < c₁ := div_pos hc h6ε_pos
  let C₁ : ℝ := max C (Real.exp (c₁ * Real.log 81 ^ ε))
  have hC₁ : 0 < C₁ := lt_of_lt_of_le hC (le_max_left _ _)
  have hB_bound :
      ∀ (p : ℕ) (hp : p.Prime), let _ : NeZero p := ⟨hp.ne_zero⟩
        ∀ B : Finset (ZMod p),
          (∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ B) → d = 0) →
          (B.card : ℝ) ≤ C₁ * (p : ℝ) * Real.exp (-c₁ * Real.log (p : ℝ) ^ ε) := by
    intro p hp _ B hfree
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have h1_le_pR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg h1_le_pR
    by_cases hp81 : 81 ≤ p
    · let s : ℕ := Nat.sqrt p
      let m : ℕ := Nat.log 3 s
      let M : ℕ := 3 ^ m
      have hs_ge : 9 ≤ s := Nat.le_sqrt.mpr (by omega)
      have hs_pos : 0 < s := by omega
      have hm_ge_2 : 2 ≤ m :=
        Nat.le_log_of_pow_le (by norm_num : 1 < 3) (by omega : 3 ^ 2 ≤ s)
      have hM1 : 1 ≤ M := Nat.one_le_pow m 3 (by norm_num)
      have hMs : M ≤ s := Nat.pow_log_le_self 3 hs_pos.ne'
      have hMp : M ≤ p := hMs.trans (Nat.sqrt_le_self p)
      have hwin : (M : ℝ) * (B.card : ℝ) ≤ (p : ℝ) * (Erdos142.r k M : ℝ) := by
        exact_mod_cast h1.2 k p M hp hk hM1 hMp B hfree
      have hrM : (Erdos142.r k M : ℝ) ≤ C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) :=
        htern m hm_ge_2
      have hM_cast : (M : ℝ) = (3 : ℝ) ^ m := by dsimp [M]; push_cast; rfl
      have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := pow_pos (by norm_num) m
      have hB_m : (B.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * (m : ℝ) ^ ε) := by
        rw [hM_cast] at hwin
        have hmul : (3 : ℝ) ^ m * (B.card : ℝ) ≤
            (3 : ℝ) ^ m * (C * (p : ℝ) * Real.exp (-c * (m : ℝ) ^ ε)) := by
          calc (3 : ℝ) ^ m * (B.card : ℝ) ≤ (p : ℝ) * (Erdos142.r k M : ℝ) := hwin
            _ ≤ (p : ℝ) * (C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)) :=
                mul_le_mul_of_nonneg_left hrM hp_pos.le
            _ = (3 : ℝ) ^ m * (C * (p : ℝ) * Real.exp (-c * (m : ℝ) ^ ε)) := by ring
        exact le_of_mul_le_mul_left hmul h3m_pos
      have hs_lt : s < 3 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) s
      have hp_lt : p < (s + 1) * (s + 1) := Nat.lt_succ_sqrt p
      have hp_le1 : p ≤ 3 ^ (m + 1) * 3 ^ (m + 1) :=
        (Nat.le_of_lt hp_lt).trans (Nat.mul_le_mul hs_lt hs_lt)
      have hpow_eq : 3 ^ (m + 1) * 3 ^ (m + 1) = 3 ^ (2 * m + 2) := by
        rw [← pow_add]; congr 1; omega
      have hp_le_3m : p ≤ 3 ^ (3 * m) :=
        hp_le1.trans (hpow_eq.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hlog3_le : Real.log 3 ≤ 2 := by
        have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by
          have h1 := Real.exp_one_gt_d9
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) hexp2
      have hlogp_le : Real.log (p : ℝ) ≤ 6 * (m : ℝ) := by
        have hp_le_r : (p : ℝ) ≤ (3 : ℝ) ^ (3 * m) := by exact_mod_cast hp_le_3m
        have hl := Real.log_le_log hp_pos hp_le_r
        rw [Real.log_pow] at hl
        push_cast at hl
        nlinarith
      have hdiv_le : Real.log (p : ℝ) / 6 ≤ (m : ℝ) := by linarith
      have hrpow : (Real.log (p : ℝ) / 6) ^ ε ≤ (m : ℝ) ^ ε :=
        Real.rpow_le_rpow (div_nonneg hlogp_nonneg (by norm_num)) hdiv_le hε.le
      rw [Real.div_rpow hlogp_nonneg (by norm_num) ε] at hrpow
      have hexp_le : Real.exp (-c * (m : ℝ) ^ ε) ≤ Real.exp (-c₁ * Real.log (p : ℝ) ^ ε) := by
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_left hrpow hc.le
        have heq : c * (Real.log (p : ℝ) ^ ε / (6 : ℝ) ^ ε) = c₁ * Real.log (p : ℝ) ^ ε := by
          dsimp [c₁]; ring
        linarith
      calc (B.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * (m : ℝ) ^ ε) := hB_m
        _ ≤ C₁ * (p : ℝ) * Real.exp (-c₁ * Real.log (p : ℝ) ^ ε) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hp_pos.le) hexp_le
            · exact (Real.exp_pos _).le
            · exact mul_nonneg hC₁.le hp_pos.le
    · have : Fact p.Prime := ⟨hp⟩
      have hB_le_p : (B.card : ℝ) ≤ (p : ℝ) := by
        have hc1 : B.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ B
        rw [ZMod.card] at hc1
        exact_mod_cast hc1
      have hlogp_le_81 : Real.log (p : ℝ) ≤ Real.log 81 :=
        Real.log_le_log hp_pos (by exact_mod_cast (show p ≤ 81 by omega))
      have hrpow81 : Real.log (p : ℝ) ^ ε ≤ Real.log 81 ^ ε :=
        Real.rpow_le_rpow hlogp_nonneg hlogp_le_81 hε.le
      have hexp_C₁ : Real.exp (c₁ * Real.log (p : ℝ) ^ ε) ≤ C₁ :=
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrpow81 hc₁.le)).trans (le_max_right _ _)
      calc (B.card : ℝ) ≤ (p : ℝ) := hB_le_p
        _ = (Real.exp (c₁ * Real.log (p : ℝ) ^ ε) * Real.exp (-c₁ * Real.log (p : ℝ) ^ ε)) * (p : ℝ) := by
            rw [← Real.exp_add, show c₁ * Real.log (p : ℝ) ^ ε + -c₁ * Real.log (p : ℝ) ^ ε = 0 by ring,
              Real.exp_zero, one_mul]
        _ ≤ (C₁ * Real.exp (-c₁ * Real.log (p : ℝ) ^ ε)) * (p : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hp_pos.le
            exact mul_le_mul_of_nonneg_right hexp_C₁ (Real.exp_pos _).le
        _ = C₁ * (p : ℝ) * Real.exp (-c₁ * Real.log (p : ℝ) ^ ε) := by ring
  refine ⟨Real.sqrt C₁, c₁ / 2, ε, Real.sqrt_pos.mpr hC₁, by linarith, hε, ?_⟩
  intro p hp
  let _ : NeZero p := ⟨hp.ne_zero⟩
  intro A hdense
  by_contra! hfew
  obtain ⟨B, _, hfree, hcount⟩ := h1.1 p hp k (by omega) A
  have hnat : A.card ^ 2 ≤ B.card * p := hcount.trans (Nat.mul_le_mul_left _ hfew)
  have hreal : (A.card : ℝ) ^ 2 ≤ (B.card : ℝ) * (p : ℝ) := by exact_mod_cast hnat
  let t : ℝ := Real.exp (-(c₁ / 2) * Real.log (p : ℝ) ^ ε)
  have hsq : Real.exp (-c₁ * Real.log (p : ℝ) ^ ε) = t ^ 2 := by
    dsimp [t]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hB := hB_bound p hp B hfree
  rw [hsq] at hB
  have hupper : (A.card : ℝ) ^ 2 ≤ (Real.sqrt C₁ * (p : ℝ) * t) ^ 2 := by
    calc (A.card : ℝ) ^ 2 ≤ (B.card : ℝ) * (p : ℝ) := hreal
      _ ≤ (C₁ * (p : ℝ) * t ^ 2) * (p : ℝ) := mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg p)
      _ = (Real.sqrt C₁ * (p : ℝ) * t) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hC₁.le]
          ring
  change Real.sqrt C₁ * (p : ℝ) * t < (A.card : ℝ) at hdense
  have ht_nonneg : 0 ≤ t := (Real.exp_pos _).le
  have hpos : 0 ≤ Real.sqrt C₁ * (p : ℝ) * t :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg C₁) (Nat.cast_nonneg p)) ht_nonneg
  nlinarith only [hupper, mul_self_lt_mul_self hpos hdense]

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R5
