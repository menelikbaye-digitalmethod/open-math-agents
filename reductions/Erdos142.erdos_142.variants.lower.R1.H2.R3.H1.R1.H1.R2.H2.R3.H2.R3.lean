import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3

/-!
# Unconditional `r = 2` Full-Interval Discharge and Geometric `(3r + 2)/4` Color-Contraction Induction

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3.H2` (the concentrated
subinterval branch of quasipolynomial multicolor van der Waerden) completely to locally
interval-uniform progression forcing split into `k = 4` (`H1`) and `5 ≤ k` (`H2`):

1. **Unconditional `r = 2` full-interval discharge (`ap_of_two_concentrated`)**:
   When `r = 2`, the concentration inequality `2 * M < 2 * (A ∩ Icc t (t + M)).card` implies
   `M + 1 ≤ (A ∩ Icc t (t + M)).card`, forcing `Icc t (t + M) ⊆ A` identically; since `4 * k < N ≤ 4 * M`
   gives `k ≤ M`, `(a, d) = (t, 1)` is a `k`-AP in `A` unconditionally.
2. **Exact geometric color-count contraction (`r' = (3 * r + 2) / 4`) for `r ≥ 3`**:
   Proves `2 ≤ r' < r`, `6 * r' ≤ 5 * r`, `r ≤ 2 * r'`, and `M + 1 ≤ r' * B.card` on the translated
   interval `B = (A ∩ Icc t (t + M)).image (· - t) ⊆ range (M + 1)`.
3. **Telescoping quasipolynomial budget & strong induction on `r` (`telescoping_pow_step`, `induct_r`)**:
   Uses `log (6 / 5) ≥ 1 / 6` and `(b + δ) ^ (D + 2) ≥ b ^ (D + 2) + δ * b` to absorb `log (2 * r)`
   at every contraction step without increasing the exponent `D + 2`, terminating in a locally
   interval-uniform witness handled by `H1` (`k = 4`) or `H2` (`5 ≤ k`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R3

open Finset Real

private lemma four_k_lt_of_log {k N r D : ℕ} {C : ℝ}
    (hk : 4 ≤ k) (hr : 2 ≤ r) (hC : Real.log (4 * (k : ℝ)) + 1 ≤ C)
    (hNlog : C * (2 + Real.log (r : ℝ)) ^ (D + 2) ≤ Real.log (N : ℝ)) :
    4 * k < N := by
  have h4k_pos : (0 : ℝ) < 4 * (k : ℝ) := by positivity
  have h4k_ge1 : (1 : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (show 1 ≤ 4 * k by omega)
  have hlog4k_nn : 0 ≤ Real.log (4 * (k : ℝ)) := Real.log_nonneg h4k_ge1
  have hlogr_nn : 0 ≤ Real.log (r : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
  have hpow_ge1 : (1 : ℝ) ≤ (2 + Real.log (r : ℝ)) ^ (D + 2) := one_le_pow₀ (by linarith)
  have hC_nn : 0 ≤ C := by linarith
  have hmul : C * 1 ≤ C * (2 + Real.log (r : ℝ)) ^ (D + 2) :=
    mul_le_mul_of_nonneg_left hpow_ge1 hC_nn
  have hlog_lt : Real.log (4 * (k : ℝ)) < Real.log (N : ℝ) := by linarith
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, Real.log_zero] at hlog_lt
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hreal_lt : 4 * (k : ℝ) < (N : ℝ) := by
    rw [← Real.exp_log h4k_pos, ← Real.exp_log hN_pos]
    exact Real.exp_lt_exp.mpr hlog_lt
  exact_mod_cast hreal_lt

private lemma ap_of_two_concentrated {k N t M : ℕ} {A : Finset ℕ}
    (hk : 4 ≤ k) (h4k : 4 * k < N) (hAsub : A ⊆ Finset.range N)
    (hM_lo : N ≤ 2 * 2 * M) (hM_hi : 2 * M < 2 * (A ∩ Finset.Icc t (t + M)).card) :
    ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ i : Fin k, a + i.val * d ∈ A := by
  have hcard_ge : M + 1 ≤ (A ∩ Finset.Icc t (t + M)).card := by omega
  have hIcc_card : (Finset.Icc t (t + M)).card = M + 1 := by
    rw [Nat.card_Icc]; omega
  have hEq : A ∩ Finset.Icc t (t + M) = Finset.Icc t (t + M) :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  have hk_le_M : k ≤ M := by omega
  have hmemA : ∀ i : Fin k, t + i.val * 1 ∈ A := by
    intro i
    have hi : i.val < k := i.isLt
    have hI : t + i.val * 1 ∈ Finset.Icc t (t + M) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← hEq] at hI
    exact (Finset.mem_inter.mp hI).1
  have hend : t + (k - 1) * 1 < N :=
    Finset.mem_range.mp (hAsub (hmemA ⟨k - 1, by omega⟩))
  exact ⟨t, 1, zero_lt_one, hend, hmemA⟩

private lemma one_sixth_le_log_six_fifths : (1 / 6 : ℝ) ≤ Real.log (6 / 5 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 6)
  have hinv : Real.log (5 / 6 : ℝ) = -Real.log (6 / 5 : ℝ) := by
    rw [show (5 / 6 : ℝ) = (6 / 5 : ℝ)⁻¹ by norm_num, Real.log_inv]
  linarith

private lemma telescoping_pow_step {r D : ℕ} {C : ℝ}
    (hr3 : 3 ≤ r) (hC12 : 12 ≤ C) :
    let r' := (3 * r + 2) / 4
    C * (2 + Real.log (r' : ℝ)) ^ (D + 2) + Real.log (2 * (r : ℝ)) ≤
      C * (2 + Real.log (r : ℝ)) ^ (D + 2) := by
  dsimp only
  set r' := (3 * r + 2) / 4
  have hr'_ge2 : 2 ≤ r' := by dsimp [r']; omega
  have h65_nat : 6 * r' ≤ 5 * r := by
    dsimp [r']
    rcases (show r = 3 ∨ r = 4 ∨ 5 ≤ r by omega) with rfl | rfl | hr5 <;> omega
  have h2_nat : r ≤ 2 * r' := by dsimp [r']; omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast (show 0 < r' by omega)
  have hlogr'_nn : 0 ≤ Real.log (r' : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ r' by omega))
  set a : ℝ := 2 + Real.log (r : ℝ)
  set b : ℝ := 2 + Real.log (r' : ℝ)
  have hb_ge2 : (2 : ℝ) ≤ b := by dsimp [b]; linarith
  have hb_ge1 : (1 : ℝ) ≤ b := by linarith
  have hlog_diff : (1 / 6 : ℝ) ≤ a - b := by
    have h65_r : (6 / 5 : ℝ) * (r' : ℝ) ≤ (r : ℝ) := by
      have : 6 * (r' : ℝ) ≤ 5 * (r : ℝ) := by exact_mod_cast h65_nat
      linarith
    have hlog_le := Real.log_le_log (by positivity) h65_r
    rw [Real.log_mul (by norm_num) hr'_pos.ne'] at hlog_le
    have h16 := one_sixth_le_log_six_fifths
    dsimp [a, b]
    linarith
  have ha_le_2b : a ≤ 2 * b := by
    have h2_r : (r : ℝ) ≤ 2 * (r' : ℝ) := by exact_mod_cast h2_nat
    have hlog_le := Real.log_le_log hr_pos h2_r
    rw [Real.log_mul (by norm_num) hr'_pos.ne'] at hlog_le
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    dsimp [a, b]
    linarith
  have hpow_step : b ^ (D + 2) + (1 / 6 : ℝ) * b ≤ a ^ (D + 2) := by
    have hb1_le : b ≤ b ^ (D + 1) := by
      simpa only [pow_one] using pow_le_pow_right₀ hb_ge1 (by omega : 1 ≤ D + 1)
    have hbp_le : b ^ (D + 1) ≤ (b + 1 / 6) ^ (D + 1) :=
      pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ b) (by linarith : b ≤ b + 1 / 6) (D + 1)
    have hmul_b : (b + 1 / 6) * b ^ (D + 1) ≤ (b + 1 / 6) ^ (D + 2) := by
      rw [pow_succ' (b + 1 / 6) (D + 1)]
      exact mul_le_mul_of_nonneg_left hbp_le (by linarith : (0 : ℝ) ≤ b + 1 / 6)
    have hba : (b + 1 / 6) ^ (D + 2) ≤ a ^ (D + 2) :=
      pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ b + 1 / 6) (by linarith) (D + 2)
    calc b ^ (D + 2) + (1 / 6 : ℝ) * b
        ≤ b ^ (D + 2) + (1 / 6 : ℝ) * b ^ (D + 1) := by linarith
      _ = (b + 1 / 6) * b ^ (D + 1) := by rw [pow_succ' b (D + 1)]; ring
      _ ≤ (b + 1 / 6) ^ (D + 2) := hmul_b
      _ ≤ a ^ (D + 2) := hba
  have hlog2r_le_a : Real.log (2 * (r : ℝ)) ≤ a := by
    rw [Real.log_mul (by norm_num) hr_pos.ne']
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    dsimp [a]
    linarith
  have hC_gap : a ≤ C * a ^ (D + 2) - C * b ^ (D + 2) := by
    have hdiff : (1 / 12 : ℝ) * a ≤ a ^ (D + 2) - b ^ (D + 2) := by linarith
    have ha_nn : 0 ≤ a := by linarith
    have hgap_nn : 0 ≤ a ^ (D + 2) - b ^ (D + 2) := by linarith
    have hmulC : 12 * (a ^ (D + 2) - b ^ (D + 2)) ≤ C * (a ^ (D + 2) - b ^ (D + 2)) :=
      mul_le_mul_of_nonneg_right hC12 hgap_nn
    linarith
  linarith

private lemma density_contract_card {r M Bcard : ℕ} (hr3 : 3 ≤ r) (hM1 : 1 ≤ M)
    (hconc : 2 * M < r * Bcard) :
    M + 1 ≤ ((3 * r + 2) / 4) * Bcard := by
  set r' := (3 * r + 2) / 4
  have h4r' : 3 * r - 1 ≤ 4 * r' := by dsimp [r']; omega
  have hmul1 : (3 * r - 1) * (2 * M + 1) ≤ (4 * r') * (r * Bcard) :=
    Nat.mul_le_mul h4r' (by omega)
  have hmul2 : 4 * r * (M + 1) ≤ (3 * r - 1) * (2 * M + 1) := by
    have hr_sub : (3 * r - 1) + 1 = 3 * r := by omega
    nlinarith
  have hcomb : 4 * r * (M + 1) ≤ 4 * r * (r' * Bcard) := by
    calc 4 * r * (M + 1) ≤ (3 * r - 1) * (2 * M + 1) := hmul2
      _ ≤ (4 * r') * (r * Bcard) := hmul1
      _ = 4 * r * (r' * Bcard) := by ring
  exact Nat.le_of_mul_le_mul_left hcomb (by omega)

/-- Locally interval-uniform progression existence for `k = 4`. -/
def H1 : Prop :=
  ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N r : ℕ, 2 ≤ r → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N : ℝ) →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → N ≤ r * A.card →
        (∀ t M : ℕ, N ≤ 2 * r * M → r * (A ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        ∃ a d : ℕ, 0 < d ∧ a + 3 * d < N ∧ ∀ i : Fin 4, a + i.val * d ∈ A

/-- Locally interval-uniform progression existence for `5 ≤ k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N r : ℕ, 2 ≤ r → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N : ℝ) →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → N ≤ r * A.card →
        (∀ t M : ℕ, N ≤ 2 * r * M → r * (A ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ i : Fin k, a + i.val * d ∈ A

/-- Strong induction on `r` reducing arbitrary dense subsets `A ⊆ range N` to locally uniform ones. -/
lemma solve_by_color_contraction {k D₀ : ℕ} {K₀ C : ℝ}
    (hk : 4 ≤ k) (hK₀_le : K₀ ≤ C) (hC12 : 12 ≤ C) (hC4k : Real.log (4 * (k : ℝ)) + 1 ≤ C)
    (hunif_solve : ∀ N r : ℕ, 2 ≤ r → K₀ * (2 + Real.log (r : ℝ)) ^ D₀ ≤ Real.log (N : ℝ) →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → N ≤ r * A.card →
        (∀ t M : ℕ, N ≤ 2 * r * M → r * (A ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ i : Fin k, a + i.val * d ∈ A) :
    ∀ r : ℕ, 2 ≤ r → ∀ N : ℕ, C * (2 + Real.log (r : ℝ)) ^ (D₀ + 2) ≤ Real.log (N : ℝ) →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → N ≤ r * A.card →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ i : Fin k, a + i.val * d ∈ A := by
  classical
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr2 N hNlog A hAsub hdens
    by_cases hunif : ∀ t M : ℕ, N ≤ 2 * r * M → r * (A ∩ Finset.Icc t (t + M)).card ≤ 2 * M
    · have hlogr_nn : 0 ≤ Real.log (r : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
      have hpow_le : (2 + Real.log (r : ℝ)) ^ D₀ ≤ (2 + Real.log (r : ℝ)) ^ (D₀ + 2) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hK_le : K₀ * (2 + Real.log (r : ℝ)) ^ D₀ ≤ C * (2 + Real.log (r : ℝ)) ^ (D₀ + 2) :=
        mul_le_mul hK₀_le hpow_le (by positivity) (by linarith)
      exact hunif_solve N r hr2 (hK_le.trans hNlog) A hAsub hdens hunif
    · push Not at hunif
      obtain ⟨t, M, hM_lo, hM_hi⟩ := hunif
      have h4k : 4 * k < N := four_k_lt_of_log hk hr2 hC4k hNlog
      by_cases hr_eq2 : r = 2
      · subst hr_eq2
        exact ap_of_two_concentrated hk h4k hAsub hM_lo hM_hi
      · have hr3 : 3 ≤ r := by omega
        set r' := (3 * r + 2) / 4
        have hr'_lt : r' < r := by dsimp [r']; omega
        have hr'_ge2 : 2 ≤ r' := by dsimp [r']; omega
        have hM1 : 1 ≤ M := by
          by_contra hM0
          have : M = 0 := by omega
          rw [this, mul_zero] at hM_lo
          omega
        set N' := M + 1
        let B : Finset ℕ := (A ∩ Finset.Icc t (t + M)).image (fun x => x - t)
        have hBsub : B ⊆ Finset.range N' := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          have hxI := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2
          exact Finset.mem_range.mpr (by dsimp [N']; omega)
        have hBcard : B.card = (A ∩ Finset.Icc t (t + M)).card := by
          refine Finset.card_image_of_injOn (fun x₁ hx₁ x₂ hx₂ heq => ?_)
          have h1 := Finset.mem_Icc.mp (Finset.mem_inter.mp hx₁).2
          have h2 := Finset.mem_Icc.mp (Finset.mem_inter.mp hx₂).2
          omega
        have hBdens : N' ≤ r' * B.card := by
          rw [hBcard]
          exact density_contract_card hr3 hM1 hM_hi
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hN'_pos : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast (show 0 < N' by dsimp [N']; omega)
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
        have hlog_N_le : Real.log (N : ℝ) ≤ Real.log (2 * (r : ℝ)) + Real.log (N' : ℝ) := by
          have hnat : N ≤ 2 * r * N' := hM_lo.trans (Nat.mul_le_mul_left (2 * r) (Nat.le_succ M))
          have hreal : (N : ℝ) ≤ (2 * (r : ℝ)) * (N' : ℝ) := by exact_mod_cast hnat
          calc Real.log (N : ℝ) ≤ Real.log ((2 * (r : ℝ)) * (N' : ℝ)) := Real.log_le_log hN_pos hreal
            _ = Real.log (2 * (r : ℝ)) + Real.log (N' : ℝ) :=
                Real.log_mul (by positivity) hN'_pos.ne'
        have htele := telescoping_pow_step (D := D₀) hr3 hC12
        have hN'log : C * (2 + Real.log (r' : ℝ)) ^ (D₀ + 2) ≤ Real.log (N' : ℝ) := by
          dsimp only [r'] at htele ⊢
          linarith
        obtain ⟨a', d, hd, _, hmemB⟩ := ih r' hr'_lt hr'_ge2 N' hN'log B hBsub hBdens
        have hmemA : ∀ i : Fin k, t + a' + i.val * d ∈ A := by
          intro i
          obtain ⟨x, hx, hxt⟩ := Finset.mem_image.mp (hmemB i)
          have hxA := (Finset.mem_inter.mp hx).1
          have hxI := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2
          have hxeq : x = t + a' + i.val * d := by omega
          rwa [← hxeq]
        have hend : t + a' + (k - 1) * d < N :=
          Finset.mem_range.mp (hAsub (hmemA ⟨k - 1, by omega⟩))
        exact ⟨t + a', d, hd, hend, hmemA⟩

/-- Main reduction bridge. -/
theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3.H2 := by
  intro h1 h2 k hk
  by_cases hk4 : k = 4
  · subst hk4
    obtain ⟨K₁, D₁, hK₁, _, force1⟩ := h1
    let C : ℝ := max (max K₁ 12) (Real.log (4 * (4 : ℝ)) + 1)
    have hC12 : 12 ≤ C := (le_max_right K₁ 12).trans (le_max_left _ _)
    refine ⟨C, D₁ + 2, by linarith, by omega, ?_⟩
    intro N r hr2 hNlog A hAsub hdens _hex
    exact solve_by_color_contraction (by decide : 4 ≤ 4)
      ((le_max_left K₁ 12).trans (le_max_left _ _)) hC12
      (by have : Real.log (4 * (4 : ℝ)) + 1 ≤ C := le_max_right _ _; push_cast; linarith)
      (fun N₀ r₀ hr₀ hlog₀ A₀ hA₀ hd₀ hu₀ => by simpa using force1 N₀ r₀ hr₀ hlog₀ A₀ hA₀ hd₀ hu₀)
      r hr2 N hNlog A hAsub hdens
  · have hk5 : 5 ≤ k := by omega
    obtain ⟨K₂, D₂, hK₂, _, force2⟩ := h2 k hk5
    let C : ℝ := max (max K₂ 12) (Real.log (4 * (k : ℝ)) + 1)
    have hC12 : 12 ≤ C := (le_max_right K₂ 12).trans (le_max_left _ _)
    refine ⟨C, D₂ + 2, by linarith, by omega, ?_⟩
    intro N r hr2 hNlog A hAsub hdens _hex
    exact solve_by_color_contraction hk
      ((le_max_left K₂ 12).trans (le_max_left _ _)) hC12 (le_max_right _ _)
      force2 r hr2 N hNlog A hAsub hdens

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R3
