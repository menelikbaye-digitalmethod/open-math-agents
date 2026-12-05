import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R3.H2.R2.H2.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R3.H2.R2.H2
-- Credit: @drdedge

/-!
# Translation and 2x Density-Boost Renormalization for 3x-Concentrated Subintervals

Reduces `R2.H2.R3.H2.R2.H2` (concentrated subinterval `3 * M' < r * |B ∩ Icc t' (t' + M')|`):
- `H1`: Proved subinterval translation and `2x`-boost lemma (`B' ⊆ range (M' + 1)` with
  `2 * (M' + 1) < r * |B'|` when `2 <= M'`, plus progression lift back to `B`) (`prove_H1`).
- `H2`: Locally `4x`-regular branch on `2x`-boosted subset `B' ⊆ range N''`.
- `H3`: Locally `4x`-concentrated branch on `2x`-boosted subset `B' ⊆ range N''`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2_H2_R2

open Finset Real

/-- Subinterval translation, 2x-boost when `2 <= M'`, and progression lift back to `B`. -/
def H1 : Prop :=
  ∀ (k N' r t' M' : ℕ) (B : Finset ℕ),
    B ⊆ Finset.range N' → 2 ≤ M' → 3 * M' < r * (B ∩ Finset.Icc t' (t' + M')).card → 0 < k →
    let B' := (B ∩ Finset.Icc t' (t' + M')).image (fun x => x - t')
    B' ⊆ Finset.range (M' + 1) ∧ 2 * (M' + 1) < r * B'.card ∧
      (∀ a' d : ℕ, 0 < d → (∀ i : Fin k, a' + i.val * d ∈ B') →
        t' + a' + (k - 1) * d < N' ∧ ∀ i : Fin k, t' + a' + i.val * d ∈ B)

/-- Locally 4x-regular branch on 2x-boosted translated subsets `B' ⊆ Finset.range N''`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N'' r : ℕ, 2 ≤ r → 3 ≤ N'' → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N'' : ℝ) →
      ∀ B' : Finset ℕ, B' ⊆ Finset.range N'' → 2 * N'' < r * B'.card →
        (∀ t'' M'' : ℕ, N'' ≤ 2 * r * M'' → r * (B' ∩ Finset.Icc t'' (t'' + M'')).card ≤ 4 * M'') →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N'' ∧ ∀ i : Fin k, a + i.val * d ∈ B'

/-- Locally 4x-concentrated branch on 2x-boosted translated subsets `B' ⊆ Finset.range N''`. -/
def H3 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N'' r : ℕ, 2 ≤ r → 3 ≤ N'' → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N'' : ℝ) →
      ∀ B' : Finset ℕ, B' ⊆ Finset.range N'' → 2 * N'' < r * B'.card →
        (∃ t'' M'' : ℕ, N'' ≤ 2 * r * M'' ∧ 4 * M'' < r * (B' ∩ Finset.Icc t'' (t'' + M'')).card) →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N'' ∧ ∀ i : Fin k, a + i.val * d ∈ B'

theorem prove_H1 : H1 := by
  intro k N' r t' M' B hBsub hM'2 hM'hi hkpos
  dsimp only
  let B' := (B ∩ Finset.Icc t' (t' + M')).image (fun x => x - t')
  have hB'sub : B' ⊆ Finset.range (M' + 1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxIcc := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2
    rw [Finset.mem_range]
    omega
  have hB'card : B'.card = (B ∩ Finset.Icc t' (t' + M')).card := by
    refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq => ?_
    have h1 := Finset.mem_Icc.mp (Finset.mem_inter.mp hx₁).2
    have h2 := Finset.mem_Icc.mp (Finset.mem_inter.mp hx₂).2
    omega
  have hB'boost : 2 * (M' + 1) < r * B'.card := by
    rw [hB'card]
    omega
  refine ⟨hB'sub, hB'boost, fun a' d _ hmemB' => ?_⟩
  have hmemB : ∀ i : Fin k, t' + a' + i.val * d ∈ B := by
    intro i
    rcases Finset.mem_image.mp (hmemB' i) with ⟨x, hx, hxt⟩
    have hxB := (Finset.mem_inter.mp hx).1
    have hxIcc := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2
    have hxeq : x = t' + a' + i.val * d := by omega
    rwa [← hxeq]
  have hend : t' + a' + (k - 1) * d < N' :=
    Finset.mem_range.mp (hBsub (hmemB ⟨k - 1, by omega⟩))
  exact ⟨hend, hmemB⟩

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2.H2 := by
  intro h1 h2 h3 k hk
  obtain ⟨K1, D1, hK1, hD1, force1⟩ := h2 k hk
  obtain ⟨K2, D2, hK2, hD2, force2⟩ := h3 k hk
  let K : ℝ := max K1 K2 + 2
  let D : ℕ := max 2 (max D1 D2)
  have hK_ge1 : 1 ≤ K := by
    have : 1 ≤ max K1 K2 := le_trans hK1 (le_max_left K1 K2)
    dsimp only [K]
    linarith
  have hD_ge2 : 2 ≤ D := le_max_left 2 (max D1 D2)
  have hD_pos : 0 < D := by omega
  refine ⟨K, D, hK_ge1, hD_pos, ?_⟩
  intro N' r hr2 hN'3 hN'log B hBsub _hBcard hex
  rcases hex with ⟨t', M', hM'_lo, hM'_hi⟩
  let N'' : ℕ := M' + 1
  let B' : Finset ℕ := (B ∩ Finset.Icc t' (t' + M')).image (fun x => x - t')
  have hlogr_nn : 0 ≤ Real.log (r : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
  have hx_ge2 : (2 : ℝ) ≤ 2 + Real.log (r : ℝ) := by linarith
  have hx_ge1 : (1 : ℝ) ≤ 2 + Real.log (r : ℝ) := by linarith
  have hpow2_le_D : (2 + Real.log (r : ℝ)) ^ 2 ≤ (2 + Real.log (r : ℝ)) ^ D :=
    pow_le_pow_right₀ hx_ge1 hD_ge2
  have hpow1_le_D : (2 + Real.log (r : ℝ)) ^ 1 ≤ (2 + Real.log (r : ℝ)) ^ D :=
    pow_le_pow_right₀ hx_ge1 (by omega)
  have hx_le_powD : 2 + Real.log (r : ℝ) ≤ (2 + Real.log (r : ℝ)) ^ D := by
    simpa only [pow_one] using hpow1_le_D
  have hpowD_ge4 : (4 : ℝ) ≤ (2 + Real.log (r : ℝ)) ^ D := by
    have h4 : (4 : ℝ) ≤ (2 + Real.log (r : ℝ)) ^ 2 := by nlinarith
    exact h4.trans hpow2_le_D
  have hmaxK_ge1 : 1 ≤ max K1 K2 := le_trans hK1 (le_max_left K1 K2)
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast (by omega : 0 < N')
  have hN''_pos : (0 : ℝ) < (N'' : ℝ) := by exact_mod_cast Nat.succ_pos M'
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have h2r_pos : (0 : ℝ) < 2 * (r : ℝ) := by linarith
  have hN'_le_prod : (N' : ℝ) ≤ (2 * (r : ℝ)) * (N'' : ℝ) := by
    have hnat : N' ≤ 2 * r * N'' := hM'_lo.trans (Nat.mul_le_mul_left (2 * r) (Nat.le_succ M'))
    exact_mod_cast hnat
  have hlog_N'_le : Real.log (N' : ℝ) ≤ Real.log (2 * (r : ℝ)) + Real.log (N'' : ℝ) := by
    calc Real.log (N' : ℝ)
        ≤ Real.log ((2 * (r : ℝ)) * (N'' : ℝ)) :=
          Real.log_le_log hN'_pos hN'_le_prod
      _ = Real.log (2 * (r : ℝ)) + Real.log (N'' : ℝ) :=
          Real.log_mul h2r_pos.ne' hN''_pos.ne'
  have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog2r_le : Real.log (2 * (r : ℝ)) ≤ 2 + Real.log (r : ℝ) := by
    rw [Real.log_mul (by norm_num) hr_pos.ne']
    linarith
  have hlogN''_ge : max K1 K2 * (2 + Real.log (r : ℝ)) ^ D + (2 + Real.log (r : ℝ)) ^ D ≤
      Real.log (N'' : ℝ) := by
    have hKexp : K * (2 + Real.log (r : ℝ)) ^ D =
        max K1 K2 * (2 + Real.log (r : ℝ)) ^ D + 2 * (2 + Real.log (r : ℝ)) ^ D := by
      dsimp only [K]
      ring
    linarith
  have hlogN''_ge8 : (8 : ℝ) ≤ Real.log (N'' : ℝ) := by
    have h4a : (4 : ℝ) ≤ max K1 K2 * (2 + Real.log (r : ℝ)) ^ D := by nlinarith
    linarith
  have hlog3_le : Real.log (3 : ℝ) ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hN''_ge3 : 3 ≤ N'' := by
    have hlt_log : Real.log (3 : ℝ) < Real.log (N'' : ℝ) := by linarith
    have hlt_real : (3 : ℝ) < (N'' : ℝ) :=
      (Real.log_lt_log_iff (by norm_num) hN''_pos).mp hlt_log
    have hlt_nat : 3 < N'' := by exact_mod_cast hlt_real
    omega
  have hM'_ge2 : 2 ≤ M' := by
    dsimp only [N''] at hN''_ge3
    omega
  have hN''log_main : max K1 K2 * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N'' : ℝ) := by
    linarith
  have hpowD1_le : (2 + Real.log (r : ℝ)) ^ D1 ≤ (2 + Real.log (r : ℝ)) ^ D :=
    pow_le_pow_right₀ hx_ge1 ((le_max_left D1 D2).trans (le_max_right 2 _))
  have hpowD2_le : (2 + Real.log (r : ℝ)) ^ D2 ≤ (2 + Real.log (r : ℝ)) ^ D :=
    pow_le_pow_right₀ hx_ge1 ((le_max_right D1 D2).trans (le_max_right 2 _))
  have hN''log1 : K1 * (2 + Real.log (r : ℝ)) ^ D1 ≤ Real.log (N'' : ℝ) := by
    have hle1 : K1 * (2 + Real.log (r : ℝ)) ^ D1 ≤ max K1 K2 * (2 + Real.log (r : ℝ)) ^ D :=
      mul_le_mul (le_max_left K1 K2) hpowD1_le (by positivity) (by linarith)
    exact hle1.trans hN''log_main
  have hN''log2 : K2 * (2 + Real.log (r : ℝ)) ^ D2 ≤ Real.log (N'' : ℝ) := by
    have hle2 : K2 * (2 + Real.log (r : ℝ)) ^ D2 ≤ max K1 K2 * (2 + Real.log (r : ℝ)) ^ D :=
      mul_le_mul (le_max_right K1 K2) hpowD2_le (by positivity) (by linarith)
    exact hle2.trans hN''log_main
  obtain ⟨hB'sub, hB'boost, hB'lift⟩ := h1 k N' r t' M' B hBsub hM'_ge2 hM'_hi (by omega)
  have hAP_B' : ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N'' ∧ ∀ i : Fin k, a + i.val * d ∈ B' := by
    by_cases hconc :
        ∃ t'' M'' : ℕ, N'' ≤ 2 * r * M'' ∧ 4 * M'' < r * (B' ∩ Finset.Icc t'' (t'' + M'')).card
    · exact force2 N'' r hr2 hN''_ge3 hN''log2 B' hB'sub hB'boost hconc
    · refine force1 N'' r hr2 hN''_ge3 hN''log1 B' hB'sub hB'boost ?_
      intro t'' M'' hM''
      by_contra hlt
      exact hconc ⟨t'', M'', hM'', by omega⟩
  rcases hAP_B' with ⟨a', d, hd, _, hmemB'⟩
  obtain ⟨hend, hmemB⟩ := hB'lift a' d hd hmemB'
  exact ⟨t' + a', d, hd, hend, hmemB⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2_H2_R2
