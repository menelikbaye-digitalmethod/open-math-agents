import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1

/-!
# Multiplicative density-increment reduction for 4-AP-free sets (Erdős #142)

Reduces `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1`
(the stretched-exponential bound `r 4 N ≤ C * N * exp (-c * (log N) ^ ε)`) into:
- `H1`: a uniform multiplicative density-increment step for 4-AP-free subsets
  `A ⊆ [1, N]` of density `α ≤ 1/2`.
- `H2`: Szemerédi's `k = 4` sublinear cutoff `r 4 N ≤ (1 / 2) * N` for sufficiently large `N`.

Rescaling invariance (`apFree_rescaled`) and one-step strong induction (`iterated_density_bound`)
telescope the length losses into `K₀ * exp (Ctot * (log (2 / α)) ^ (B + 1))`, yielding
`ε = 1 / (B + 1)`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R1

open Erdos142 Real

lemma apFree_rescaled {M a d : ℕ} (hd : 0 < d) {A : Finset ℕ}
    (hfree : (A : Set ℕ).IsAPOfLengthFree 4) :
    ((Finset.Icc 1 M).filter (fun i => a + (i - 1) * d ∈ A) : Set ℕ).IsAPOfLengthFree 4 := by
  change ((Finset.Icc 1 M).filter (fun i => a + (i - 1) * d ∈ A) : Set ℕ).IsAPOfLengthFree ((4 : ℕ) : ℕ∞)
  change (A : Set ℕ).IsAPOfLengthFree ((4 : ℕ) : ℕ∞) at hfree
  rw [OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1.apFree_iff (by decide : 1 < 4)] at hfree ⊢
  rintro ⟨a', d', hd', hmem⟩
  apply hfree
  refine ⟨a + (a' - 1) * d, d' * d, Nat.mul_pos hd' hd, fun j hj => ?_⟩
  have hjmem := Finset.mem_filter.mp (hmem j hj)
  have ha0 : 1 ≤ a' := by
    simpa using (Finset.mem_Icc.mp (Finset.mem_filter.mp (hmem 0 (by decide))).1).1
  have hidx : a' + j * d' - 1 = (a' - 1) + j * d' := by omega
  have hval : a + (a' + j * d' - 1) * d = a + (a' - 1) * d + j * (d' * d) := by
    rw [hidx]; ring
  exact hval ▸ hjmem.2

lemma card_le_r4 {M : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 M)
    (hfree : (S : Set ℕ).IsAPOfLengthFree 4) : S.card ≤ Erdos142.r 4 M := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hfree, rfl⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma pow_sub_ge_mul {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (n : ℕ) :
    (x - y) * y ^ n ≤ x ^ (n + 1) - y ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n _ =>
    have hx : 0 ≤ x := hy.trans hxy
    have hpow : y ^ (n + 1) ≤ x ^ (n + 1) := pow_le_pow_left₀ hy hxy (n + 1)
    have hnonneg : 0 ≤ x * (x ^ (n + 1) - y ^ (n + 1)) := mul_nonneg hx (sub_nonneg.mpr hpow)
    have hring : x ^ (n + 1 + 1) - y ^ (n + 1 + 1) =
        x * (x ^ (n + 1) - y ^ (n + 1)) + (x - y) * y ^ (n + 1) := by ring
    linarith only [hring, hnonneg]

lemma pow_step_gap {C Ctot x : ℝ} {B : ℕ} (hC : 0 < C) (hx : Real.log 4 ≤ x)
    (hCtot : C * (2 : ℝ) ^ B / Real.log (5 / 4) ≤ Ctot) :
    C * x ^ B + Ctot * (x - Real.log (5 / 4)) ^ (B + 1) ≤ Ctot * x ^ (B + 1) := by
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hδ_pos : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have hδ_le : Real.log (5 / 4) ≤ Real.log 4 / 2 := by
    have hmul : Real.log (5 / 4) + Real.log (5 / 4) = Real.log ((5 / 4) * (5 / 4)) :=
      (Real.log_mul (by norm_num) (by norm_num)).symm
    have hle : Real.log ((5 / 4) * (5 / 4)) ≤ Real.log 4 :=
      Real.log_le_log (by norm_num) (by norm_num)
    linarith only [hmul, hle]
  have hx2 : x / 2 ≤ x - Real.log (5 / 4) := by linarith only [hx, hlog4_pos, hδ_le]
  have hy_nonneg : 0 ≤ x - Real.log (5 / 4) := by linarith only [hx, hlog4_pos, hx2]
  have hy_le : x - Real.log (5 / 4) ≤ x := by linarith only [hδ_pos]
  have hgap := pow_sub_ge_mul hy_nonneg hy_le B
  have hpow2 : (x / 2) ^ B ≤ (x - Real.log (5 / 4)) ^ B := pow_le_pow_left₀ (by linarith only [hx, hlog4_pos]) hx2 B
  have hpow_div : (x / 2) ^ B = x ^ B / (2 : ℝ) ^ B := by rw [div_pow]
  have h2B_pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hCtot_pos : 0 ≤ Ctot := le_trans (by positivity) hCtot
  have hprod_nonneg : 0 ≤ Real.log (5 / 4) * (x ^ B / (2 : ℝ) ^ B) :=
    mul_nonneg hδ_pos.le (div_nonneg (pow_nonneg (by linarith only [hx, hlog4_pos]) B) h2B_pos.le)
  have hstep1 : C * x ^ B ≤ Ctot * (Real.log (5 / 4) * (x - Real.log (5 / 4)) ^ B) := by
    calc
      C * x ^ B = (C * (2 : ℝ) ^ B / Real.log (5 / 4)) * (Real.log (5 / 4) * (x ^ B / (2 : ℝ) ^ B)) := by
        field_simp [hδ_pos.ne', h2B_pos.ne']
      _ ≤ Ctot * (Real.log (5 / 4) * (x ^ B / (2 : ℝ) ^ B)) :=
        mul_le_mul_of_nonneg_right hCtot hprod_nonneg
      _ ≤ Ctot * (Real.log (5 / 4) * (x - Real.log (5 / 4)) ^ B) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hδ_pos.le) hCtot_pos
        linarith only [hpow_div, hpow2]
  have hdiff : Ctot * (Real.log (5 / 4) * (x - Real.log (5 / 4)) ^ B) ≤
      Ctot * (x ^ (B + 1) - (x - Real.log (5 / 4)) ^ (B + 1)) := by
    refine mul_le_mul_of_nonneg_left ?_ hCtot_pos
    simpa [show x - (x - Real.log (5 / 4)) = Real.log (5 / 4) by ring] using hgap
  linarith only [hstep1, hdiff]

lemma log_two_div_step {α α' : ℝ} (hα : 0 < α) (hα' : 0 < α') (hge : (5 / 4 : ℝ) * α ≤ α') :
    Real.log (2 / α') ≤ Real.log (2 / α) - Real.log (5 / 4) := by
  have hdiv : 2 / α' ≤ (2 / α) / (5 / 4) := by
    rw [div_div, div_le_div_iff₀ hα' (by positivity)]
    linarith only [hge]
  have hlog_div : Real.log (2 / α') ≤ Real.log ((2 / α) / (5 / 4)) :=
    Real.log_le_log (div_pos (by norm_num) hα') hdiv
  rwa [Real.log_div (div_pos (by norm_num) hα).ne' (by norm_num)] at hlog_div

lemma base_exp_le_step {N C₀ C Ctot x K₀ : ℝ} {B : ℕ}
    (hx : Real.log 4 ≤ x) (hK₀ : C₀ ≤ K₀) (hC₀ : 1 ≤ C₀)
    (hCtot : C / Real.log 4 ≤ Ctot) (hCtot_pos : 0 < Ctot)
    (hbase : N ≤ C₀ * Real.exp (C * x ^ B)) :
    N ≤ K₀ * Real.exp (Ctot * x ^ (B + 1)) := by
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hpow_pos : 0 ≤ x ^ B := pow_nonneg (le_trans hlog4_pos.le hx) B
  have hC_le : C * x ^ B ≤ Ctot * x ^ (B + 1) := by
    calc
      C * x ^ B = (C / Real.log 4) * (Real.log 4 * x ^ B) := by
        field_simp [hlog4_pos.ne']
      _ ≤ Ctot * (x * x ^ B) :=
        mul_le_mul hCtot (mul_le_mul_of_nonneg_right hx hpow_pos)
          (mul_nonneg hlog4_pos.le hpow_pos) hCtot_pos.le
      _ = Ctot * x ^ (B + 1) := by rw [pow_succ']
  exact hbase.trans (mul_le_mul hK₀ (Real.exp_le_exp.mpr hC_le) (Real.exp_pos _).le (by linarith only [hC₀, hK₀]))

lemma step_exp_telescope {N M K₀ C Ctot x x' : ℝ} {B : ℕ}
    (hK₀_pos : 0 ≤ K₀)
    (hN_le_M : N ≤ M * Real.exp (C * x ^ B))
    (hIH : M ≤ K₀ * Real.exp (Ctot * x' ^ (B + 1)))
    (hpow_le : x' ^ (B + 1) ≤ (x - Real.log (5 / 4)) ^ (B + 1))
    (hCtot_pos : 0 ≤ Ctot)
    (hgap : C * x ^ B + Ctot * (x - Real.log (5 / 4)) ^ (B + 1) ≤ Ctot * x ^ (B + 1)) :
    N ≤ K₀ * Real.exp (Ctot * x ^ (B + 1)) := by
  have h1 : N ≤ (K₀ * Real.exp (Ctot * x' ^ (B + 1))) * Real.exp (C * x ^ B) :=
    hN_le_M.trans (mul_le_mul_of_nonneg_right hIH (Real.exp_pos _).le)
  have h2 : (K₀ * Real.exp (Ctot * x' ^ (B + 1))) * Real.exp (C * x ^ B) =
      K₀ * Real.exp (C * x ^ B + Ctot * x' ^ (B + 1)) := by
    rw [mul_assoc, ← Real.exp_add, add_comm]
  have h3 : C * x ^ B + Ctot * x' ^ (B + 1) ≤ C * x ^ B + Ctot * (x - Real.log (5 / 4)) ^ (B + 1) := by
    have hm := mul_le_mul_of_nonneg_left hpow_le hCtot_pos
    linarith only [hm]
  have h4 : K₀ * Real.exp (C * x ^ B + Ctot * x' ^ (B + 1)) ≤ K₀ * Real.exp (Ctot * x ^ (B + 1)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h3.trans hgap)) hK₀_pos
  exact (h2 ▸ h1).trans h4

lemma iterated_density_bound
    {C₀ C Ctot K₀ : ℝ} {B N₀ : ℕ} (hC₀ : 1 ≤ C₀) (hC : 0 < C) (hN₀ : 4 ≤ N₀)
    (hCtot_left : C / Real.log 4 ≤ Ctot)
    (hCtot_right : C * (2 : ℝ) ^ B / Real.log (5 / 4) ≤ Ctot)
    (hK₀_left : (N₀ : ℝ) ≤ K₀) (hK₀_right : C₀ ≤ K₀)
    (hinc : ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (A : Set ℕ).IsAPOfLengthFree 4 → 0 < A.card →
      let α : ℝ := (A.card : ℝ) / (N : ℝ)
      α ≤ 1 / 2 →
      (N : ℝ) ≤ C₀ * Real.exp (C * (Real.log (2 / α)) ^ B) ∨
      ∃ a d M : ℕ, 0 < d ∧ 2 ≤ M ∧ M < N ∧
        (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * d ∈ Finset.Icc 1 N) ∧
        (M : ℝ) ≥ (N : ℝ) * Real.exp (-C * (Real.log (2 / α)) ^ B) ∧
        ((((Finset.Icc 1 M).filter (fun i => a + (i - 1) * d ∈ A)).card : ℝ) ≥
          (5 / 4 : ℝ) * α * (M : ℝ)))
    (hcut : ∀ N : ℕ, N₀ ≤ N → (Erdos142.r 4 N : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ)) :
    ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (A : Set ℕ).IsAPOfLengthFree 4 → 0 < A.card →
      (N : ℝ) ≤ K₀ * Real.exp (Ctot * (Real.log (2 / ((A.card : ℝ) / (N : ℝ)))) ^ (B + 1)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN A hA hfree hpos
    let α : ℝ := (A.card : ℝ) / (N : ℝ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hpos
    have hA_le_N : (A.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_mono hA).trans_eq (Nat.card_Icc 1 N)
    have hα_pos : 0 < α := div_pos hA_pos hN_pos
    have hα_le_1 : α ≤ 1 := (div_le_one hN_pos).mpr hA_le_N
    have h2α_ge_2 : 2 ≤ 2 / α := by
      rw [le_div_iff₀ hα_pos]
      linarith only [hα_le_1]
    have hx_ge_log2 : Real.log 2 ≤ Real.log (2 / α) :=
      Real.log_le_log (by norm_num) h2α_ge_2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hCtot_pos : 0 < Ctot := lt_of_lt_of_le (div_pos hC hlog4_pos) hCtot_left
    have hK₀_nonneg : 0 ≤ K₀ := le_trans (by positivity) hK₀_left
    by_cases hα_half : α ≤ 1 / 2
    · have h2α_ge_4 : 4 ≤ 2 / α := by
        rw [le_div_iff₀ hα_pos]
        linarith only [hα_half]
      have hx_ge_log4 : Real.log 4 ≤ Real.log (2 / α) :=
        Real.log_le_log (by norm_num) h2α_ge_4
      rcases hinc N hN A hA hfree hpos hα_half with hbase | ⟨a, d, M, hd, hM2, hMN, _, hMlen, hAdens⟩
      · exact base_exp_le_step hx_ge_log4 hK₀_right hC₀ hCtot_left hCtot_pos hbase
      · let A' := (Finset.Icc 1 M).filter (fun i => a + (i - 1) * d ∈ A)
        have hA'_sub : A' ⊆ Finset.Icc 1 M := Finset.filter_subset _ _
        have hA'_free : (A' : Set ℕ).IsAPOfLengthFree 4 := apFree_rescaled hd hfree
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
        have hA'_pos_real : (0 : ℝ) < (A'.card : ℝ) := by
          have hpos_rhs : 0 < (5 / 4 : ℝ) * α * (M : ℝ) := by positivity
          exact lt_of_lt_of_le hpos_rhs hAdens
        have hA'_pos : 0 < A'.card := by
          by_contra! h0
          have hcz : (A'.card : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero h0
          linarith only [hA'_pos_real, hcz]
        have hIH := ih M hMN hM2 A' hA'_sub hA'_free hA'_pos
        let α' : ℝ := (A'.card : ℝ) / (M : ℝ)
        have hα'_ge : (5 / 4 : ℝ) * α ≤ α' := by
          dsimp [α']
          rwa [le_div_iff₀ hM_pos]
        have hA'_le_M : (A'.card : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (Finset.card_mono hA'_sub).trans_eq (Nat.card_Icc 1 M)
        have hα'_pos : 0 < α' := div_pos hA'_pos_real hM_pos
        have hα'_le_1 : α' ≤ 1 := (div_le_one hM_pos).mpr hA'_le_M
        have h2α'_ge_2 : 2 ≤ 2 / α' := by
          rw [le_div_iff₀ hα'_pos]
          linarith only [hα'_le_1]
        have hx'_nonneg : 0 ≤ Real.log (2 / α') :=
          le_trans hlog2_pos.le (Real.log_le_log (by norm_num) h2α'_ge_2)
        have hx'_le := log_two_div_step hα_pos hα'_pos hα'_ge
        have hpow_le : (Real.log (2 / α')) ^ (B + 1) ≤ (Real.log (2 / α) - Real.log (5 / 4)) ^ (B + 1) :=
          pow_le_pow_left₀ hx'_nonneg hx'_le (B + 1)
        have hgap := pow_step_gap hC hx_ge_log4 hCtot_right
        have hN_le_M : (N : ℝ) ≤ (M : ℝ) * Real.exp (C * (Real.log (2 / α)) ^ B) := by
          have h1 := mul_le_mul_of_nonneg_right hMlen (Real.exp_pos (C * (Real.log (2 / α)) ^ B)).le
          have hmul_exp : Real.exp (-C * (Real.log (2 / α)) ^ B) *
              Real.exp (C * (Real.log (2 / α)) ^ B) = 1 := by
            rw [← Real.exp_add]; simp
          rw [mul_assoc, hmul_exp, mul_one] at h1
          exact h1
        exact step_exp_telescope hK₀_nonneg hN_le_M hIH hpow_le hCtot_pos.le hgap
    · have hN_lt_N₀ : N < N₀ := by
        by_contra! hge
        have hr := hcut N hge
        have hcard_le : (A.card : ℝ) ≤ (Erdos142.r 4 N : ℝ) := by
          exact_mod_cast card_le_r4 hA hfree
        have hα_le : α ≤ 1 / 2 := by
          dsimp [α]
          rw [div_le_iff₀ hN_pos]
          linarith only [hr, hcard_le]
        exact hα_half hα_le
      have hN_le_K₀ : (N : ℝ) ≤ K₀ :=
        le_trans (by exact_mod_cast (le_of_lt hN_lt_N₀)) hK₀_left
      have hexp_ge_1 : 1 ≤ Real.exp (Ctot * (Real.log (2 / α)) ^ (B + 1)) := by
        apply Real.one_le_exp
        exact mul_nonneg hCtot_pos.le (pow_nonneg (le_trans hlog2_pos.le hx_ge_log2) (B + 1))
      calc
        (N : ℝ) ≤ K₀ := hN_le_K₀
        _ = K₀ * 1 := (mul_one K₀).symm
        _ ≤ K₀ * Real.exp (Ctot * (Real.log (2 / α)) ^ (B + 1)) :=
          mul_le_mul_of_nonneg_left hexp_ge_1 hK₀_nonneg

lemma stretched_exp_of_iterated {K₀ Ctot x a : ℝ} {B : ℕ}
    (hK₀ : 4 ≤ K₀) (hCtot : 0 < Ctot) (ha_pos : 0 < a) (ha_le : a ≤ x) (hx_big : K₀ ^ 2 < x)
    (hbound : x ≤ K₀ * Real.exp (Ctot * (Real.log (2 / (a / x))) ^ (B + 1))) :
    a ≤ 2 * x * Real.exp (-((2 * Ctot) ^ (-(((B + 1 : ℕ) : ℝ)⁻¹))) *
      (Real.log x) ^ (((B + 1 : ℕ) : ℝ)⁻¹)) := by
  have hK₀_pos : 0 < K₀ := by linarith only [hK₀]
  have hx_pos : 0 < x := lt_trans (sq_pos_of_pos hK₀_pos) hx_big
  have h16 : (16 : ℝ) ≤ K₀ ^ 2 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hK₀ 2
    norm_num at hp
    exact hp
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [h16, hx_big])
  have hα_pos : 0 < a / x := div_pos ha_pos hx_pos
  have hα_le_1 : a / x ≤ 1 := (div_le_one hx_pos).mpr ha_le
  have h2α_ge_2 : 2 ≤ 2 / (a / x) := by
    rw [le_div_iff₀ hα_pos]
    linarith only [hα_le_1]
  have hx_nonneg : 0 ≤ Real.log (2 / (a / x)) :=
    le_trans (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le (Real.log_le_log (by norm_num) h2α_ge_2)
  have hxK_pos : 0 < x / K₀ := div_pos hx_pos hK₀_pos
  have hdiv_exp : x / K₀ ≤ Real.exp (Ctot * (Real.log (2 / (a / x))) ^ (B + 1)) := by
    rw [div_le_iff₀ hK₀_pos]
    linarith only [hbound]
  have hlog_div : Real.log (x / K₀) ≤ Ctot * (Real.log (2 / (a / x))) ^ (B + 1) := by
    have h1 := Real.log_le_log hxK_pos hdiv_exp
    rwa [Real.log_exp] at h1
  have hx_le_sq : x ≤ (x / K₀) ^ 2 := by
    have hK_lt : K₀ < x / K₀ := by
      rw [lt_div_iff₀ hK₀_pos]
      simpa [sq] using hx_big
    calc
      x = K₀ * (x / K₀) := by field_simp [hK₀_pos.ne']
      _ ≤ (x / K₀) * (x / K₀) := mul_le_mul_of_nonneg_right hK_lt.le hxK_pos.le
      _ = (x / K₀) ^ 2 := by ring
  have hlogx_le : Real.log x ≤ 2 * Real.log (x / K₀) := by
    have h1 := Real.log_le_log hx_pos hx_le_sq
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hB1_pos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
  have hε_pos : 0 < ((B + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr hB1_pos
  have hc_pos : 0 < (2 * Ctot) ^ (-((B + 1 : ℕ) : ℝ)⁻¹) := Real.rpow_pos_of_pos (by positivity) _
  have hc_pow : ((2 * Ctot) ^ (-((B + 1 : ℕ) : ℝ)⁻¹)) ^ (B + 1) = (2 * Ctot)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hmul : -((B + 1 : ℕ) : ℝ)⁻¹ * ((B + 1 : ℕ) : ℝ) = -1 := by
      field_simp [hB1_pos.ne']
    rw [hmul, Real.rpow_neg_one]
  have hrpow_pow : ((Real.log x) ^ ((B + 1 : ℕ) : ℝ)⁻¹) ^ (B + 1) = Real.log x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlogx_pos.le]
    have hmul : ((B + 1 : ℕ) : ℝ)⁻¹ * ((B + 1 : ℕ) : ℝ) = 1 := by
      field_simp [hB1_pos.ne']
    rw [hmul, Real.rpow_one]
  have hpow_cmp : ((2 * Ctot) ^ (-((B + 1 : ℕ) : ℝ)⁻¹) * (Real.log x) ^ ((B + 1 : ℕ) : ℝ)⁻¹) ^ (B + 1) ≤
      (Real.log (2 / (a / x))) ^ (B + 1) := by
    rw [mul_pow, hc_pow, hrpow_pow]
    calc
      (2 * Ctot)⁻¹ * Real.log x ≤ (2 * Ctot)⁻¹ * (2 * Real.log (x / K₀)) :=
        mul_le_mul_of_nonneg_left hlogx_le (by positivity)
      _ ≤ (2 * Ctot)⁻¹ * (2 * (Ctot * (Real.log (2 / (a / x))) ^ (B + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_div (by norm_num)) (by positivity)
      _ = (Real.log (2 / (a / x))) ^ (B + 1) := by field_simp [hCtot.ne']
  have harg_le : (2 * Ctot) ^ (-((B + 1 : ℕ) : ℝ)⁻¹) * (Real.log x) ^ ((B + 1 : ℕ) : ℝ)⁻¹ ≤
      Real.log (2 / (a / x)) :=
    (pow_le_pow_iff_left₀ (mul_nonneg hc_pos.le (Real.rpow_nonneg hlogx_pos.le _))
      hx_nonneg (by omega)).mp hpow_cmp
  have hexp_le : Real.exp ((2 * Ctot) ^ (-((B + 1 : ℕ) : ℝ)⁻¹) * (Real.log x) ^ ((B + 1 : ℕ) : ℝ)⁻¹) ≤
      2 / (a / x) :=
    (Real.exp_le_exp.mpr harg_le).trans_eq (Real.exp_log (div_pos (by norm_num) hα_pos))
  have ha_bound : a * Real.exp ((2 * Ctot) ^ (-((B + 1 : ℕ) : ℝ)⁻¹) *
      (Real.log x) ^ ((B + 1 : ℕ) : ℝ)⁻¹) ≤ 2 * x := by
    have hmul := mul_le_mul_of_nonneg_left hexp_le ha_pos.le
    have h2x : a * (2 / (a / x)) = 2 * x := by field_simp [ha_pos.ne', hx_pos.ne']
    linarith only [hmul, h2x]
  have hcancel : Real.exp ((2 * Ctot) ^ (-((B + 1 : ℕ) : ℝ)⁻¹) * (Real.log x) ^ ((B + 1 : ℕ) : ℝ)⁻¹) *
      Real.exp (-((2 * Ctot) ^ (-((B + 1 : ℕ) : ℝ)⁻¹)) * (Real.log x) ^ ((B + 1 : ℕ) : ℝ)⁻¹) = 1 := by
    rw [← Real.exp_add]
    have hzero : (2 * Ctot) ^ (-((B + 1 : ℕ) : ℝ)⁻¹) * (Real.log x) ^ ((B + 1 : ℕ) : ℝ)⁻¹ +
        -((2 * Ctot) ^ (-((B + 1 : ℕ) : ℝ)⁻¹)) * (Real.log x) ^ ((B + 1 : ℕ) : ℝ)⁻¹ = 0 := by ring
    rw [hzero, Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_right ha_bound
    (Real.exp_pos (-((2 * Ctot) ^ (-((B + 1 : ℕ) : ℝ)⁻¹)) * (Real.log x) ^ ((B + 1 : ℕ) : ℝ)⁻¹)).le
  calc
    a = a * (Real.exp ((2 * Ctot) ^ (-((B + 1 : ℕ) : ℝ)⁻¹) * (Real.log x) ^ ((B + 1 : ℕ) : ℝ)⁻¹) *
        Real.exp (-((2 * Ctot) ^ (-((B + 1 : ℕ) : ℝ)⁻¹)) * (Real.log x) ^ ((B + 1 : ℕ) : ℝ)⁻¹)) := by
      rw [hcancel, mul_one]
    _ = (a * Real.exp ((2 * Ctot) ^ (-((B + 1 : ℕ) : ℝ)⁻¹) * (Real.log x) ^ ((B + 1 : ℕ) : ℝ)⁻¹)) *
        Real.exp (-((2 * Ctot) ^ (-((B + 1 : ℕ) : ℝ)⁻¹)) * (Real.log x) ^ ((B + 1 : ℕ) : ℝ)⁻¹) := by ring
    _ ≤ 2 * x * Real.exp (-((2 * Ctot) ^ (-((B + 1 : ℕ) : ℝ)⁻¹)) *
        (Real.log x) ^ ((B + 1 : ℕ) : ℝ)⁻¹) := hmul

/-- Uniform multiplicative density-increment step for 4-AP-free subsets of `[1, N]`. -/
def H1 : Prop :=
  ∃ (C₀ C : ℝ) (B : ℕ), 1 ≤ C₀ ∧ 0 < C ∧ 1 ≤ B ∧
    ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (A : Set ℕ).IsAPOfLengthFree 4 → 0 < A.card →
      let α : ℝ := (A.card : ℝ) / (N : ℝ)
      α ≤ 1 / 2 →
      (N : ℝ) ≤ C₀ * Real.exp (C * (Real.log (2 / α)) ^ B) ∨
      ∃ a d M : ℕ, 0 < d ∧ 2 ≤ M ∧ M < N ∧
        (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * d ∈ Finset.Icc 1 N) ∧
        (M : ℝ) ≥ (N : ℝ) * Real.exp (-C * (Real.log (2 / α)) ^ B) ∧
        ((((Finset.Icc 1 M).filter (fun i => a + (i - 1) * d ∈ A)).card : ℝ) ≥
          (5 / 4 : ℝ) * α * (M : ℝ))

/-- Szemerédi sublinear cutoff for 4-AP-free subsets: `r 4 N ≤ N / 2` for large `N`. -/
def H2 : Prop :=
  ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → (Erdos142.r 4 N : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1.H1 := by
  rintro ⟨C₀, C, B, hC₀, hC, _, hinc⟩ ⟨N₀, hN₀, hcut⟩
  let Ctot := max (C / Real.log 4) (C * (2 : ℝ) ^ B / Real.log (5 / 4))
  let K₀ := max (N₀ : ℝ) C₀
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hCtot_pos : 0 < Ctot := lt_of_lt_of_le (div_pos hC hlog4_pos) (le_max_left _ _)
  have hK₀_ge_4 : 4 ≤ K₀ := le_trans (by exact_mod_cast hN₀) (le_max_left _ _)
  let ε : ℝ := ((B + 1 : ℕ) : ℝ)⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
  let c : ℝ := (2 * Ctot) ^ (-ε)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  let C' : ℝ := max 2 (Real.exp (c * (Real.log (K₀ ^ 2)) ^ ε))
  have hC'_ge_2 : 2 ≤ C' := le_max_left _ _
  have hC'_pos : 0 < C' := by linarith only [hC'_ge_2]
  refine ⟨C', c, ε, hC'_pos, hc_pos, hε_pos, fun N hN => ?_⟩
  obtain ⟨A, hA, hfree, hcard⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2.extremizer (by decide : 1 < 4) N
  rw [← hcard]
  by_cases hA0 : A.card = 0
  · rw [hA0, Nat.cast_zero]
    positivity
  have hA_pos_nat : 0 < A.card := Nat.pos_of_ne_zero hA0
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA_pos_nat
  have hA_le_N : (A.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_mono hA).trans_eq (Nat.card_Icc 1 N)
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  by_cases hsmall : (N : ℝ) ≤ K₀ ^ 2
  · have hlog_le : Real.log (N : ℝ) ≤ Real.log (K₀ ^ 2) := Real.log_le_log hN_pos hsmall
    have hrpow_le : (Real.log (N : ℝ)) ^ ε ≤ (Real.log (K₀ ^ 2)) ^ ε :=
      Real.rpow_le_rpow hlogN_pos.le hlog_le hε_pos.le
    have hexp_le_C' : Real.exp (c * (Real.log (N : ℝ)) ^ ε) ≤ C' :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrpow_le hc_pos.le)).trans
        (le_max_right _ _)
    have hcancel : Real.exp (c * (Real.log (N : ℝ)) ^ ε) *
        Real.exp (-c * (Real.log (N : ℝ)) ^ ε) = 1 := by
      rw [← Real.exp_add]
      have hz : c * (Real.log (N : ℝ)) ^ ε + -c * (Real.log (N : ℝ)) ^ ε = 0 := by ring
      rw [hz, Real.exp_zero]
    have h1_le : 1 ≤ C' * Real.exp (-c * (Real.log (N : ℝ)) ^ ε) := by
      have hmul := mul_le_mul_of_nonneg_right hexp_le_C'
        (Real.exp_pos (-c * (Real.log (N : ℝ)) ^ ε)).le
      linarith only [hmul, hcancel]
    calc
      (A.card : ℝ) ≤ (N : ℝ) := hA_le_N
      _ = (N : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N : ℝ) * (C' * Real.exp (-c * (Real.log (N : ℝ)) ^ ε)) :=
        mul_le_mul_of_nonneg_left h1_le hN_pos.le
      _ = C' * (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ)) ^ ε) := by ring
  · have hbig : K₀ ^ 2 < (N : ℝ) := lt_of_not_ge hsmall
    have hbound := iterated_density_bound hC₀ hC hN₀ (le_max_left _ _) (le_max_right _ _)
      (le_max_left _ _) (le_max_right _ _) hinc hcut N hN A hA hfree hA_pos_nat
    have hA_exp := stretched_exp_of_iterated hK₀_ge_4 hCtot_pos hA_pos hA_le_N hbig hbound
    exact hA_exp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC'_ge_2 hN_pos.le) (Real.exp_pos _).le)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R1
