import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H2.R1.H2.R4 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H2.R1.H2
-- Credit: @drdedge

/-! Ternary subadditive covering and inductive sparse `(k - 1)`-AP alteration bridge for `r k N` (`k ≥ 6`). -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H2_R4

open Erdos142 Real

private theorem r_le_length (k N : ℕ) : Erdos142.r k N ≤ N := by
  apply csSup_le'
  rintro _ ⟨S, hS, _, rfl⟩
  simpa [Nat.card_Icc] using Finset.card_le_card hS

private theorem exists_extremal_apFree (k N : ℕ) (hk : 2 ≤ k) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = Erdos142.r k N := by
  let T : Set ℕ :=
    {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hne : T.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
    intro t ht hAP
    have hEmpty : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hkpos : (0 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (by omega : 0 < k)
    exact (Set.not_isAPOfLength_empty hkpos (hEmpty ▸ hAP)).elim
  have hbdd : BddAbove T := by
    refine ⟨N, ?_⟩
    rintro m ⟨S, hS, _, rfl⟩
    have hcard : S.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hS
    simpa [Nat.card_Icc] using hcard
  have hmem : sSup T ∈ T := Nat.sSup_mem hne hbdd
  rcases hmem with ⟨S, hS, hf, hcard⟩
  exact ⟨S, hS, hf, hcard⟩

def H1 : Prop :=
  ∀ (k N M : ℕ), 2 ≤ k → 1 ≤ M → N ≤ 3 * M → Erdos142.r k N ≤ 3 * Erdos142.r k M

def H2 : Prop :=
  ∀ (k M : ℕ) (S : Finset ℕ), 3 ≤ k → S ⊆ Finset.Icc 1 M →
    2 * ((Finset.range (M + 1) ×ˢ Finset.Icc 1 M).filter
      (fun p => ∀ i : ℕ, i < k - 1 → p.1 + i * p.2 ∈ S)).card ≤ S.card →
    S.card ≤ 2 * Erdos142.r (k - 1) M

def H3 : Prop :=
  (∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ m : ℕ, 2 ≤ m →
    (Erdos142.r 5 (3 ^ m) : ℝ) ≤ C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)) ∧
  (∀ k : ℕ, 6 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ (m : ℕ) (S : Finset ℕ), 2 ≤ m → S ⊆ Finset.Icc 1 (3 ^ m) →
      (S : Set ℕ).IsAPOfLengthFree k →
      S.card < 2 * ((Finset.range (3 ^ m + 1) ×ˢ Finset.Icc 1 (3 ^ m)).filter
        (fun p => ∀ i : ℕ, i < k - 1 → p.1 + i * p.2 ∈ S)).card →
      (S.card : ℝ) ≤ C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε))

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1.H2 := by
  intro h1 h2 h3 k hk6
  have hind : ∀ n : ℕ, 5 ≤ n →
      ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
        ∀ m : ℕ, 2 ≤ m → (Erdos142.r n (3 ^ m) : ℝ) ≤ C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by
    intro n hn5
    induction n, hn5 using Nat.le_induction with
    | base => exact h3.1
    | succ n hn5 ih =>
      rcases ih with ⟨C₁, c₁, ε₁, hC₁, hc₁, hε₁, hbound1⟩
      rcases h3.2 (n + 1) (by omega) with ⟨C₂, c₂, ε₂, hC₂, hc₂, hε₂, hbound2⟩
      let C : ℝ := max (2 * C₁) C₂
      let c : ℝ := min c₁ c₂
      let ε : ℝ := min ε₁ ε₂
      have hC_pos : 0 < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hc_pos : 0 < c := lt_min hc₁ hc₂
      have hε_pos : 0 < ε := lt_min hε₁ hε₂
      refine ⟨C, c, ε, hC_pos, hc_pos, hε_pos, ?_⟩
      intro m hm
      obtain ⟨S, hS, hfree, hcard⟩ := exists_extremal_apFree (n + 1) (3 ^ m) (by omega)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have hmε : 0 ≤ (m : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg m) ε
      have hmε1 : (m : ℝ) ^ ε ≤ (m : ℝ) ^ ε₁ :=
        Real.rpow_le_rpow_of_exponent_le hm1 (min_le_left _ _)
      have hmε2 : (m : ℝ) ^ ε ≤ (m : ℝ) ^ ε₂ :=
        Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)
      have hexp1 : Real.exp (-c₁ * (m : ℝ) ^ ε₁) ≤ Real.exp (-c * (m : ℝ) ^ ε) := by
        apply Real.exp_le_exp.mpr
        have hcm : c * (m : ℝ) ^ ε ≤ c₁ * (m : ℝ) ^ ε₁ :=
          mul_le_mul (min_le_left _ _) hmε1 hmε hc₁.le
        linarith
      have hexp2 : Real.exp (-c₂ * (m : ℝ) ^ ε₂) ≤ Real.exp (-c * (m : ℝ) ^ ε) := by
        apply Real.exp_le_exp.mpr
        have hcm : c * (m : ℝ) ^ ε ≤ c₂ * (m : ℝ) ^ ε₂ :=
          mul_le_mul (min_le_right _ _) hmε2 hmε hc₂.le
        linarith
      have h3m_nonneg : (0 : ℝ) ≤ (3 : ℝ) ^ m := pow_nonneg (by norm_num) m
      by_cases hsparse :
          2 * ((Finset.range (3 ^ m + 1) ×ˢ Finset.Icc 1 (3 ^ m)).filter
            (fun p => ∀ i : ℕ, i < (n + 1) - 1 → p.1 + i * p.2 ∈ S)).card ≤ S.card
      · have hle_r := h2 (n + 1) (3 ^ m) S (by omega) hS hsparse
        rw [Nat.add_sub_cancel] at hle_r
        calc (Erdos142.r (n + 1) (3 ^ m) : ℝ)
            = (S.card : ℝ) := by exact_mod_cast hcard.symm
          _ ≤ 2 * (Erdos142.r n (3 ^ m) : ℝ) := by exact_mod_cast hle_r
          _ ≤ 2 * (C₁ * (3 : ℝ) ^ m * Real.exp (-c₁ * (m : ℝ) ^ ε₁)) :=
              mul_le_mul_of_nonneg_left (hbound1 m hm) (by norm_num)
          _ = (2 * C₁) * (3 : ℝ) ^ m * Real.exp (-c₁ * (m : ℝ) ^ ε₁) := by ring
          _ ≤ (C * (3 : ℝ) ^ m) * Real.exp (-c * (m : ℝ) ^ ε) := by
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_right (le_max_left _ _) h3m_nonneg
              · exact hexp1
              · exact (Real.exp_pos _).le
              · exact mul_nonneg hC_pos.le h3m_nonneg
      · push Not at hsparse
        have hrich := hbound2 m S hm hS hfree hsparse
        calc (Erdos142.r (n + 1) (3 ^ m) : ℝ)
            = (S.card : ℝ) := by exact_mod_cast hcard.symm
          _ ≤ C₂ * (3 : ℝ) ^ m * Real.exp (-c₂ * (m : ℝ) ^ ε₂) := hrich
          _ ≤ (C * (3 : ℝ) ^ m) * Real.exp (-c * (m : ℝ) ^ ε) := by
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_right (le_max_right _ _) h3m_nonneg
              · exact hexp2
              · exact (Real.exp_pos _).le
              · exact mul_nonneg hC_pos.le h3m_nonneg
  rcases hind k (by omega) with ⟨C₀, c₀, ε, hC₀, hc₀, hε, htern⟩
  let c' : ℝ := c₀ / (4 : ℝ) ^ ε
  have h4ε_pos : (0 : ℝ) < (4 : ℝ) ^ ε := Real.rpow_pos_of_pos (by norm_num) ε
  have hc' : 0 < c' := div_pos hc₀ h4ε_pos
  let C' : ℝ := max (3 * C₀) (Real.exp (c' * Real.log 8 ^ ε))
  have hC' : 0 < C' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨C', c', ε, hC', hc', hε, ?_⟩
  intro N hN2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_le_NR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg h1_le_NR
  by_cases hN9 : 9 ≤ N
  · let m : ℕ := Nat.log 3 N
    have hm2 : 2 ≤ m := Nat.le_log_of_pow_le (by norm_num : 1 < 3) (by omega : 3 ^ 2 ≤ N)
    have h3m_le_N : 3 ^ m ≤ N := Nat.pow_log_le_self 3 (by omega)
    have hN_lt_pow : N < 3 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) N
    have hN_le_3pow : N ≤ 3 * 3 ^ m := by
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
      omega
    have h1_le_3m : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
    have hcov : Erdos142.r k N ≤ 3 * Erdos142.r k (3 ^ m) :=
      h1 k N (3 ^ m) (by omega) h1_le_3m hN_le_3pow
    have hN_le_3_2m : N ≤ 3 ^ (2 * m) := by
      have hm_le : m + 1 ≤ 2 * m := by omega
      exact (Nat.le_of_lt hN_lt_pow).trans (Nat.pow_le_pow_right (by norm_num) hm_le)
    have hlog3_le : Real.log 3 ≤ 2 := by
      have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by
        have h1 := Real.exp_one_gt_d9
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) hexp2
    have hlogN_le : Real.log (N : ℝ) ≤ 4 * (m : ℝ) := by
      have hNr : (N : ℝ) ≤ (3 : ℝ) ^ (2 * m) := by exact_mod_cast hN_le_3_2m
      have hl := Real.log_le_log hN_pos hNr
      rw [Real.log_pow] at hl
      push_cast at hl
      nlinarith
    have hdiv_le : Real.log (N : ℝ) / 4 ≤ (m : ℝ) := by linarith
    have hrpow : (Real.log (N : ℝ) / 4) ^ ε ≤ (m : ℝ) ^ ε :=
      Real.rpow_le_rpow (div_nonneg hlogN_nonneg (by norm_num)) hdiv_le hε.le
    rw [Real.div_rpow hlogN_nonneg (by norm_num) ε] at hrpow
    have hexp_le : Real.exp (-c₀ * (m : ℝ) ^ ε) ≤ Real.exp (-c' * Real.log (N : ℝ) ^ ε) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hrpow hc₀.le
      have heq : c₀ * (Real.log (N : ℝ) ^ ε / (4 : ℝ) ^ ε) = c' * Real.log (N : ℝ) ^ ε := by
        dsimp [c']; ring
      linarith
    have h3mR_le : (3 : ℝ) ^ m ≤ (N : ℝ) := by exact_mod_cast h3m_le_N
    have h3m_nonneg : (0 : ℝ) ≤ (3 : ℝ) ^ m := pow_nonneg (by norm_num) m
    calc (Erdos142.r k N : ℝ)
        ≤ 3 * (Erdos142.r k (3 ^ m) : ℝ) := by exact_mod_cast hcov
      _ ≤ 3 * (C₀ * (3 : ℝ) ^ m * Real.exp (-c₀ * (m : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_left (htern m hm2) (by norm_num)
      _ = (3 * C₀) * ((3 : ℝ) ^ m * Real.exp (-c₀ * (m : ℝ) ^ ε)) := by ring
      _ ≤ C' * ((N : ℝ) * Real.exp (-c' * Real.log (N : ℝ) ^ ε)) := by
          apply mul_le_mul (le_max_left _ _)
          · exact mul_le_mul h3mR_le hexp_le (Real.exp_pos _).le hN_pos.le
          · exact mul_nonneg h3m_nonneg (Real.exp_pos _).le
          · exact hC'.le
      _ = C' * (N : ℝ) * Real.exp (-c' * Real.log (N : ℝ) ^ ε) := by ring
  · have hN8 : N ≤ 8 := by omega
    have hr_le_N : (Erdos142.r k N : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (r_le_length k N)
    have hlog_le8 : Real.log (N : ℝ) ≤ Real.log 8 :=
      Real.log_le_log hN_pos (by exact_mod_cast hN8)
    have hrpow8 : Real.log (N : ℝ) ^ ε ≤ Real.log 8 ^ ε :=
      Real.rpow_le_rpow hlogN_nonneg hlog_le8 hε.le
    have hexp_C' : Real.exp (c' * Real.log (N : ℝ) ^ ε) ≤ C' :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrpow8 hc'.le)).trans (le_max_right _ _)
    calc (Erdos142.r k N : ℝ)
        ≤ (N : ℝ) := hr_le_N
      _ = (Real.exp (c' * Real.log (N : ℝ) ^ ε) * Real.exp (-c' * Real.log (N : ℝ) ^ ε)) * (N : ℝ) := by
          rw [← Real.exp_add, show c' * Real.log (N : ℝ) ^ ε + -c' * Real.log (N : ℝ) ^ ε = 0 by ring,
            Real.exp_zero, one_mul]
      _ ≤ (C' * Real.exp (-c' * Real.log (N : ℝ) ^ ε)) * (N : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hN_pos.le
          exact mul_le_mul_of_nonneg_right hexp_C' (Real.exp_pos _).le
      _ = C' * (N : ℝ) * Real.exp (-c' * Real.log (N : ℝ) ^ ε) := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H2_R4
