import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R3

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H2.R3.H2.R4 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H2.R3.H2
-- Credit: @drdedge

/-! Inductive sparse `(k - 1)`-AP alteration and base `r 4 (3 ^ m)` ternary dichotomy
for stretched-exponential bounds on `r k (3 ^ m)` (`k ≥ 5`). -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R3_H2_R4

open Erdos142 Real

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
  ∀ (k M : ℕ) (S : Finset ℕ), 3 ≤ k → S ⊆ Finset.Icc 1 M →
    2 * ((Finset.range (M + 1) ×ˢ Finset.Icc 1 M).filter
      (fun p => ∀ i : ℕ, i < k - 1 → p.1 + i * p.2 ∈ S)).card ≤ S.card →
    S.card ≤ 2 * Erdos142.r (k - 1) M

def H2 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ m : ℕ, 2 ≤ m → (Erdos142.r 4 (3 ^ m) : ℝ) ≤ C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ (m : ℕ) (S : Finset ℕ), 2 ≤ m → S ⊆ Finset.Icc 1 (3 ^ m) →
      (S : Set ℕ).IsAPOfLengthFree k →
      S.card < 2 * ((Finset.range (3 ^ m + 1) ×ˢ Finset.Icc 1 (3 ^ m)).filter
        (fun p => ∀ i : ℕ, i < k - 1 → p.1 + i * p.2 ∈ S)).card →
      (S.card : ℝ) ≤ C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R3.H2 := by
  intro h1 h2 h3 k hk5
  have hind : ∀ n : ℕ, 4 ≤ n →
      ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
        ∀ m : ℕ, 2 ≤ m → (Erdos142.r n (3 ^ m) : ℝ) ≤ C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by
    intro n hn4
    induction n, hn4 using Nat.le_induction with
    | base => exact h2
    | succ n hn4 ih =>
      rcases ih with ⟨C₁, c₁, ε₁, hC₁, hc₁, hε₁, hbound1⟩
      rcases h3 (n + 1) (by omega) with ⟨C₂, c₂, ε₂, hC₂, hc₂, hε₂, hbound2⟩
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
      · have hle_r := h1 (n + 1) (3 ^ m) S (by omega) hS hsparse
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
  exact hind k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R3_H2_R4
