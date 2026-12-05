import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R2.H2.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R2.H2
-- Credit: @scott-cmd11

/-!
# Large-scale averaging and density-regime split for parallel-triple suppression

In `R2.H2`, we unconditionally eliminate:
1. All scales `n < 2000000` (using `2^m ≤ n` at every crossing and `d = 1`),
   which removes `max 1` from the shift bound `Q = n / 1000000` in both leaves.
2. Every 4-AP-free set within a factor of four of the `common_shift` averaging
   threshold (`Q + ∑_{i=1}^4 |T_i|^2 ≤ 4 * Q * n * (1 / 2^m)^(1 + δ)`).

The remaining large-scale, short-triple-rich regime is split at the `n^(2/3)`
density threshold into `H1` (`n^2 ≤ 4 * |A|^3`) and `H2` (`4 * |A|^3 < n^2`),
and `main` merges independent exponents `δ₁, δ₂` via `δ = min δ₁ δ₂`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1

open Erdos142 Finset

/-- High-density (`n^2 ≤ 4 * |A|^3`) large-scale parallel-triple suppression above
four times the averaging threshold. -/
def H1 : Prop :=
  ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧ ∀ m n : ℕ, 2000000 ≤ n →
    2 ^ m * r 3 n = n → (∀ j, 0 < j → j < n → j < 2 ^ m * r 3 j) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → (A : Set ℕ).IsAPOfLengthFree 4 →
      n ^ 2 ≤ 4 * A.card ^ 3 →
      4 * ((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)) <
        ((n / 1000000 + ∑ i ∈ Icc 1 4,
          ((A.filter fun x => x + i ∈ A ∧ x + 2 * i ∈ A).card) ^ 2 : ℕ) : ℝ) →
      ∃ d : ℕ, 0 < d ∧ d ≤ n / 1000000 ∧
        ∀ s : ℕ, 0 < s → s ≤ 4 →
        (1 + ((A.filter fun x => x + s ∈ A ∧ x + 2 * s ∈ A ∧ x + d ∈ A ∧
          x + d + s ∈ A ∧ x + d + 2 * s ∈ A).card : ℝ)) ≤ D * n * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)

/-- Intermediate-density (`4 * |A|^3 < n^2`) large-scale parallel-triple suppression above
four times the averaging threshold. -/
def H2 : Prop :=
  ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧ ∀ m n : ℕ, 2000000 ≤ n →
    2 ^ m * r 3 n = n → (∀ j, 0 < j → j < n → j < 2 ^ m * r 3 j) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → (A : Set ℕ).IsAPOfLengthFree 4 →
      4 * A.card ^ 3 < n ^ 2 →
      4 * ((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)) <
        ((n / 1000000 + ∑ i ∈ Icc 1 4,
          ((A.filter fun x => x + i ∈ A ∧ x + 2 * i ∈ A).card) ^ 2 : ℕ) : ℝ) →
      ∃ d : ℕ, 0 < d ∧ d ≤ n / 1000000 ∧
        ∀ s : ℕ, 0 < s → s ≤ 4 →
        (1 + ((A.filter fun x => x + s ∈ A ∧ x + 2 * s ∈ A ∧ x + d ∈ A ∧
          x + d + s ∈ A ∧ x + d + 2 * s ∈ A).card : ℝ)) ≤ D * n * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)

/-- At any positive crossing `2^m * r_3(n) = n`, we have `2^m ≤ n`. -/
lemma two_pow_le_of_crossing {m n : ℕ} (hn : 0 < n) (hcross : 2 ^ m * r 3 n = n) :
    2 ^ m ≤ n := by
  have hr : 0 < r 3 n := by
    by_contra! h
    have hz : r 3 n = 0 := by omega
    rw [hz, mul_zero] at hcross
    omega
  calc 2 ^ m = 2 ^ m * 1 := (mul_one _).symm
    _ ≤ 2 ^ m * r 3 n := Nat.mul_le_mul_left _ hr
    _ = n := hcross

/-- Monotonicity of `(1 / 2^m)^(1 + δ)` in the exponent `δ`. -/
lemma dyadic_rpow_antitone {m : ℕ} {δ δ' : ℝ} (hδ : δ ≤ δ') :
    ((1 : ℝ) / 2 ^ m) ^ (1 + δ') ≤ ((1 : ℝ) / 2 ^ m) ^ (1 + δ) := by
  apply Real.rpow_le_rpow_of_exponent_ge (by positivity)
  · exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  · linarith

/-- Every scale `n < 2000000` is closed unconditionally by `d = 1` with constant
`2 * 2000000^(1 + δ)`. -/
lemma small_n_closure {m n : ℕ} {δ D : ℝ} (hn : 0 < n) (hsmall : n < 2000000)
    (hcross : 2 ^ m * r 3 n = n) (hδ : 0 < δ)
    (hD : 2 * (2000000 : ℝ) ^ (1 + δ) ≤ D)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n) :
    ∃ d : ℕ, 0 < d ∧ d ≤ max 1 (n / 1000000) ∧
      ∀ s : ℕ, 0 < s → s ≤ 4 →
      (1 + ((A.filter fun x => x + s ∈ A ∧ x + 2 * s ∈ A ∧ x + d ∈ A ∧
        x + d + s ∈ A ∧ x + d + 2 * s ∈ A).card : ℝ)) ≤ D * n * ((1 : ℝ) / 2 ^ m) ^ (1 + δ) := by
  refine ⟨1, by decide, le_max_left _ _, ?_⟩
  intro s _ _
  have h2m : (2 : ℝ) ^ m ≤ 2000000 := by
    have := (two_pow_le_of_crossing hn hcross).trans hsmall.le
    exact_mod_cast this
  have hbase : (1 : ℝ) / 2000000 ≤ (1 : ℝ) / 2 ^ m :=
    one_div_le_one_div_of_le (by positivity) h2m
  have hpow : ((1 : ℝ) / 2000000) ^ (1 + δ) ≤ ((1 : ℝ) / 2 ^ m) ^ (1 + δ) :=
    Real.rpow_le_rpow (by positivity) hbase (by linarith)
  have hcard : ((A.filter fun x => x + s ∈ A ∧ x + 2 * s ∈ A ∧ x + 1 ∈ A ∧
      x + 1 + s ∈ A ∧ x + 1 + 2 * s ∈ A).card : ℝ) ≤ (n : ℝ) := by
    have h1 : (A.filter fun x => x + s ∈ A ∧ x + 2 * s ∈ A ∧ x + 1 ∈ A ∧
        x + 1 + s ∈ A ∧ x + 1 + 2 * s ∈ A).card ≤ A.card := card_filter_le _ _
    have h2 : A.card ≤ n := by simpa using card_le_card hA
    exact_mod_cast h1.trans h2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcancel : (2000000 : ℝ) ^ (1 + δ) * ((1 : ℝ) / 2000000) ^ (1 + δ) = 1 := by
    rw [one_div, Real.inv_rpow (by positivity)]
    have hpos : (2000000 : ℝ) ^ (1 + δ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    exact mul_inv_cancel₀ hpos
  calc (1 + ((A.filter fun x => x + s ∈ A ∧ x + 2 * s ∈ A ∧ x + 1 ∈ A ∧
          x + 1 + s ∈ A ∧ x + 1 + 2 * s ∈ A).card : ℝ))
      ≤ 2 * (n : ℝ) := by linarith
    _ = 2 * (2000000 : ℝ) ^ (1 + δ) * (n : ℝ) * ((1 : ℝ) / 2000000) ^ (1 + δ) := by
        calc 2 * (n : ℝ) = 2 * (n : ℝ) * 1 := by ring
          _ = 2 * (n : ℝ) * ((2000000 : ℝ) ^ (1 + δ) * ((1 : ℝ) / 2000000) ^ (1 + δ)) := by
              rw [hcancel]
          _ = 2 * (2000000 : ℝ) ^ (1 + δ) * (n : ℝ) * ((1 : ℝ) / 2000000) ^ (1 + δ) := by ring
    _ ≤ D * (n : ℝ) * ((1 : ℝ) / 2000000) ^ (1 + δ) := by
        gcongr
    _ ≤ D * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ) := by
        have hD0 : 0 ≤ D := le_trans (by positivity) hD
        gcongr

/-- Whenever `Q + ∑_{i=1}^4 |T_i|^2 ≤ D * Q * n * (1/2^m)^(1+δ)`, the parent averaging
theorem `common_shift` produces a valid shift `d ∈ [1, Q]` directly. -/
lemma averaging_closure {m n Q : ℕ} {δ D : ℝ} (hQ : 0 < Q) (A : Finset ℕ)
    (havg : ((Q + ∑ i ∈ Icc 1 4,
        ((A.filter fun x => x + i ∈ A ∧ x + 2 * i ∈ A).card) ^ 2 : ℕ) : ℝ)
      ≤ D * (Q : ℝ) * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ Q ∧
      ∀ s : ℕ, 0 < s → s ≤ 4 →
      (1 + ((A.filter fun x => x + s ∈ A ∧ x + 2 * s ∈ A ∧ x + d ∈ A ∧
        x + d + s ∈ A ∧ x + d + 2 * s ∈ A).card : ℝ)) ≤ D * n * ((1 : ℝ) / 2 ^ m) ^ (1 + δ) := by
  obtain ⟨d, hd1, hd2, hshift⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2.common_shift A Q hQ
  refine ⟨d, hd1, hd2, ?_⟩
  intro s hs1 hs2
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hcast : (Q : ℝ) * (1 + ((A.filter fun x => x + s ∈ A ∧ x + 2 * s ∈ A ∧ x + d ∈ A ∧
      x + d + s ∈ A ∧ x + d + 2 * s ∈ A).card : ℝ)) ≤
      ((Q + ∑ i ∈ Icc 1 4,
        ((A.filter fun x => x + i ∈ A ∧ x + 2 * i ∈ A).card) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hshift s hs1 hs2
  have hmul : (Q : ℝ) * (1 + ((A.filter fun x => x + s ∈ A ∧ x + 2 * s ∈ A ∧ x + d ∈ A ∧
      x + d + s ∈ A ∧ x + d + 2 * s ∈ A).card : ℝ)) ≤
      (Q : ℝ) * (D * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)) := by
    calc _ ≤ _ := hcast.trans havg
      _ = (Q : ℝ) * (D * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)) := by ring
  exact le_of_mul_le_mul_left hmul hQr

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2.H2 := by
  rintro ⟨δ₁, D₁, hδ₁, hD₁, h1⟩ ⟨δ₂, D₂, hδ₂, hD₂, h2⟩
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hδle1 : δ ≤ δ₁ := min_le_left _ _
  have hδle2 : δ ≤ δ₂ := min_le_right _ _
  let D := max (max D₁ D₂) (max 4 (2 * (2000000 : ℝ) ^ (1 + δ)))
  have hD1 : D₁ ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hD2 : D₂ ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
  have hD4 : 4 ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
  have hDsm : 2 * (2000000 : ℝ) ^ (1 + δ) ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨δ, D, hδ, le_trans hD₁ hD1, ?_⟩
  intro m n hn hcross hfirst A hA hfree _
  by_cases hsmall : n < 2000000
  · exact small_n_closure hn hsmall hcross hδ hDsm hA
  · have hbig : 2000000 ≤ n := le_of_not_gt hsmall
    have hQeq : max 1 (n / 1000000) = n / 1000000 := max_eq_right (by omega)
    have hQpos : 0 < n / 1000000 := by omega
    rw [hQeq]
    by_cases havg : ((n / 1000000 + ∑ i ∈ Icc 1 4,
        ((A.filter fun x => x + i ∈ A ∧ x + 2 * i ∈ A).card) ^ 2 : ℕ) : ℝ) ≤
        4 * ((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ))
    · refine averaging_closure hQpos A (havg.trans ?_)
      have hfac : 0 ≤ ((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)) := by
        positivity
      calc 4 * ((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ))
          = 4 * (((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ))) := by ring
        _ ≤ D * (((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ))) :=
            mul_le_mul_of_nonneg_right hD4 hfac
        _ = D * ((n / 1000000 : ℕ) : ℝ) * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ) := by ring
    · have hrich : 4 * ((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)) <
          ((n / 1000000 + ∑ i ∈ Icc 1 4,
            ((A.filter fun x => x + i ∈ A ∧ x + 2 * i ∈ A).card) ^ 2 : ℕ) : ℝ) :=
        lt_of_not_ge havg
      by_cases hdens : n ^ 2 ≤ 4 * A.card ^ 3
      · have hpow1 := dyadic_rpow_antitone (m := m) hδle1
        have hrich1 : 4 * ((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ₁)) <
            ((n / 1000000 + ∑ i ∈ Icc 1 4,
              ((A.filter fun x => x + i ∈ A ∧ x + 2 * i ∈ A).card) ^ 2 : ℕ) : ℝ) := by
          calc 4 * ((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ₁))
              ≤ 4 * ((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)) := by
                gcongr
            _ < _ := hrich
        obtain ⟨d, hd1, hd2, hbd⟩ := h1 m n hbig hcross hfirst A hA hfree hdens hrich1
        refine ⟨d, hd1, hd2, fun s hs1 hs2 => (hbd s hs1 hs2).trans ?_⟩
        have hD1_nonneg : 0 ≤ D₁ := by linarith
        calc D₁ * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ₁)
            ≤ D₁ * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ) := by gcongr
          _ ≤ D * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ) := by gcongr
      · have hpow2 := dyadic_rpow_antitone (m := m) hδle2
        have hrich2 : 4 * ((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ₂)) <
            ((n / 1000000 + ∑ i ∈ Icc 1 4,
              ((A.filter fun x => x + i ∈ A ∧ x + 2 * i ∈ A).card) ^ 2 : ℕ) : ℝ) := by
          calc 4 * ((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ₂))
              ≤ 4 * ((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)) := by
                gcongr
            _ < _ := hrich
        obtain ⟨d, hd1, hd2, hbd⟩ := h2 m n hbig hcross hfirst A hA hfree (lt_of_not_ge hdens) hrich2
        refine ⟨d, hd1, hd2, fun s hs1 hs2 => (hbd s hs1 hs2).trans ?_⟩
        have hD2_nonneg : 0 ≤ D₂ := by linarith
        calc D₂ * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ₂)
            ≤ D₂ * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ) := by gcongr
          _ ≤ D * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ) := by gcongr

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1
