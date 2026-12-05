import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H1_R1
import Mathlib
namespace OMAProof84709H1
open EuclideanGeometry
open scoped Classical
lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

theorem main : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H1_R1.H1 := by
  intro η hη U Q f hQ h4 hf
  have fibbd : ∀ a ∈ U, (Q.filter (fun q => f q = a)).card ≤ U.card := by
    intro a ha
    have ex : ∀ q ∈ Q.filter (fun q => f q = a),
        ∃ a', a' ∈ U ∧ a' ≠ a ∧ q 1 = a' 0 * q 0 - a' 1 := by
      intro q hq
      obtain ⟨hqQ, hfa⟩ := Finset.mem_filter.mp hq
      have hl := (hf q hqQ).2
      rw [hfa] at hl
      have hmem : a ∈ U.filter (fun a' => q 1 = a' 0 * q 0 - a' 1) :=
        Finset.mem_filter.mpr ⟨ha, hl⟩
      have hpos : 0 < ((U.filter (fun a' => q 1 = a' 0 * q 0 - a' 1)).erase a).card := by
        rw [Finset.card_erase_of_mem hmem, h4 q hqQ]; norm_num
      obtain ⟨a', ha'⟩ := Finset.card_pos.mp hpos
      have h1 := Finset.mem_erase.mp ha'
      have h2 := Finset.mem_filter.mp h1.2
      exact ⟨a', h2.1, h1.1, h2.2⟩
    choose! g hgU hgne hgl using ex
    apply Finset.card_le_card_of_injOn g (fun q hq => hgU q hq)
    intro q hq q' hq' he
    have hq2 := Finset.mem_coe.mp hq
    have hq2' := Finset.mem_coe.mp hq'
    obtain ⟨hqQ, hfa⟩ := Finset.mem_filter.mp hq2
    obtain ⟨hqQ', hfa'⟩ := Finset.mem_filter.mp hq2'
    have la := (hf q hqQ).2
    rw [hfa] at la
    have la' := (hf q' hqQ').2
    rw [hfa'] at la'
    have lb := hgl q hq2
    have lb' := hgl q' hq2'
    rw [← he] at lb'
    have hne := hgne q hq2
    by_cases h0 : a 0 = g q 0
    · exfalso
      apply hne
      apply r2_ext h0.symm
      rw [← h0] at lb
      linarith
    · have h1 : (a 0 - g q 0) * q 0 = (a 0 - g q 0) * q' 0 := by
        linear_combination lb - la - lb' + la'
      have e0 : q 0 = q' 0 := mul_left_cancel₀ (sub_ne_zero.mpr h0) h1
      apply r2_ext e0
      rw [la, la', e0]
  refine ⟨U.filter (fun a => η / 2 * U.card ≤ ((Q.filter (fun q => f q = a)).card : ℝ)),
    Finset.filter_subset _ _, ?_, fun a ha => (Finset.mem_filter.mp ha).2⟩
  have hsum : (Q.card : ℝ) = ∑ a ∈ U, ((Q.filter (fun q => f q = a)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (fun q hq => (hf q hq).1)
  have hsplit := Finset.sum_filter_add_sum_filter_not U
    (fun a => η / 2 * U.card ≤ ((Q.filter (fun q => f q = a)).card : ℝ))
    (fun a => ((Q.filter (fun q => f q = a)).card : ℝ))
  have h1 : ∑ a ∈ U.filter (fun a => η / 2 * U.card ≤ ((Q.filter (fun q => f q = a)).card : ℝ)),
      ((Q.filter (fun q => f q = a)).card : ℝ) ≤
      ((U.filter (fun a => η / 2 * U.card ≤ ((Q.filter (fun q => f q = a)).card : ℝ))).card : ℝ) * U.card := by
    calc _ ≤ ∑ _a ∈ U.filter (fun a => η / 2 * U.card ≤ ((Q.filter (fun q => f q = a)).card : ℝ)),
          (U.card : ℝ) :=
          Finset.sum_le_sum (fun a ha => by exact_mod_cast fibbd a (Finset.mem_filter.mp ha).1)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ a ∈ U.filter (fun a => ¬ η / 2 * U.card ≤ ((Q.filter (fun q => f q = a)).card : ℝ)),
      ((Q.filter (fun q => f q = a)).card : ℝ) ≤
      ((U.filter (fun a => ¬ η / 2 * U.card ≤ ((Q.filter (fun q => f q = a)).card : ℝ))).card : ℝ) *
        (η / 2 * U.card) := by
    calc _ ≤ ∑ _a ∈ U.filter (fun a => ¬ η / 2 * U.card ≤ ((Q.filter (fun q => f q = a)).card : ℝ)),
          (η / 2 * (U.card : ℝ)) :=
          Finset.sum_le_sum (fun a ha => le_of_lt (not_le.mp (Finset.mem_filter.mp ha).2))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : ((U.filter (fun a => ¬ η / 2 * U.card ≤ ((Q.filter (fun q => f q = a)).card : ℝ))).card : ℝ) ≤
      U.card := by exact_mod_cast Finset.card_filter_le _ _
  have h4' : ((U.filter (fun a => ¬ η / 2 * U.card ≤ ((Q.filter (fun q => f q = a)).card : ℝ))).card : ℝ) *
      (η / 2 * U.card) ≤ (U.card : ℝ) * (η / 2 * U.card) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  rcases Nat.eq_zero_or_pos U.card with hU | hU
  · rw [hU]; simp
  · have hU' : (0 : ℝ) < U.card := by exact_mod_cast hU
    have h5 : η / 2 * (U.card : ℝ) * U.card ≤
        ((U.filter (fun a => η / 2 * U.card ≤ ((Q.filter (fun q => f q = a)).card : ℝ))).card : ℝ) * U.card := by
      nlinarith
    exact le_of_mul_le_mul_right h5 hU'

end OMAProof84709H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H1_R1.H1 := OMAProof84709H1.main
