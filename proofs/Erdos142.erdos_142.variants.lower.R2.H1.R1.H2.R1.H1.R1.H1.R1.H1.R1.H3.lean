import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.Ext3
open Finset
open scoped BigOperators

theorem expect_fin (N : ℕ) (f : ℕ → ℝ) :
    (𝔼 i : Fin N, f i.val) = (∑ i ∈ range N, f i) / N := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => f i) N]

theorem half (N P : ℕ) (f : ℕ → ℝ) (hPN : P ≤ N) (h2 : N ≤ 2 * P) (hP : 0 < P)
    (hf : ∀ i < N, 0 ≤ f i) (a : ℝ) (ha : 0 ≤ a) (hm : 2 * a ≤ 𝔼 i : Fin N, f i.val) :
    ∃ off, off + P ≤ N ∧ a ≤ 𝔼 i : Fin P, f (off + i.val) := by
  have hN : 0 < N := lt_of_lt_of_le hP hPN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  rw [expect_fin, le_div_iff₀ hNr] at hm
  have hsplit : ∑ i ∈ range N, f i = ∑ i ∈ range P, f i + ∑ i ∈ Ico P N, f i := by
    simp only [range_eq_Ico]
    exact (Finset.sum_Ico_consecutive f (Nat.zero_le P) hPN).symm
  have hsecond : ∑ i ∈ Ico P N, f i ≤ ∑ i ∈ range P, f (N - P + i) := by
    have e : ∑ i ∈ range P, f (N - P + i) = ∑ i ∈ Ico (N - P) N, f i := by
      rw [Finset.sum_Ico_eq_sum_range]
      congr 1
      congr 1
      omega
    rw [e]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro i hi
      rw [mem_Ico] at hi ⊢
      omega
    · intro i hi _
      exact hf i (mem_Ico.mp hi).2
  have hPNr : (P : ℝ) ≤ N := by exact_mod_cast hPN
  by_cases h1 : a * P ≤ ∑ i ∈ range P, f i
  · refine ⟨0, by omega, ?_⟩
    rw [expect_fin P (fun i => f (0 + i)), le_div_iff₀ hPr]
    simpa using h1
  · refine ⟨N - P, by omega, ?_⟩
    rw [expect_fin P (fun i => f (N - P + i)), le_div_iff₀ hPr]
    push_neg at h1
    nlinarith

end OMA.Ext3

open Real Set in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro k hk patch rule x a b d hx ha hr N f _ hN hf hfree hmean
  have hapos : 0 < a := lt_of_lt_of_le (exp_pos _) ha
  have hexp : exp x * 2 ≤ exp ((2 + x) ^ 2) := by
    have h1 : exp x * 2 ≤ exp x * exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith [exp_pos x]
    rw [← exp_add] at h1
    exact h1.trans (exp_le_exp.mpr (by nlinarith))
  have hN16 : (2 : ℝ) ≤ N := by
    have : (2 : ℝ) ≤ exp x * 2 := by nlinarith [Real.add_one_le_exp x]
    linarith
  have hN2 : 2 ≤ N := by exact_mod_cast hN16
  obtain ⟨P, hPprime, hPlo, hPhi⟩ := Nat.exists_prime_lt_and_le_two_mul (N / 2) (by omega)
  have hPN : P ≤ N := by omega
  have h2P : N ≤ 2 * P := by omega
  obtain ⟨off, hoff, hmean'⟩ := OMA.Ext3.half N P f hPN h2P hPprime.pos
    (fun i hi => (hf i hi).1) a hapos.le hmean
  have h2Pr : (N : ℝ) ≤ 2 * P := by exact_mod_cast h2P
  have hxP : exp x ≤ P := by nlinarith
  obtain ⟨d', M, u, v, g, hpatch, hd', hv, hin, hM, hE⟩ := hr P (fun i => f (off + i)) hPprime hxP
    (fun i hi => hf (off + i) (by omega))
    (by
      rintro ⟨u, v, hv, h⟩
      exact hfree ⟨off + u, v, hv, fun j hj => ⟨by have := (h j hj).1; omega, by
        have := (h j hj).2
        rwa [add_assoc]⟩⟩)
    hmean'
  have hneg : exp (-(2 + x) ^ 2) ≤ exp (-x) / 2 := by
    rw [exp_neg, exp_neg, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← one_div, ← one_div,
      div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (exp_pos _) (exp_pos _)]
    nlinarith
  refine ⟨d', M, off + u, v, g, ?_, hd', hv, fun i hi => by have := hin i hi; omega, ?_, ?_⟩
  · obtain ⟨w, Pp, φ, L, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hpatch
    refine ⟨w, Pp, φ, L, h1, h2, h3, h4, h5, h6, h7.trans (exp_le_exp.mpr ?_), h8⟩
    nlinarith
  · refine le_trans ?_ hM
    have hNpos : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    calc exp (-(2 + x) ^ 2) * N ≤ exp (-x) / 2 * N := mul_le_mul_of_nonneg_right hneg hNpos
      _ ≤ exp (-x) * P := by nlinarith [exp_pos (-x)]
  · have hhalf : exp (-x) / 2 ≤ exp (-x) := half_le_self (exp_pos _).le
    refine le_trans (hneg.trans hhalf) ?_
    simpa only [add_assoc] using hE
