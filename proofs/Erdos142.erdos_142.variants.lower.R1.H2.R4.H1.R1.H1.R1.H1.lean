import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H1_R1
import Mathlib

/-!
# Erdos142.erdos_142.variants.lower.R1.H2.R4.H1.R1.H1.R1.H1

Shortened from the previously accepted proof by removing declarations it does not use.
-/

namespace E142Cov

open Finset

section Cyclic

variable {N : ℕ} [NeZero N]

/-- Some translate `A + s` covers at least the share `|A| / N` of a set `U`. -/
lemma pigeon (A U : Finset (ZMod N)) :
    ∃ s : ZMod N, A.card * U.card ≤ N * (U.filter (fun x => x - s ∈ A)).card := by
  have hsum : ∑ s : ZMod N, (U.filter (fun x => x - s ∈ A)).card = A.card * U.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have h : ∀ x ∈ U, (∑ s : ZMod N, if x - s ∈ A then 1 else 0) = A.card := by
      intro x _
      rw [← Finset.card_filter]
      have e : (univ.filter (fun s : ZMod N => x - s ∈ A)) = A.image (fun a => x - a) := by
        ext s
        simp only [mem_filter, mem_univ, true_and, mem_image]
        constructor
        · intro h
          exact ⟨x - s, h, by ring⟩
        · rintro ⟨a, ha, rfl⟩
          simpa using ha
      rw [e, Finset.card_image_of_injective _ sub_right_injective]
    rw [Finset.sum_congr rfl h]
    simp [mul_comm]
  by_contra! h
  have h2 : ∑ s : ZMod N, N * (U.filter (fun x => x - s ∈ A)).card <
      ∑ _s : ZMod N, A.card * U.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun s _ => h s)
  rw [← Finset.mul_sum, hsum] at h2
  simp [ZMod.card] at h2

end Cyclic

/-- One translate: some `t` leaves at most the share `1 - |E| / p` of `U` outside `E - t`. -/
theorem pig : ∀ p : ℕ, 0 < p → ∀ E U : Finset (ZMod p), ∃ t : ZMod p,
    ((U.filter (fun x => x + t ∉ E)).card : ℝ) ≤
      (U.card : ℝ) * (1 - (E.card : ℝ) / p) := by
  intro p hp E U
  have : NeZero p := ⟨by omega⟩
  obtain ⟨s, hs⟩ := pigeon E U
  refine ⟨-s, ?_⟩
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hsplit := Finset.card_filter_add_card_filter_not (s := U) (fun x => x + -s ∈ E)
  have heq : U.filter (fun x => x + -s ∈ E) = U.filter (fun x => x - s ∈ E) := by
    refine Finset.filter_congr (fun x _ => ?_)
    rw [sub_eq_add_neg]
  rw [heq] at hsplit
  have hs' : (E.card : ℝ) * U.card ≤ p * ((U.filter (fun x => x - s ∈ E)).card : ℝ) := by
    exact_mod_cast hs
  have hsp : ((U.filter (fun x => x - s ∈ E)).card : ℝ) +
      ((U.filter (fun x => ¬ (x + -s ∈ E))).card : ℝ) = U.card := by exact_mod_cast hsplit
  have h3 : (p : ℝ) * (((U.filter (fun x => x - s ∈ E)).card : ℝ) +
      ((U.filter (fun x => ¬ (x + -s ∈ E))).card : ℝ)) = p * U.card := by rw [hsp]
  have e : (U.card : ℝ) * (1 - (E.card : ℝ) / p) = (p * U.card - E.card * U.card) / p := by
    field_simp
  rw [e, le_div_iff₀ hpr]
  nlinarith

end E142Cov

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H1_R1.H1 :=
  E142Cov.pig
