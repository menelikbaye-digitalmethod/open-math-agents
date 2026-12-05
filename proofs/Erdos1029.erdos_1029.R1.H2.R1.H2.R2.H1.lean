import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R2
import Mathlib

-- Step Erdos1029.erdos_1029.R1.H2.R1.H2.R2.H1: a weighted Markov inequality for families of k-sets.
-- Exchanging the order of summation, the sum over k-sets S of the weight of the outcomes w with S in
-- B w equals the sum over outcomes of their weight times |B w|, because every member of B w is a
-- k-set. Outcomes with |B w| > m contribute at least (m + 1) times their weight, so their total
-- weight is below the total weight, and p = (bad weight) / (total weight) works.

namespace OMAStepE1029Markov

open Finset

theorem markov (N k m M : ℕ) (w : Fin M → ℝ) (B : Fin M → Finset (Finset (Fin N)))
    (hw : ∀ ω, 0 ≤ w ω) (hW : 0 < ∑ ω, w ω) (hB : ∀ ω, ∀ S ∈ B ω, S.card = k)
    (hsum : (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
       ∑ ω ∈ Finset.univ.filter (fun ω => S ∈ B ω), w ω) <
      ((m + 1 : ℕ) : ℝ) * (∑ ω, w ω)) :
    ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧
      (∑ ω ∈ Finset.univ.filter (fun ω => m < (B ω).card), w ω) ≤ p * (∑ ω, w ω) := by
  have hdc : (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
       ∑ ω ∈ Finset.univ.filter (fun ω => S ∈ B ω), w ω) =
      ∑ ω, w ω * ((B ω).card : ℝ) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hfil : ((Finset.univ : Finset (Fin N)).powersetCard k).filter (fun S => S ∈ B ω) =
        B ω := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · exact fun h => h.2
      · intro hS
        exact ⟨⟨Finset.subset_univ _, hB ω S hS⟩, hS⟩
    rw [← Finset.sum_filter, hfil, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hbad : ((m + 1 : ℕ) : ℝ) * (∑ ω ∈ Finset.univ.filter (fun ω => m < (B ω).card), w ω) ≤
      ∑ ω, w ω * ((B ω).card : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ ω ∈ Finset.univ.filter (fun ω => m < (B ω).card), ((m + 1 : ℕ) : ℝ) * w ω
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω => m < (B ω).card), w ω * ((B ω).card : ℝ) := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have hm : m + 1 ≤ (B ω).card := (Finset.mem_filter.mp hω).2
          have hm' : ((m + 1 : ℕ) : ℝ) ≤ ((B ω).card : ℝ) := by exact_mod_cast hm
          nlinarith [hw ω]
      _ ≤ ∑ ω, w ω * ((B ω).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun ω _ _ => mul_nonneg (hw ω) (Nat.cast_nonneg _))
  have h2 : ∑ ω, w ω * ((B ω).card : ℝ) < ((m + 1 : ℕ) : ℝ) * (∑ ω, w ω) := by
    rw [← hdc]
    exact hsum
  have hm0 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlt : (∑ ω ∈ Finset.univ.filter (fun ω => m < (B ω).card), w ω) < ∑ ω, w ω :=
    lt_of_mul_lt_mul_left (hbad.trans_lt h2) hm0
  refine ⟨(∑ ω ∈ Finset.univ.filter (fun ω => m < (B ω).card), w ω) / ∑ ω, w ω,
    div_nonneg (Finset.sum_nonneg fun ω _ => hw ω) hW.le, (div_lt_one hW).mpr hlt, ?_⟩
  exact (div_mul_cancel₀ _ hW.ne').symm.le

end OMAStepE1029Markov

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R2.H1 :=
  fun N k m M w B hw hW hB hsum => OMAStepE1029Markov.markov N k m M w B hw hW hB hsum
