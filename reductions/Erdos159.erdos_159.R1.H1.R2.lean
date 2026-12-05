import OMAReductions.R_Erdos159_erdos_159_R1
import Mathlib

/-! An ordered pair of distinct vertices of an independent set has at most
one common neighbor in a four-cycle-free graph. Thus vertices contributing
at least n^ε such pairs already have the required power saving. The residual
asks for a bound only on vertices with fewer pairs in a suitable independent
set, inside the original degree-controlled triangle-free subset. -/
namespace OMA.R_Erdos159_erdos_159_R1_H1_R2

open Finset SimpleGraph
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)), ¬ (cycleGraph 4).IsContained G →
    ∀ I T : Finset (Fin m),
      (∑ v ∈ T, (I.filter (G.Adj v)).offDiag.card) ≤ I.offDiag.card

def H2 : Prop :=
  ∃ ε A : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)) (S : Finset (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∀ x ∈ S, S.card ≤ 16 * n * ((S.filter (G.Adj x)).card + 1) ∧
        (S.filter (G.Adj x)).card ≤ 2 * (n - 1)) →
      (∀ B ⊆ S, ¬ G.IsNClique 3 B) →
      ∃ I : Finset (Fin m), I ⊆ S ∧ G.IsIndepSet (I : Set (Fin m)) ∧ I.card ≤ n ∧
        ((S.filter fun v : Fin m =>
          ((I.filter (G.Adj v)).offDiag.card : ℝ) < (n : ℝ) ^ ε).card : ℝ) ≤
          A * (n : ℝ) ^ (2 - ε)

theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R1.H1 := by
  classical
  rintro budget ⟨ε, A, hε, hε1, hA, small⟩
  refine ⟨ε, A + 1, hε, hε1, by linarith, ?_⟩
  intro n m G S hn hC hRam hdeg htri
  obtain ⟨I, _, _, hI, hsmall⟩ := small n m G S hn hC hRam hdeg htri
  let score (v : Fin m) := (I.filter (G.Adj v)).offDiag.card
  let L := S.filter fun v : Fin m => (score v : ℝ) < (n : ℝ) ^ ε
  let T := S \ L
  change (L.card : ℝ) ≤ A * (n : ℝ) ^ (2 - ε) at hsmall
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have large (v : Fin m) (hv : v ∈ T) : (n : ℝ) ^ ε ≤ (score v : ℝ) := by
    apply le_of_not_gt
    intro h
    exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, h⟩)
  have hbudget : (∑ v ∈ T, score v) ≤ n ^ 2 := calc
    _ ≤ I.offDiag.card := budget m G hC I T
    _ ≤ I.card * I.card := by rw [offDiag_card]; apply Nat.sub_le
    _ ≤ n ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul hI hI
  have castBudget : (∑ v ∈ T, (score v : ℝ)) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast hbudget
  have hhigh : (T.card : ℝ) ≤ (n : ℝ) ^ (2 - ε) := by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hn' ε)).mp
    calc
      _ = ∑ _v ∈ T, (n : ℝ) ^ ε := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ T, (score v : ℝ) := sum_le_sum large
      _ ≤ (n : ℝ) ^ 2 := castBudget
      _ = (n : ℝ) ^ (2 - ε) * (n : ℝ) ^ ε := by
        rw [← Real.rpow_add hn', sub_add_cancel, Real.rpow_two]
  have hparts : T.card + L.card = S.card :=
    card_sdiff_add_card_eq_card (filter_subset _ S)
  have hparts' : (T.card : ℝ) + (L.card : ℝ) = S.card := by exact_mod_cast hparts
  rw [← hparts', add_mul, one_mul]
  linarith

end OMA.R_Erdos159_erdos_159_R1_H1_R2
