import OMAReductions.R_Erdos1030_erdos_1030_R1_H2_R1
import Mathlib

-- Step Erdos1030.erdos_1030.R1.H2.R1.H1: the deletion method for two uniform hypergraphs.
-- Weight each subset t of Fin M by q^|t| (1 - q)^(M - |t|). By the product expansion of
-- (q + (1 - q))^M with the factors of a fixed set S replaced by q, the total weight of the sets
-- containing S is q^|S|. So the weighted average of |t| minus the number of edges inside t is
-- M q - |H1| q^(k+1) - |H2| q^k >= n, and some t has at least n more vertices than edges inside
-- it. Deleting one vertex of each such edge (all edges are nonempty because k >= 1) leaves a set
-- of at least n vertices containing no edge, and any n of its vertices form the set W.

namespace OMAStepE1030Deletion

open Finset

/-- Removing one vertex from each of finitely many nonempty sets. -/
theorem delete_hits {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hF : ∀ e ∈ F, e.Nonempty) (R : Finset α) :
    ∃ R' ⊆ R, R.card ≤ R'.card + F.card ∧ ∀ e ∈ F, ¬ e ⊆ R' := by
  induction F using Finset.induction_on with
  | empty => exact ⟨R, subset_rfl, by simp, by simp⟩
  | insert e F he ih =>
    obtain ⟨R', hR'R, hcard, hav⟩ := ih (fun e' he' => hF e' (mem_insert_of_mem he'))
    by_cases hsub : e ⊆ R'
    · obtain ⟨x, hx⟩ := hF e (mem_insert_self e F)
      refine ⟨R'.erase x, (erase_subset x R').trans hR'R, ?_, ?_⟩
      · rw [card_insert_of_notMem he]
        have := card_erase_add_one (hsub hx)
        omega
      · intro e' he' hsub'
        rcases mem_insert.mp he' with rfl | he'
        · exact notMem_erase x R' (hsub' hx)
        · exact hav e' he' (hsub'.trans (erase_subset x R'))
    · refine ⟨R', hR'R, ?_, ?_⟩
      · rw [card_insert_of_notMem he]
        omega
      · intro e' he'
        rcases mem_insert.mp he' with rfl | he'
        · exact hsub
        · exact hav e' he'

/-- The weight of the subsets containing `S` is `q ^ |S|`. -/
theorem weight_sup (M : ℕ) (q : ℝ) (S : Finset (Fin M)) :
    ∑ t ∈ (univ : Finset (Fin M)).powerset,
      (if S ⊆ t then q ^ t.card * (1 - q) ^ (univ \ t).card else 0) = q ^ S.card := by
  have h := Finset.prod_add (fun _ : Fin M => q) (fun i => if i ∈ S then (0 : ℝ) else 1 - q)
    (univ : Finset (Fin M))
  have hl : ∏ i ∈ (univ : Finset (Fin M)), (q + (if i ∈ S then (0 : ℝ) else 1 - q)) =
      q ^ S.card := by
    have hi : ∀ i : Fin M, q + (if i ∈ S then (0 : ℝ) else 1 - q) = if i ∈ S then q else 1 := by
      intro i
      split_ifs <;> ring
    simp_rw [hi]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [hl] at h
  rw [h]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_const]
  split_ifs with hst
  · congr 1
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hit : i ∉ t := (Finset.mem_sdiff.mp hi).2
    rw [if_neg (fun hiS => hit (hst hiS))]
  · obtain ⟨i, hiS, hit⟩ := Finset.not_subset.mp hst
    have hz : ∏ j ∈ (univ : Finset (Fin M)) \ t, (if j ∈ S then (0 : ℝ) else 1 - q) = 0 :=
      Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hit⟩) (if_pos hiS)
    rw [hz, mul_zero]

theorem main (M k n : ℕ) (ℋ₁ ℋ₂ : Finset (Finset (Fin M))) (q : ℝ)
    (hk : 1 ≤ k) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h₁ : ∀ S ∈ ℋ₁, S.card = k + 1) (h₂ : ∀ T ∈ ℋ₂, T.card = k)
    (hn : (n : ℝ) ≤ (M : ℝ) * q - (ℋ₁.card : ℝ) * q ^ (k + 1) - (ℋ₂.card : ℝ) * q ^ k) :
    ∃ W : Finset (Fin M), W.card = n ∧ (∀ S ∈ ℋ₁, ¬ S ⊆ W) ∧ (∀ T ∈ ℋ₂, ¬ T ⊆ W) := by
  obtain ⟨R, hR⟩ : ∃ R : Finset (Fin M),
      n + (ℋ₁.filter (· ⊆ R)).card + (ℋ₂.filter (· ⊆ R)).card ≤ R.card := by
    by_contra hcon
    simp only [not_exists, not_le] at hcon
    set P : Finset (Finset (Fin M)) := (univ : Finset (Fin M)).powerset with hP
    set w : Finset (Fin M) → ℝ := fun t => q ^ t.card * (1 - q) ^ (univ \ t).card with hw
    have hw0 : ∀ t, 0 ≤ w t := fun t =>
      mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)
    have hsup : ∀ S : Finset (Fin M), ∑ t ∈ P, (if S ⊆ t then w t else 0) = q ^ S.card :=
      fun S => weight_sup M q S
    have htot : ∑ t ∈ P, w t = 1 := by
      have := hsup ∅
      simpa using this
    have hsize : ∑ t ∈ P, w t * (t.card : ℝ) = M * q := by
      have hc : ∀ t : Finset (Fin M),
          w t * (t.card : ℝ) = ∑ i : Fin M, (if {i} ⊆ t then w t else 0) := by
        intro t
        simp only [Finset.singleton_subset_iff]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl fun t _ => hc t, Finset.sum_comm]
      rw [Finset.sum_congr rfl fun i _ => hsup {i}]
      simp
    have hbad : ∀ (ℋ : Finset (Finset (Fin M))) (j : ℕ), (∀ S ∈ ℋ, S.card = j) →
        ∑ t ∈ P, w t * ((ℋ.filter (· ⊆ t)).card : ℝ) = ℋ.card * q ^ j := by
      intro ℋ j hj
      have hc : ∀ t : Finset (Fin M),
          w t * ((ℋ.filter (· ⊆ t)).card : ℝ) = ∑ S ∈ ℋ, (if S ⊆ t then w t else 0) := by
        intro t
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl fun t _ => hc t, Finset.sum_comm]
      rw [Finset.sum_congr rfl fun S hS => (hsup S).trans (by rw [hj S hS])]
      rw [Finset.sum_const, nsmul_eq_mul]
    have hle : ∑ t ∈ P, w t * ((t.card : ℝ) + 1) ≤
        ∑ t ∈ P, w t * ((n : ℝ) + (ℋ₁.filter (· ⊆ t)).card + (ℋ₂.filter (· ⊆ t)).card) := by
      refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hw0 t)
      have h' : t.card + 1 ≤ n + (ℋ₁.filter (· ⊆ t)).card + (ℋ₂.filter (· ⊆ t)).card :=
        hcon t
      exact_mod_cast h'
    have e1 : ∑ t ∈ P, w t * ((t.card : ℝ) + 1) =
        ∑ t ∈ P, w t * (t.card : ℝ) + ∑ t ∈ P, w t := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    have e2 : ∑ t ∈ P, w t * ((n : ℝ) + (ℋ₁.filter (· ⊆ t)).card + (ℋ₂.filter (· ⊆ t)).card) =
        (n : ℝ) * ∑ t ∈ P, w t + ∑ t ∈ P, w t * ((ℋ₁.filter (· ⊆ t)).card : ℝ) +
          ∑ t ∈ P, w t * ((ℋ₂.filter (· ⊆ t)).card : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [e1, hsize, htot] at hle
    rw [e2, htot, hbad ℋ₁ (k + 1) h₁, hbad ℋ₂ k h₂] at hle
    linarith
  set F := (ℋ₁ ∪ ℋ₂).filter (· ⊆ R) with hFdef
  have hFne : ∀ e ∈ F, e.Nonempty := by
    intro e he
    have he' := (Finset.mem_filter.mp he).1
    apply Finset.card_pos.mp
    rcases Finset.mem_union.mp he' with h | h
    · rw [h₁ e h]; omega
    · rw [h₂ e h]; omega
  obtain ⟨R', hR'R, hcard, hav⟩ := delete_hits F hFne R
  have hFcard : F.card ≤ (ℋ₁.filter (· ⊆ R)).card + (ℋ₂.filter (· ⊆ R)).card := by
    rw [hFdef, Finset.filter_union]
    exact Finset.card_union_le _ _
  obtain ⟨W, hWR', hWcard⟩ := Finset.exists_subset_card_eq (show n ≤ R'.card by omega)
  have hfree : ∀ S ∈ ℋ₁ ∪ ℋ₂, ¬ S ⊆ W := by
    intro S hS hSW
    have hSR' : S ⊆ R' := hSW.trans hWR'
    exact hav S (Finset.mem_filter.mpr ⟨hS, hSR'.trans hR'R⟩) hSR'
  exact ⟨W, hWcard, fun S hS => hfree S (Finset.mem_union_left _ hS),
    fun T hT => hfree T (Finset.mem_union_right _ hT)⟩

end OMAStepE1030Deletion

theorem OMA.solution : OMA.R_Erdos1030_erdos_1030_R1_H2_R1.H1 :=
  fun M k n ℋ₁ ℋ₂ q hk hq0 hq1 h₁ h₂ hn =>
    OMAStepE1030Deletion.main M k n ℋ₁ ℋ₂ q hk hq0 hq1 h₁ h₂ hn
