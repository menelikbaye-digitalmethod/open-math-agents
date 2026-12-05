import OMAReductions.R_Erdos101_erdos_101_R18_H2_R1_H2_R1_H2_R1
-- Same statement as proofs/Erdos101.erdos_101.R21.H2.R1.H2.R1.H1.lean (proved by TheBarLab); proof adapted to this step.


-- Proof of Erdos101.erdos_101.R21.H2.R1.H2.R1.H1
-- Credit: @TheBarLab

namespace OMA.R_Erdos101_erdos_101_R18_H2_R1_H2_R1_H2_R1_H1Helper

open scoped Classical BigOperators Finset

lemma peel_aux (t : ℝ) (ht : 0 ≤ t) :
    ∀ (k : ℕ) (U A : Finset (ℝ × ℝ)), U.card = k →
      (∀ l ∈ A, (U.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) →
      ∃ U' A' : Finset (ℝ × ℝ),
        U' ⊆ U ∧ A' ⊆ A ∧
        (A.card : ℝ) ≤ (A'.card : ℝ) + ((U.card - U'.card : ℕ) : ℝ) * t ∧
        (∀ l ∈ A', (U'.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) ∧
        (∀ p ∈ U', t ≤ ((A'.filter (fun l => p.2 = l.1 * p.1 + l.2)).card : ℝ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro U A hUk hA4
    by_cases hall : ∀ p ∈ U, t ≤ ((A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card : ℝ)
    · refine ⟨U, A, Finset.Subset.rfl, Finset.Subset.rfl, ?_, hA4, hall⟩
      simp
    · push Not at hall
      obtain ⟨p, hpU, hdeg_lt⟩ := hall
      let U1 := U.erase p
      let A1 := A.filter (fun l => p.2 ≠ l.1 * p.1 + l.2)
      have hU1_card : U1.card = k - 1 := by
        rw [Finset.card_erase_of_mem hpU, hUk]
      have hk_pos : 0 < k := by
        rw [← hUk]; exact Finset.card_pos.mpr ⟨p, hpU⟩
      have hU1_lt : U1.card < k := by omega
      have hA1_4 : ∀ l ∈ A1, (U1.filter (fun q => q.2 = l.1 * q.1 + l.2)).card = 4 := by
        intro l hl
        obtain ⟨hlA, hp_not⟩ := Finset.mem_filter.mp hl
        have heq : U1.filter (fun q => q.2 = l.1 * q.1 + l.2) =
            U.filter (fun q => q.2 = l.1 * q.1 + l.2) := by
          ext q; simp only [U1, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hqU⟩, hql⟩; exact ⟨hqU, hql⟩
          · rintro ⟨hqU, hql⟩
            exact ⟨⟨fun h => hp_not (h ▸ hql), hqU⟩, hql⟩
        rw [heq]; exact hA4 l hlA
      obtain ⟨U', A', hU'sub, hA'sub, hcard_le, hA'4, hdeg'⟩ :=
        ih U1.card hU1_lt U1 A1 rfl hA1_4
      refine ⟨U', A', hU'sub.trans (Finset.erase_subset p U),
        hA'sub.trans (Finset.filter_subset _ _), ?_, hA'4, hdeg'⟩
      have hsplit : (A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card + A1.card = A.card := by
        have hdisj : Disjoint (A.filter (fun l => p.2 = l.1 * p.1 + l.2)) A1 :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext l; simp only [A1, Finset.mem_union, Finset.mem_filter]
        by_cases h' : p.2 = l.1 * p.1 + l.2 <;> tauto
      have hU'le1 : U'.card ≤ U1.card := Finset.card_le_card hU'sub
      have hdiff_nat : (U1.card - U'.card) + 1 = U.card - U'.card := by
        rw [Finset.card_erase_of_mem hpU] at hU'le1 ⊢
        omega
      have hdiff_real : ((U1.card - U'.card : ℕ) : ℝ) + 1 = ((U.card - U'.card : ℕ) : ℝ) := by
        exact_mod_cast hdiff_nat
      have hsplit_real : ((A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card : ℝ) + (A1.card : ℝ) =
          (A.card : ℝ) := by exact_mod_cast hsplit
      nlinarith

end OMA.R_Erdos101_erdos_101_R18_H2_R1_H2_R1_H2_R1_H1Helper

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R18_H2_R1_H2_R1_H2_R1.H1 := by
  intro η hη P L hL4 hLcard
  have ht : 0 ≤ (η / 2) * (P.card : ℝ) := by positivity
  obtain ⟨U, A, hUP, hAL, hcard_le, hA4, hdeg⟩ :=
    OMA.R_Erdos101_erdos_101_R18_H2_R1_H2_R1_H2_R1_H1Helper.peel_aux ((η / 2) * (P.card : ℝ)) ht P.card P L rfl hL4
  refine ⟨U, A, hUP, hAL, ?_, hA4, hdeg⟩
  have hsub_le : ((P.card - U.card : ℕ) : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast Nat.sub_le P.card U.card
  have hmul_le : ((P.card - U.card : ℕ) : ℝ) * ((η / 2) * (P.card : ℝ)) ≤
      (P.card : ℝ) * ((η / 2) * (P.card : ℝ)) :=
    mul_le_mul_of_nonneg_right hsub_le ht
  nlinarith
