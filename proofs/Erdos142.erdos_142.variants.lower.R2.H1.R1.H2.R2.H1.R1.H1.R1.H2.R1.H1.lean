import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1
open Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R2 (no_positive_step)
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro q D A B left right rectangle
  let crosses (S : Finset ℕ) := ∃ a d : ℕ, 0 < d ∧ a ≤ D ∧ D < a+2*d ∧
    a ∈ S ∧ a+d ∈ S ∧ a+2*d ∈ S
  let neighbor (i : Fin q) := univ.filter (fun j => ¬ crosses (A i ∪ B j))
  have hall (I : Finset (Fin q)) : I.card ≤ (I.biUnion neighbor).card := by
    by_contra! short
    let J := univ \ I.biUnion neighbor
    have hc : J.card = q - (I.biUnion neighbor).card := by
      rw [show J = univ \ I.biUnion neighbor by rfl, card_sdiff_of_subset (subset_univ _)]
      simp
    have hb : (I.biUnion neighbor).card ≤ q := by simpa using (I.biUnion neighbor).card_le_univ
    obtain ⟨i,hi,j,hj,good⟩ := rectangle I J (by omega)
    exact (mem_sdiff.mp hj).2 (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,good⟩⟩)
  obtain ⟨f,inj,compatible⟩ := (all_card_le_biUnion_card_iff_existsInjective' neighbor).1 hall
  have surj := Finite.surjective_of_injective inj
  let C (i : Fin q) := A i ∪ B (f i)
  refine ⟨C, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with ha | hb
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_union.mpr (Or.inl hi)⟩
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
      obtain ⟨i,rfl⟩ := surj j
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_union.mpr (Or.inr hj)⟩
  · intro i
    apply free_of_noAP (k := 3) (by decide)
    rintro ⟨a,d,hd,h⟩
    have fromLeft (l : ℕ) (hl : l < 3) (hD : a+l*d ≤ D) : a+l*d ∈ A i := by
      rcases mem_union.mp (h l hl) with ha | hb
      · exact ha
      · have hb' := (mem_Icc.mp ((right (f i)).1 hb)).1
        omega
    have fromRight (l : ℕ) (hl : l < 3) (hD : D < a+l*d) : a+l*d ∈ B (f i) := by
      rcases mem_union.mp (h l hl) with ha | hb
      · have ha' := (mem_Icc.mp ((left i).1 ha)).2
        omega
      · exact hb
    by_cases hlast : a+2*d ≤ D
    · apply no_positive_step (k := 3) (by decide) (left i).2
      refine ⟨a,d,hd,fun l hl => fromLeft l hl ?_⟩
      have := Nat.mul_le_mul_right d (show l≤2 by omega)
      omega
    by_cases hfirst : D < a
    · exact no_positive_step (k := 3) (by decide) (right (f i)).2
        ⟨a,d,hd,fun l hl => fromRight l hl (by omega)⟩
    have good : ¬ crosses (C i) := (mem_filter.mp (compatible i)).2
    exact good ⟨a,d,hd,by omega,by omega,by simpa using h 0 (by decide),
      by simpa using h 1 (by decide),h 2 (by decide)⟩
