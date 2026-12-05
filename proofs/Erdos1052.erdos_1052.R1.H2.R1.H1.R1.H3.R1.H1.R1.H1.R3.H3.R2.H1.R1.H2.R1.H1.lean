import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2_H1_R1_H2_R1.H1 := by
  classical
  intro q B W t m hW hm hsquare htotal
  let anchors : Finset ℕ := {3, q}
  let oddFactors (i : ℕ) := (m i).primeFactors.erase 2
  let U (k : ℕ) := (Finset.range k).biUnion oddFactors ∪ anchors
  let L (k : ℕ) := (3 ^ t + 1) * ∏ i ∈ Finset.range k, m i
  let S (k : ℕ) := (L k).primeFactors.filter (fun r => r ≠ 2 ∧ r ^ 2 ∣ L k) ∪ anchors

  -- A bounded increasing sequence of finsets stabilizes at a prefix of maximal cardinality.
  have stabilize (A : ℕ → Finset ℕ) (bound : ℕ)
      (mono : ∀ {i j}, i ≤ j → A i ⊆ A j) (hbound : ∀ i, (A i).card ≤ bound) :
      ∃ K, ∀ i, A i ⊆ A K := by
    let attained (c : ℕ) := ∃ i, (A i).card = c
    obtain ⟨K, hK⟩ : attained (Nat.findGreatest attained bound) :=
      Nat.findGreatest_spec (hbound 0) ⟨0, rfl⟩
    have hmax (i : ℕ) : (A i).card ≤ (A K).card :=
      hK ▸ Nat.le_findGreatest (hbound i) ⟨i, rfl⟩
    refine ⟨K, fun i => ?_⟩
    have heq : A K = A (max i K) :=
      Finset.eq_of_subset_of_card_le (mono (le_max_right i K)) (hmax _)
    exact heq ▸ mono (le_max_left i K)

  have U_mono {i j : ℕ} (hij : i ≤ j) : U i ⊆ U j := by
    intro r hr
    rcases Finset.mem_union.mp hr with hr | hr
    · obtain ⟨a, ha, hr⟩ := Finset.mem_biUnion.mp hr
      exact Finset.mem_union_left anchors
        (Finset.mem_biUnion.mpr ⟨a, Finset.range_mono hij ha, hr⟩)
    · exact Finset.mem_union_right _ hr
  obtain ⟨K, hK⟩ := stabilize U (B + W) U_mono (fun i => by
    have hi : (U i).card + 1 ≤ B + W := htotal i
    omega)

  have L_ne_zero (i : ℕ) : L i ≠ 0 := by
    exact (mul_pos (Nat.succ_pos _) (Finset.prod_pos fun j _ => hm j)).ne'
  have S_mono {i j : ℕ} (hij : i ≤ j) : S i ⊆ S j := by
    have hL : L i ∣ L j :=
      mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ m (Finset.range_mono hij))
    intro r hr
    rcases Finset.mem_union.mp hr with hr | hr
    · obtain ⟨hr, hodd, hs⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_union_left anchors
        (Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hL (L_ne_zero j) hr, hodd, hs.trans hL⟩)
    · exact Finset.mem_union_right _ hr
  obtain ⟨J, hJ⟩ := stabilize S B S_mono hsquare

  have hcover (i : ℕ) : oddFactors i ⊆ U K :=
    fun r hr => hK (i + 1) (Finset.mem_union_left anchors
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i), hr⟩))

  let C := U K ∩ S J
  have hanchors : anchors ⊆ C :=
    fun r hr => Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hr, Finset.mem_union_right _ hr⟩
  have hCU : C ⊆ U K := Finset.inter_subset_left
  have hCB : C.card ≤ B := (Finset.card_le_card Finset.inter_subset_right).trans (hsquare J)
  -- Each non-anchor odd prime of a late cofactor occurred in an earlier cofactor.
  have htail : ∀ i ≥ K, oddFactors i ⊆ C := by
    intro i hi r hr
    have hU := hcover i hr
    refine Finset.mem_inter.mpr ⟨hU, ?_⟩
    rcases Finset.mem_union.mp hU with hprev | ha
    · obtain ⟨j, hj, hjr⟩ := Finset.mem_biUnion.mp hprev
      obtain ⟨hodd, hri⟩ := Finset.mem_erase.mp hr
      have hji : j < i := Finset.mem_range.mp (Finset.range_mono hi hj)
      have hpair : ({j, i} : Finset ℕ) ⊆ Finset.range (i + 1) := by
        simp [Finset.insert_subset_iff, Finset.mem_range, hji.le]
      -- adapted from `simple_projection` in
      -- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H3.R2.H1.R1.lean
      have hs : r ^ 2 ∣ L (i + 1) := by
        have hprod := Finset.prod_dvd_prod_of_subset _ _ m hpair
        rw [Finset.prod_pair hji.ne] at hprod
        rw [pow_two]
        exact (mul_dvd_mul (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hjr).2)
          (Nat.dvd_of_mem_primeFactors hri)).trans (hprod.trans (dvd_mul_left _ _))
      have hdvd : r ∣ L (i + 1) := (dvd_mul_right r r).trans (by simpa only [pow_two] using hs)
      have hmem := (Nat.prime_of_mem_primeFactors hri).mem_primeFactors hdvd (L_ne_zero (i + 1))
      exact hJ (i + 1) (Finset.mem_union_left anchors (Finset.mem_filter.mpr ⟨hmem, hodd, hs⟩))
    · exact Finset.mem_union_right _ ha

  obtain ⟨F, hCF, hFU, hF⟩ := Finset.exists_subsuperset_card_eq hCU
    (le_min hCB (Finset.card_le_card hCU)) (min_le_right B (U K).card)
  refine ⟨F, U K \ F, hanchors.trans hCF, hF.trans_le (min_le_left _ _), ?_, ?_,
    K, fun i hi => (htail i hi).trans hCF⟩
  · have hsum := Finset.card_sdiff_add_card_eq_card hFU
    have hbudget : (U K).card + 1 ≤ B + W := htotal K
    omega
  · intro i
    rw [Finset.union_sdiff_of_subset hFU]
    exact hcover i
