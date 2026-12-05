import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H2_R3
import Mathlib


namespace IrrFactorLines

open EuclideanGeometry MvPolynomial
open scoped Classical

lemma deg_pos {G : MvPolynomial (Fin 2) ℝ} (h0 : G ≠ 0) (hu : ¬IsUnit G) :
    1 ≤ G.totalDegree := by
  by_contra h
  have h' : G.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h'
  apply hu
  rw [h']
  apply IsUnit.map
  rw [isUnit_iff_ne_zero]
  intro hc
  apply h0
  rw [h', hc, map_zero]

theorem key (S : Finset ℝ²) : ∀ n : ℕ, ∀ G : MvPolynomial (Fin 2) ℝ, G.totalDegree = n →
    G ≠ 0 → ¬IsUnit G → ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, ∃ q ∈ S, q ∈ L ∧ eval (fun i => q i) G = 0) →
    ∃ F : MvPolynomial (Fin 2) ℝ, Irreducible F ∧ F ∣ G ∧
      ∃ B ⊆ A, A.card ≤ G.totalDegree * B.card ∧
        ∀ L ∈ B, ∃ q ∈ S, q ∈ L ∧ eval (fun i => q i) F = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn h0 hu A hA
  by_cases hirr : Irreducible G
  · refine ⟨G, hirr, dvd_rfl, A, Finset.Subset.refl _, ?_, hA⟩
    have := deg_pos h0 hu
    nlinarith
  · have hex : ∃ a b, G = a * b ∧ ¬IsUnit a ∧ ¬IsUnit b := by
      rw [irreducible_iff] at hirr
      push Not at hirr
      exact hirr hu
    obtain ⟨a, b, hab, ha, hb⟩ := hex
    have ha0 : a ≠ 0 := by
      rintro rfl
      apply h0
      rw [hab, zero_mul]
    have hb0 : b ≠ 0 := by
      rintro rfl
      apply h0
      rw [hab, mul_zero]
    have hdeg : G.totalDegree = a.totalDegree + b.totalDegree := by
      rw [hab]
      exact totalDegree_mul_of_isDomain ha0 hb0
    have hda := deg_pos ha0 ha
    have hdb := deg_pos hb0 hb
    let A1 := A.filter (fun L => ∃ q ∈ S, q ∈ L ∧ eval (fun i => q i) a = 0)
    let A2 := A.filter (fun L => ¬ ∃ q ∈ S, q ∈ L ∧ eval (fun i => q i) a = 0)
    have hA1 : ∀ L ∈ A1, ∃ q ∈ S, q ∈ L ∧ eval (fun i => q i) a = 0 :=
      fun L hL => (Finset.mem_filter.mp hL).2
    have hA2 : ∀ L ∈ A2, ∃ q ∈ S, q ∈ L ∧ eval (fun i => q i) b = 0 := by
      intro L hL
      obtain ⟨hLA, hna⟩ := Finset.mem_filter.mp hL
      obtain ⟨q, hqS, hqL, hq⟩ := hA L hLA
      refine ⟨q, hqS, hqL, ?_⟩
      rw [hab, map_mul] at hq
      rcases mul_eq_zero.mp hq with h | h
      · exact absurd ⟨q, hqS, hqL, h⟩ hna
      · exact h
    obtain ⟨F1, hF1, hF1a, B1, hB1, hc1, hz1⟩ :=
      ih a.totalDegree (by omega) a rfl ha0 ha A1 hA1
    obtain ⟨F2, hF2, hF2b, B2, hB2, hc2, hz2⟩ :=
      ih b.totalDegree (by omega) b rfl hb0 hb A2 hA2
    have hsplit : A1.card + A2.card = A.card := Finset.card_filter_add_card_filter_not _
    rcases le_total B2.card B1.card with h | h
    · refine ⟨F1, hF1, ?_, B1, hB1.trans (Finset.filter_subset _ _), ?_, hz1⟩
      · rw [hab]
        exact dvd_mul_of_dvd_left hF1a b
      · rw [hdeg]
        have := Nat.mul_le_mul_left b.totalDegree h
        nlinarith
    · refine ⟨F2, hF2, ?_, B2, hB2.trans (Finset.filter_subset _ _), ?_, hz2⟩
      · rw [hab]
        exact dvd_mul_of_dvd_right hF2b a
      · rw [hdeg]
        have := Nat.mul_le_mul_left a.totalDegree h
        nlinarith

theorem h1 : ∀ d : ℕ, ∀ G : MvPolynomial (Fin 2) ℝ,
    G ≠ 0 → G.totalDegree ≤ d → ∀ S : Finset ℝ²,
    ∀ A : Finset (AffineSubspace ℝ ℝ²), A.Nonempty →
    (∀ L ∈ A, ∃ q ∈ S, q ∈ L ∧ eval (fun i => q i) G = 0) →
    ∃ F : MvPolynomial (Fin 2) ℝ, Irreducible F ∧ F ∣ G ∧ F.totalDegree ≤ d ∧
      ∃ B ⊆ A, A.card ≤ max 1 d * B.card ∧
        ∀ L ∈ B, ∃ q ∈ S, q ∈ L ∧ eval (fun i => q i) F = 0 := by
  intro d G h0 hd S A hne hA
  have hu : ¬IsUnit G := by
    obtain ⟨L, hL⟩ := hne
    obtain ⟨q, _, _, hq⟩ := hA L hL
    intro hunit
    have hm := hunit.map (eval (fun i => q i))
    rw [hq] at hm
    exact not_isUnit_zero hm
  obtain ⟨F, hF, hFG, B, hBA, hc, hz⟩ := key S _ G rfl h0 hu A hA
  refine ⟨F, hF, hFG, (totalDegree_le_of_dvd_of_isDomain hFG h0).trans hd, B, hBA, ?_, hz⟩
  calc A.card ≤ G.totalDegree * B.card := hc
    _ ≤ max 1 d * B.card := Nat.mul_le_mul_right _ (hd.trans (le_max_right _ _))

end IrrFactorLines

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H2_R3.H1 := IrrFactorLines.h1
