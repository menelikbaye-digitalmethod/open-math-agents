import OMAReductions.R_erdos_132_R2

/-! Transfer the second-largest distance estimate to the union of the first
two convex layers. The localization argument follows the parent reduction
by @sanchan. The rank-one bound is due to K. Vesztergombi (1987). -/
namespace OMA.R_erdos_132_R2_H1_R1
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open OMA.R_erdos_132_R2 hiding H1 H2 main
open scoped Classical

/-- The diameter and second-largest-distance multiplicity bound. -/
def H1 : Prop := ∀ (S : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ), 0 < d →
    ((S.offDiag.image (fun p => dist p.1 p.2)).filter (fun r => d < r)).card ≤ 1 →
    2 * pairMultiplicity S d ≤ 3 * S.card

/-- The remaining configurations have more than two thirds of their points in the outer two layers. -/
def H2 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ A.card →
    (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ A.card / 2 →
    2 * A.card < 3 * (A \ (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
      S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)))^[2] A).card →
    2 ≤ (rareDistances A).card

lemma layers (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (bound : H1) (hD : 2 ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card)
    (hpeel : 3 * (A \ (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
      S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)))^[2] A).card ≤ 2 * A.card) :
    2 ≤ (rareDistances A).card := by
  let k : ℕ := 2
  have hkval : k = 2 := rfl
  let P := (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
    S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)))^[k] A
  let S := A \ P
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  let TopK := D.filter (fun d => (D.filter (fun d' => d < d')).card < k)
  have hTopSub : TopK ⊆ rareDistances A := by
    intro d hd
    have hdm := Finset.mem_filter.mp hd
    have hdD : d ∈ D := hdm.1
    have hrank : ((A.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card < k :=
      hdm.2
    refine Finset.mem_filter.mpr ⟨hdD, multiplicity_pos hdD, ?_⟩
    have hpair_eq : A.offDiag.filter (fun p => dist p.1 p.2 = d) =
        S.offDiag.filter (fun p => dist p.1 p.2 = d) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, S, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hxA, hyA, hxy⟩, hdist⟩
        have hxnotP : x ∉ P := by
          intro hxP
          have hge := upper_rank_ge_of_mem_peel A k hxP hyA
          rw [hdist] at hge
          omega
        have hynotP : y ∉ P := by
          intro hyP
          have hge := upper_rank_ge_of_mem_peel A k hyP hxA
          rw [dist_comm, hdist] at hge
          omega
        exact ⟨⟨⟨hxA, hxnotP⟩, ⟨hyA, hynotP⟩, hxy⟩, hdist⟩
      · rintro ⟨⟨⟨hxA, _⟩, ⟨hyA, _⟩, hxy⟩, hdist⟩
        exact ⟨⟨hxA, hyA, hxy⟩, hdist⟩
    have hmult_eq : pairMultiplicity A d = pairMultiplicity S d := by
      unfold pairMultiplicity
      rw [hpair_eq]
    have hSsub : S ⊆ A := Finset.sdiff_subset
    have hmS : ((S.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card ≤
        k - 1 := by
      have hsubD : (S.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d') ⊆
          (A.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d') := by
        intro r hr
        have hrf := Finset.mem_filter.mp hr
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hrf.1
        have hpo := Finset.mem_offDiag.mp hp
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨p, Finset.mem_offDiag.mpr ⟨hSsub hpo.1, hSsub hpo.2.1, hpo.2.2⟩, rfl⟩,
          hrf.2⟩
      have hle := Finset.card_le_card hsubD
      omega
    have hposd : 0 < d := dist_pos_of_mem_image hdD
    have hdeg := bound S d hposd (by simpa [hkval] using hmS)
    rw [hmult_eq]
    change 3 * S.card ≤ 2 * A.card at hpeel
    omega
  calc k = TopK.card := (topK_card D hD).symm
    _ ≤ (rareDistances A).card := Finset.card_le_card hTopSub


theorem main : H1 → H2 → OMA.R_erdos_132_R2.H1 := by
  intro bound residual A hA hdist _
  by_cases h : 2 * A.card < 3 * (A \ (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
      S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)))^[2] A).card
  · exact residual A hA hdist h
  · apply layers A bound _ (Nat.le_of_not_gt h)
    have hev := card_sub_two_le_two_mul_sq A (by omega)
    by_contra! small
    have hh : (A.offDiag.image (fun p => dist p.1 p.2)).card ^ 2 ≤ 1 :=
      (Nat.pow_le_pow_left (by omega : (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ 1) 2)
    omega

end OMA.R_erdos_132_R2_H1_R1
