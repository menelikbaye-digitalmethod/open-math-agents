import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H1_R3

/-!
# Scratch proofs for Erdos101.R1.H1.R1.H2.R1.H1.{R2, R3} H1 and H2
-/

namespace ScratchR1H1R1H2R1H1

open EuclideanGeometry MvPolynomial
open scoped Classical

private lemma line_eq_of_four_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma collinear_finset_of_subset_line {T : Finset ℝ²} {a b : ℝ²}
    (hT : ∀ p ∈ T, p ∈ line[ℝ, a, b]) : Collinear ℝ (T : Set ℝ²) := by
  have hgen : ∀ U : Finset ℝ², (∀ p ∈ U, p ∈ line[ℝ, a, b]) →
      Collinear ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      simpa using collinear_pair ℝ a b
    | @insert p U hp ih =>
      intro hU
      have hU' := ih (fun q hq => hU q (Finset.mem_insert_of_mem hq))
      have hpL : p ∈ line[ℝ, a, b] := hU p (Finset.mem_insert_self p U)
      have hsub : ({a, b} : Set ℝ²) ⊆ (U : Set ℝ²) ∪ ({a, b} : Set ℝ²) := Set.subset_union_right
      have hmem : p ∈ affineSpan ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) :=
        affineSpan_mono ℝ hsub hpL
      rw [Finset.coe_insert, Set.insert_union]
      exact (collinear_insert_iff_of_mem_affineSpan hmem).mpr hU'
  exact (hgen T hT).subset Set.subset_union_left

private lemma line_card_le_four {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²))
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ (S.filter (fun p => p ∈ L)).card)
  have hTS : (T : Set ℝ²) ⊆ (S : Set ℝ²) := fun x hx =>
    (Finset.mem_filter.mp (hTsub hx)).1
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  have hTcol : Collinear ℝ (T : Set ℝ²) :=
    collinear_finset_of_subset_line fun x hx => (Finset.mem_filter.mp (hTsub hx)).2
  exact hnc (T : Set ℝ²) hTS T.finite_toSet (by rw [Set.ncard_coe_finset]; exact hTcard) hTcol

theorem r3_h2 :
    ∀ δ : ℝ, 0 < δ →
      ∀ S T : Finset ℝ², T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ,
      ∀ I : Finset (ℝ² × AffineSubspace ℝ ℝ²),
        δ * (S.card : ℝ) ^ 2 ≤ I.card →
        (∀ e ∈ I, e.1 ∈ T ∧ e.1 ∈ e.2 ∧ e.2 ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          2 ≤ (S.filter (fun x => x ∈ e.2 ∧ eval (fun i => x i) F = 0)).card) →
        ∃ Lset : Finset (AffineSubspace ℝ ℝ²),
          (δ / 4) * (S.card : ℝ) ^ 2 ≤ Lset.card ∧
          ∀ L ∈ Lset, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card ∧
            ∃ p ∈ T, p ∈ L := by
  intro δ _ S T hTS hnc F I hIcard hI
  let Lset := I.image Prod.snd
  have hfib : I.card = ∑ L ∈ Lset, (I.filter (fun e => e.2 = L)).card :=
    Finset.card_eq_sum_card_fiberwise fun e he => Finset.mem_image_of_mem Prod.snd he
  have hle4 : ∀ L ∈ Lset, (I.filter (fun e => e.2 = L)).card ≤ 4 := by
    intro L hL
    obtain ⟨e0, he0I, rfl⟩ := Finset.mem_image.mp hL
    have h4L : e0.2 ∈ linesWithPointsFor 4 (S : Set ℝ²) := (hI e0 he0I).2.2.1
    let F0 := I.filter (fun e => e.2 = e0.2)
    have hmap : F0.image Prod.fst ⊆ S.filter (fun p => p ∈ e0.2) := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨heI, heL⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hTS (hI e heI).1, heL ▸ (hI e heI).2.1⟩
    have hinj : Set.InjOn Prod.fst (F0 : Set (ℝ² × AffineSubspace ℝ ℝ²)) := by
      intro a ha b hb hab
      obtain ⟨_, haL⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      obtain ⟨_, hbL⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      exact Prod.ext hab (haL.trans hbL.symm)
    calc F0.card
        = (F0.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (S.filter (fun p => p ∈ e0.2)).card := Finset.card_le_card hmap
      _ ≤ 4 := line_card_le_four hnc h4L
  have hnat : I.card ≤ 4 * Lset.card := by
    calc I.card = ∑ L ∈ Lset, (I.filter (fun e => e.2 = L)).card := hfib
      _ ≤ ∑ _L ∈ Lset, 4 := Finset.sum_le_sum hle4
      _ = 4 * Lset.card := by simp [mul_comm]
  have hnatR : (I.card : ℝ) ≤ 4 * (Lset.card : ℝ) := by exact_mod_cast hnat
  refine ⟨Lset, by linarith, ?_⟩
  intro L hL
  obtain ⟨e, heI, rfl⟩ := Finset.mem_image.mp hL
  obtain ⟨heT, hepL, h4, h2⟩ := hI e heI
  exact ⟨h4, h2, e.1, heT, hepL⟩

end ScratchR1H1R1H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H1_R3.H2 := ScratchR1H1R1H2R1H1.r3_h2
