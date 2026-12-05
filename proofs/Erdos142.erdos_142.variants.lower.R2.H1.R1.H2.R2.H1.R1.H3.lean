import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1

-- Adapt the g cover of PR #37407. Count skipped sites using ordered pairs.
open Finset
def F (G : Finset ℕ) : Prop :=
  ∀ a b c : ℕ, a ∈ G → b ∈ G → c ∈ G → a < b → b < c → a + c ≠ 2 * b

def R (G : Finset ℕ) :=
  ((G ×ˢ G).filter fun p ↦ p.1 < p.2).image fun p ↦ 2 * p.2 - p.1

theorem g (S : Finset ℕ) : ∃ G ⊆ S, F G ∧ S \ G ⊆ R G := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨∅, by simp, by simp [F], by simp⟩
  | insert x S hx ih =>
    obtain ⟨G, hG, hf, hs⟩ := ih
    have hlt : ∀ a ∈ G, a < x := fun a ha ↦ hx a (hG ha)
    by_cases h : x ∈ R G
    · refine ⟨G, hG.trans (subset_insert _ _), hf, ?_⟩
      intro a ha
      simp only [mem_sdiff, mem_insert] at ha
      rcases ha with ⟨rfl | ha, hn⟩
      · exact h
      · exact hs (mem_sdiff.2 ⟨ha, hn⟩)
    · refine ⟨insert x G, insert_subset_insert _ hG, ?_, ?_⟩
      · intro a b c ha hb hc hab hbc eq
        have ha' : a ∈ G := by grind
        have hb' : b ∈ G := by grind
        rcases mem_insert.1 hc with rfl | hc
        · apply h
          exact mem_image.2 ⟨(a,b), by simp [ha', hb', hab], by dsimp; omega⟩
        · exact hf a b c ha' hb' hc hab hbc eq
      · intro a ha
        have hi : a ∈ R G := hs (by grind)
        exact image_subset_image (filter_subset_filter _ (product_subset_product (subset_insert _ _) (subset_insert _ _))) hi

theorem rr (m : ℕ) (S : Finset ℕ) (hS : 2 * S.card ≤ m * (m + 1)) :
    ∃ B : Fin m → Finset ℕ, S ⊆ univ.biUnion B ∧ ∀ i, B i ⊆ S ∧ F (B i) := by
  induction m generalizing S with
  | zero =>
    have : S = ∅ := card_eq_zero.1 (by omega)
    subst S
    exact ⟨Fin.elim0, empty_subset _, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨G, hG, hf, hs⟩ := g S
    have hc := (card_le_card hs).trans card_image_le
    change (S \ G).card ≤ ((G ×ˢ G).filter fun p ↦ p.1 < p.2).card at hc
    rw [card_product_filter_lt, Nat.choose_two_right] at hc
    have hsum := card_sdiff_add_card_eq_card hG
    obtain ⟨B, hB, hBs⟩ := ih (S \ G) (by
      rcases le_or_gt G.card m with hm | hm
      · have h := Nat.mul_le_mul hm (show G.card - 1 ≤ m + 1 by omega)
        omega
      · nlinarith)
    refine ⟨Fin.cases G B, ?_, fun i ↦
      Fin.cases ⟨hG, hf⟩ (fun j ↦ ⟨(hBs j).1.trans sdiff_subset, (hBs j).2⟩) i⟩
    intro a ha
    by_cases h : a ∈ G
    · exact mem_biUnion.2 ⟨0, mem_univ _, h⟩
    · obtain ⟨i, _, hi⟩ := mem_biUnion.1 (hB (mem_sdiff.2 ⟨ha,h⟩))
      exact mem_biUnion.2 ⟨i.succ, mem_univ _, hi⟩


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1.H3 := by
  intro N S hS _ hN
  let q := Nat.sqrt (4 * S.card)
  have hq : q ^ 2 ≤ 4 * S.card := Nat.sqrt_le' _
  have ht : 4 * S.card < (q + 1)^2 := Nat.lt_succ_sqrt' _
  have hp : 2 * S.card ≤ q * (q + 1) := by
    by_cases h : q = 0
    · simp [h] at ht ⊢
      omega
    · nlinarith [Nat.le_mul_of_pos_left (q + 1) (show 0 < q by omega)]
  obtain ⟨B, hv, hB⟩ := rr q S hp
  refine ⟨q, B, hv, fun i ↦ ⟨(hB i).1.trans hS, ?_⟩, ?_⟩
  · apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
    rintro ⟨a,d,hd,ha⟩
    exact (hB i).2 a (a+d) (a+2*d) (by simpa using ha 0 (by decide))
      (by simpa using ha 1 (by decide)) (ha 2 (by decide)) (by omega) (by omega) (by omega)
  · exact_mod_cast (show q ^ 2 * S.card ≤ 4*N by nlinarith [Nat.mul_le_mul_right S.card hq])
