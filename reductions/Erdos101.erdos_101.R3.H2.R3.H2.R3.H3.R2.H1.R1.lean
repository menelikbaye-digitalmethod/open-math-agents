import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2

/-!
# Opposite lines of triangles through a pivot

Deleting the pivot injects its triangles into unordered pairs of its rich neighbors.
Each opposite line contributes at most three pairs if it contains two or three
neighbors, and at most six if all four points are neighbors. This gives separate
geometric counting problems for those two families of lines.
-/
-- Credit: @proxical

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R1

open EuclideanGeometry Finset
open scoped Classical

-- uses note #279938
-- The exact pair bound below also rules out the endpoint c = 24.

/-- Four-point lines with two or three neighbors of the pivot. -/
def H1 : Prop :=
  ∀ s C : ℕ, 75 ≤ s → ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
    ∀ W : ℝ² → Finset ℝ²,
      (∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        W p = {a,b,c,d} ∧ a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
      ∀ v ∈ T \ B,
        let V := (T \ B).filter (fun x => x ≠ v ∧
          line[ℝ,v,x] ∈ linesWithPointsFor 4 (T : Set ℝ²))
        2 * V.card ≤ T.card → ∀ F : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ L) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ L → q ∈ L → Disjoint (W p) (W q)) ∧
            2 ≤ (V.filter (· ∈ L)).card ∧ (V.filter (· ∈ L)).card ≤ 3) → s * F.card < T.card ^ 2

/-- Four-point lines entirely contained in the rich neighborhood. -/
def H2 : Prop :=
  ∀ s C : ℕ, 75 ≤ s → ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
    ∀ W : ℝ² → Finset ℝ²,
      (∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        W p = {a,b,c,d} ∧ a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
      ∀ v ∈ T \ B,
        let V := (T \ B).filter (fun x => x ≠ v ∧
          line[ℝ,v,x] ∈ linesWithPointsFor 4 (T : Set ℝ²))
        2 * V.card ≤ T.card → ∀ F : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ L) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ L → q ∈ L → Disjoint (W p) (W q)) ∧
            (V.filter (· ∈ L)).card = 4) → s * F.card < T.card ^ 2

lemma pivot_threshold {n d t c : ℕ} (hn : 0 < n) (hd : 2*d ≤ n)
    (ht : t ≤ d.choose 2) (hheavy : 3*n^2 ≤ c*t) : 25 ≤ c := by
  by_contra! hc
  have hct : c*t ≤ 24 * d.choose 2 := Nat.mul_le_mul (by omega) ht
  cases d with
  | zero =>
    have hzero : c*t ≤ 0 := by simpa only [Nat.choose_zero_succ, Nat.mul_zero] using hct
    have hpos : 0 < 3*n^2 := by positivity
    omega
  | succ k =>
    rw [Nat.choose_two_right] at hct
    simp only [Nat.succ_sub_one] at hct
    have hdiv := Nat.mul_div_le ((k+1)*k) 2
    have hsq := Nat.pow_le_pow_left hd 2
    nlinarith

lemma pair_cover {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset (Finset α)) (f : Finset α → β) (P : β → Finset α)
    (G : Finset β) (m : ℕ) (hs : ∀ e ∈ E, f e ∈ G → e ∈ (P (f e)).powersetCard 2)
    (hm : ∀ L ∈ G, (P L).card ≤ m) :
    (E.filter (fun e => f e ∈ G)).card ≤ G.card * m.choose 2 := by
  have hcover : E.filter (fun e => f e ∈ G) ⊆ G.biUnion (fun L => (P L).powersetCard 2) := by
    intro e he
    obtain ⟨he, hG⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨f e, hG, hs e he hG⟩
  calc
    _ ≤ _ := card_le_card hcover
    _ ≤ ∑ L ∈ G, ((P L).powersetCard 2).card := card_biUnion_le
    _ ≤ ∑ _L ∈ G, m.choose 2 := sum_le_sum fun L hL => by
      rw [card_powersetCard]
      exact Nat.choose_le_choose _ (hm L hL)
    _ = _ := by simp

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2.H1 := by
  intro mixed internal c C _
  let s := max 75 (3*c)
  obtain ⟨K₁, N₁, h₁⟩ := mixed s C (le_max_left ..)
  obtain ⟨K₂, N₂, h₂⟩ := internal s C (le_max_left ..)
  refine ⟨max K₁ K₂, max 1 (max N₁ N₂), ?_⟩
  intro T B hN hgeom hBT hB hord W hW Δ v hv heavy low
  let V := (T \ B).filter (fun x => x ≠ v ∧ line[ℝ,v,x] ∈ linesWithPointsFor 4 (T : Set ℝ²))
  let D := Δ.filter (fun t => v ∈ t)
  let E := D.image (fun t => t.erase v)
  let f := fun e : Finset ℝ² => affineSpan ℝ (e : Set ℝ²)
  let P := fun L : AffineSubspace ℝ ℝ² => V.filter (· ∈ L)
  have cardE : E.card = D.card := by
    apply card_image_of_injOn
    intro a ha b hb eq
    simpa [(mem_filter.mp ha).2, (mem_filter.mp hb).2] using congrArg (insert v) eq
  have pairData (e) (he : e ∈ E) :
      e ∈ V.powersetCard 2 ∧ f e ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ f e) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ f e → q ∈ f e → Disjoint (W p) (W q)) := by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp he
    obtain ⟨htΔ, hvt⟩ := mem_filter.mp ht
    obtain ⟨htP, _, sides⟩ := mem_filter.mp htΔ
    obtain ⟨htU, hthree⟩ := mem_powersetCard.mp htP
    have htwo : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, hthree]
    have hsub : t.erase v ⊆ V := by
      intro x hx
      obtain ⟨hne, hxt⟩ := mem_erase.mp hx
      exact mem_filter.mpr ⟨htU hxt, hne, (sides v hvt x hxt hne.symm).1⟩
    refine ⟨mem_powersetCard.mpr ⟨hsub, htwo⟩, ?_⟩
    obtain ⟨x,y,hxy,hpair⟩ := card_eq_two.mp htwo
    have hxt : x ∈ t := mem_of_mem_erase (hpair ▸ mem_insert_self x {y})
    have hyt : y ∈ t := mem_of_mem_erase (hpair ▸ mem_insert_of_mem (mem_singleton_self y))
    simpa [f, hpair] using sides x hxt y hyt hxy
  have hsize : E.card ≤ V.card.choose 2 := by
    simpa using card_le_card (show E ⊆ V.powersetCard 2 from fun _ he => (pairData _ he).1)
  have hthreshold := pivot_threshold (n := T.card) (d := V.card) (t := D.card)
    (by omega) low (cardE ▸ hsize) heavy
  have hs : s = 3*c := max_eq_right (by omega)
  let allLines := E.image f
  let M := allLines.filter (fun L => (P L).card ≤ 3)
  let I := allLines.filter (fun L => ¬ (P L).card ≤ 3)
  have support (e) (he : e ∈ E) : e ∈ (P (f e)).powersetCard 2 := by
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp (pairData e he).1
    exact mem_powersetCard.mpr ⟨fun x hx => mem_filter.mpr
      ⟨hsub hx, subset_affineSpan ℝ (e : Set ℝ²) hx⟩, hc⟩
  have lo (e) (he : e ∈ E) : 2 ≤ (P (f e)).card := by
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp (support e he)
    exact hc.ge.trans (card_le_card hsub)
  have hi (e) (he : e ∈ E) : (P (f e)).card ≤ 4 := by
    have h4 := (pairData e he).2.1.2
    have heq : (T.filter (fun x => x ∈ f e)).card = 4 := by
      simpa [← Set.ncard_coe_finset, Finset.coe_filter, Set.inter_def, and_comm] using h4
    rw [← heq]
    exact card_le_card fun x hx => mem_filter.mpr
      ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).1, (mem_filter.mp hx).2⟩
  have hm := h₁ T B (by omega) hgeom hBT hB
    (lt_of_le_of_lt (Nat.mul_le_mul_right T.card (le_max_left K₁ K₂)) hord) W hW v hv low M (by
      intro L hL
      obtain ⟨him,hsmall⟩ := mem_filter.mp hL
      obtain ⟨e,he,rfl⟩ := mem_image.mp him
      obtain ⟨_,h4,hB',hsep⟩ := pairData e he
      exact ⟨h4,hB',hsep,lo e he,hsmall⟩)
  have hi' := h₂ T B (by omega) hgeom hBT hB
    (lt_of_le_of_lt (Nat.mul_le_mul_right T.card (le_max_right K₁ K₂)) hord) W hW v hv low I (by
      intro L hL
      obtain ⟨him,hlarge⟩ := mem_filter.mp hL
      obtain ⟨e,he,rfl⟩ := mem_image.mp him
      obtain ⟨_,h4,hB',hsep⟩ := pairData e he
      have hle := hi e he
      exact ⟨h4,hB',hsep,show (P (f e)).card = 4 by omega⟩)
  have mixedPairs := pair_cover E f P M 3 (fun e he _ => support e he)
    (fun L hL => (mem_filter.mp hL).2)
  have internalPairs := pair_cover E f P I 4 (fun e he _ => support e he) (by
    intro L hL
    obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_filter.mp hL).1
    exact hi e he)
  have split : E ⊆ (E.filter (fun e => f e ∈ M)) ∪ (E.filter (fun e => f e ∈ I)) := by
    intro e he
    have hmem : f e ∈ allLines := mem_image_of_mem f he
    by_cases h : (P (f e)).card ≤ 3
    · exact mem_union_left _ (mem_filter.mpr ⟨he,mem_filter.mpr ⟨hmem,h⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he,mem_filter.mpr ⟨hmem,h⟩⟩)
  have hbound := (card_le_card split).trans (card_union_le ..)
  have cap : E.card ≤ 3*M.card + 6*I.card := by
    norm_num [Nat.choose] at mixedPairs internalPairs
    omega
  have hcap := Nat.mul_le_mul_left c cap
  change 3*T.card^2 ≤ c*D.card at heavy
  rw [cardE] at hcap
  rw [hs] at hm hi'
  exfalso
  nlinarith

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R1
