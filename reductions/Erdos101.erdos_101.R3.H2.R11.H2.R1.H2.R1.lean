import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11_H2_R1

namespace OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R1

open EuclideanGeometry Finset
open scoped Classical

/-- Color the witnesses independently with four colors. On a fixed edge,
prescribing one different color for each point costs at most sixteen
independent color choices. Averaging retains a fixed fraction of the edges. -/
def H1 : Prop :=
  ∀ {ι α β : Type} (F : Finset ι) (E : ι → Finset α) (W : α → Finset β),
    (∀ e ∈ F, (E e).card = 4 ∧ (E e : Set α).PairwiseDisjoint W ∧
      ∀ p ∈ E e, (W p).card ≤ 4) →
    ∃ (color : β → Fin 4) (G : Finset ι), G ⊆ F ∧ F.card ≤ 4^16 * G.card ∧
      ∀ e ∈ G, ∀ i : Fin 4, ∃ p ∈ E e, ∀ a ∈ W p, color a = i

/-- Bound transversals meeting all four monochromatic secant-intersection
loci of a single global partition of the anchors. -/
def H2 : Prop :=
  ∀ s C q : ℕ, 0 < s → ∃ N : ℕ, ∀ (T B : Finset ℝ²) (color : ℝ² → Fin 4)
    (G : Finset (AffineSubspace ℝ ℝ²)), N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card^2 ≤ C*T.card →
    (∀ a ∈ B, B.card ≤ q * ((T \ B).filter
      (fun p => ∃ b ∈ B, a ≠ b ∧ p ∈ line[ℝ,a,b])).card) →
    (∀ L ∈ G, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ a ∈ B, a ∉ L) ∧
      ∀ i : Fin 4, ∃ p ∈ T, p ∈ L ∧
        ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
          color a = i ∧ color b = i ∧ color c = i ∧ color d = i ∧
          a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
          p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    s * G.card < T.card^2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1.H2 := by
  intro extract sparse s C q hs
  obtain ⟨N, bound⟩ := sparse (s * 4^16) C q (by positivity)
  refine ⟨N, ?_⟩
  intro T B W F size cap sub budget gen degree family
  let E (L : AffineSubspace ℝ ℝ²) := T.filter (fun p => p ∈ L)
  have edges (L) (hL : L ∈ F) : (E L).card = 4 ∧
      (E L : Set ℝ²).PairwiseDisjoint W ∧ ∀ p ∈ E L, (W p).card ≤ 4 := by
    obtain ⟨rich, avoids, disj⟩ := family L hL
    have eqset : (E L : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
      ext p
      simp [E, and_comm]
    refine ⟨?_, disj, ?_⟩
    · rw [← Set.ncard_coe_finset, eqset]
      exact rich.2
    · intro p hp
      obtain ⟨ht, hl⟩ := mem_filter.mp hp
      exact (gen p (mem_sdiff.mpr ⟨ht, fun hb => avoids p hb hl⟩)).2.1
  obtain ⟨color,G,hG,count,mono⟩ := extract F E W edges
  apply lt_of_le_of_lt (Nat.mul_le_mul_left s count)
  rw [← Nat.mul_assoc]
  apply bound T B color G size cap sub budget degree
  intro L hL
  obtain ⟨rich, avoids, _⟩ := family L (hG hL)
  refine ⟨rich, avoids, ?_⟩
  intro i
  obtain ⟨p,hp,colors⟩ := mono L hL i
  obtain ⟨ht,hl⟩ := mem_filter.mp hp
  obtain ⟨incl, _, a,ha,b,hb,c,hc,d,hd,sec⟩ :=
    gen p (mem_sdiff.mpr ⟨ht, fun h => avoids p h hl⟩)
  exact ⟨p,ht,hl,a,incl ha,b,incl hb,c,incl hc,d,incl hd,
    colors a ha, colors b hb, colors c hc, colors d hd, sec⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R1
