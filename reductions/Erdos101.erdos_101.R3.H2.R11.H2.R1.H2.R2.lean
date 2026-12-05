import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11_H2_R1

-- Reduction Erdos101.erdos_101.R3.H2.R11.H2.R1.H2.R2 of step Erdos101.erdos_101.R3.H2.R11.H2.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R2

open EuclideanGeometry Finset
open scoped Classical

/-- Averaging over four colors separates disjoint witness blocks on a
positive fraction of the edges. Each edge prescribes at most sixteen colors. -/
def H1 : Prop :=
  ∀ {α β ι : Type} (I : Finset ι) (E : ι → Finset α) (W : α → Finset β),
    (∀ i ∈ I, (E i).card ≤ 4 ∧ ((E i) : Set α).PairwiseDisjoint W ∧
      ∀ p ∈ E i, (W p).card ≤ 4) →
    ∃ color : β → Fin 4, ∃ J ⊆ I, I.card ≤ 4^16 * J.card ∧
      ∀ i ∈ J, ∃ label : α → Fin 4, Set.InjOn label (E i) ∧
        ∀ p ∈ E i, ∀ a ∈ W p, color a = label p

/-- Count lines with their witness blocks in separate anchor color classes. -/
def H2 : Prop :=
  ∀ s C q : ℕ, 0 < s → ∃ N : ℕ, ∀ (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (F : Finset (AffineSubspace ℝ ℝ²)), N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T \ B, W p ⊆ B ∧ (W p).card ≤ 4 ∧
      ∃ a ∈ W p, ∃ b ∈ W p, ∃ c ∈ W p, ∃ d ∈ W p,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    (∀ a ∈ B, B.card ≤ q * ((T \ B).filter
      (fun p => ∃ b ∈ B, a ≠ b ∧ p ∈ line[ℝ,a,b])).card) →
    (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ p ∈ B, p ∉ L) ∧
      ((T.filter (fun p => p ∈ L)) : Set ℝ²).PairwiseDisjoint W) →
    (∃ color : ℝ² → Fin 4, ∀ L ∈ F, ∃ label : ℝ² → Fin 4,
      Set.InjOn label (T.filter (fun p => p ∈ L)) ∧
      ∀ p ∈ T.filter (fun p => p ∈ L), ∀ a ∈ W p, color a = label p) →
    s * F.card < T.card ^ 2

private lemma secant_bound (T : Finset ℝ²) (cap : NonCollinearFor 5 (T : Set ℝ²))
    (a b : ℝ²) : (T.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  by_contra! large
  obtain ⟨S, hS, hfive⟩ := exists_subset_card_eq (show 5 ≤ _ from large)
  apply cap (S : Set ℝ²) (fun p hp => (mem_filter.mp (hS hp)).1) S.finite_toSet
    (by simpa using hfive)
  have col : Collinear ℝ (line[ℝ,a,b] : Set ℝ²) := by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
    refine ⟨b -ᵥ a, fun p hp => ?_⟩
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
    exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
  exact col.subset fun p hp => (mem_filter.mp (hS hp)).2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1.H2 := by
  intro extract sparse s C q hs
  obtain ⟨N, hN⟩ := sparse (s * 4^16) C q (by positivity)
  refine ⟨N, ?_⟩
  intro T B W F size cap sub budget gen deg lines
  let E (L : AffineSubspace ℝ ℝ²) := T.filter (fun p => p ∈ L)
  obtain ⟨color, J, hJ, count, good⟩ := extract F E W (by
    intro L hL
    obtain ⟨rich, avoids, disj⟩ := lines L hL
    obtain ⟨⟨a, _, b, _, _, he⟩, _⟩ := rich
    refine ⟨he ▸ secant_bound T cap a b, disj, ?_⟩
    intro p hp
    obtain ⟨ht, hl⟩ := mem_filter.mp hp
    exact (gen p (mem_sdiff.mpr ⟨ht, fun hb => avoids p hb hl⟩)).2.1)
  have bound := hN T B W J size cap sub budget gen deg
    (fun L hL => lines L (hJ hL)) ⟨color, good⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_left s count) (by simpa [Nat.mul_assoc] using bound)

end OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R2
