import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R1

/-! Counting popular exterior marks reduces curve capture to an unweighted secant problem. -/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- In a dense marked family, either the seed curve already captures many
marks or linearly many exterior points each receive linearly many marks. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ a : ℝ, 0 < a ∧ ∀ V S : Finset ℝ²,
    ∀ B : Finset (AffineSubspace ℝ ℝ²), δ * (V.card : ℝ) ^ 2 ≤ B.card →
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
    ∀ m : AffineSubspace ℝ ℝ² → ℝ², (∀ L ∈ B, m L ∈ V ∧ m L ∈ L) →
    a * (V.card : ℝ) ^ 2 ≤ (B.filter (fun L => m L ∈ S)).card ∨
    ∃ T ⊆ V, Disjoint T S ∧ a * (V.card : ℝ) ≤ T.card ∧
      ∀ p ∈ T, a * (V.card : ℝ) ≤ (B.filter (fun L => m L = p)).card

/-- An unweighted set of exterior points, each on many distinct four-point
secants through ambient zeros, has a large subset on a bounded-degree curve. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ a : ℝ, 0 < a → ∃ e : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ V T : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    T ⊆ V → a * (V.card : ℝ) ≤ T.card →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    (∀ p ∈ T, eval (fun i => p i) F ≠ 0) →
    (∀ p ∈ T, ∃ C : Finset (AffineSubspace ℝ ℝ²), a * (V.card : ℝ) ≤ C.card ∧
      ∀ L ∈ C, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        ∃ q ∈ V, q ∈ L ∧ eval (fun i => q i) F = 0) →
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
      c * (V.card : ℝ) ≤ (T.filter (fun p => eval (fun i => p i) G = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1.H2 := by
  intro hpop hsec d δ hδ
  obtain ⟨a, ha, pop⟩ := hpop δ hδ
  obtain ⟨e, c, hc, N, capture⟩ := hsec d a ha
  refine ⟨max d e, min a (c * a), lt_min ha (mul_pos hc ha), N, ?_⟩
  intro V hn hnc F hF hd B hB hlines m hm
  let S := V.filter (fun p => eval (fun i => p i) F = 0)
  rcases pop V S B hB (fun L hL => (hlines L hL).1) m hm with h | ⟨T, ht, hdis, hsize, hfreq⟩
  · refine ⟨F, hF, hd.trans (le_max_left ..), ?_⟩
    apply (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)).trans (h.trans ?_)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro L hL
    obtain ⟨hl, hp⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_filter.mpr ⟨hl, (Finset.mem_filter.mp hp).2⟩
  · obtain ⟨G, hG, he, hmass⟩ := capture V T hn hnc ht hsize F hF hd
      (fun p hp hz => Finset.disjoint_left.mp hdis hp (Finset.mem_filter.mpr ⟨ht hp, hz⟩))
      (by
        intro p hp
        refine ⟨B.filter (fun L => m L = p), hfreq p hp, ?_⟩
        intro L hL
        obtain ⟨hl, heq⟩ := Finset.mem_filter.mp hL
        exact ⟨heq ▸ (hm L hl).2, hlines L hl⟩)
    let U := T.filter (fun p => eval (fun i => p i) G = 0)
    have swap := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := U) (t := B) (fun p L => m L = p)
    change (∑ p ∈ U, (B.filter (fun L => m L = p)).card) =
      ∑ L ∈ B, (U.filter (fun p => m L = p)).card at swap
    refine ⟨G, hG, he.trans (le_max_right ..), ?_⟩
    calc
      _ ≤ (c * a) * (V.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)
      _ = (c * V.card) * (a * V.card) := by ring
      _ ≤ (U.card : ℝ) * (a * V.card) :=
        mul_le_mul_of_nonneg_right hmass (by positivity)
      _ = ∑ _p ∈ U, a * (V.card : ℝ) := by simp
      _ ≤ ∑ p ∈ U, ((B.filter (fun L => m L = p)).card : ℝ) := by
        exact Finset.sum_le_sum (fun p hp => hfreq p (Finset.mem_filter.mp hp).1)
      _ ≤ _ := by
        exact_mod_cast (show (∑ p ∈ U, (B.filter (fun L => m L = p)).card) ≤
            (B.filter (fun L => eval (fun i => m L i) G = 0)).card by
          rw [swap, Finset.card_filter]
          apply Finset.sum_le_sum
          intro L _
          by_cases hu : m L ∈ U
          · have hz := (Finset.mem_filter.mp hu).2
            rw [if_pos hz]
            apply Finset.card_le_one.mpr
            intro x hx y hy
            exact (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2
          · have hempty : U.filter (fun p => m L = p) = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro p hp
              obtain ⟨hpu, heq⟩ := Finset.mem_filter.mp hp
              exact hu (heq.symm ▸ hpu)
            rw [hempty, Finset.card_empty]
            exact Nat.zero_le _)

end OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R1
