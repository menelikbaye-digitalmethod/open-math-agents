import OMAReductions.R_Erdos101_erdos_101_R7_H2_R3_H2_R1_H3_R2
import Mathlib
namespace OMAProof99732H1
open EuclideanGeometry
open scoped Classical
lemma l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_coe_finset] at h2
  exact h2

lemma l4_det {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L := by
  obtain ⟨⟨p, hp, q, hq, hpq, he⟩, -⟩ := h
  exact ⟨p, hp, q, hq, hpq, he⟩

/-- A fibre bound: points of `S` on a four-point line. -/
lemma fib4 {α : Type*} {S : Finset ℝ²} (s : Finset α) (g : α → ℝ²)
    (L : AffineSubspace ℝ ℝ²)
    (hg : ∀ x ∈ s, g x ∈ S ∧ g x ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hinj : Set.InjOn g s) : s.card ≤ 4 := by
  rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  · rw [← l4_four (hg x hx).2.2]
    exact Finset.card_le_card_of_injOn g
      (fun y hy => Finset.mem_filter.mpr ⟨(hg y hy).1, (hg y hy).2.1⟩) hinj

lemma line_eq_of_two {L : AffineSubspace ℝ ℝ²} {S : Finset ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨a, -, b, -, -, he⟩ := l4_det hL
  rw [← he]
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [he]; exact hp) (by rw [he]; exact hq) hpq


lemma other_point {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (a : ℝ²) : ∃ a' ∈ S, a' ∈ L ∧ a' ≠ a := by
  have h4 := l4_four hL
  have : 0 < ((S.filter (fun p => p ∈ L)).erase a).card := by
    have := Finset.pred_card_le_card_erase (s := S.filter (fun p => p ∈ L)) (a := a); omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp this
  exact ⟨x, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1,
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2, Finset.ne_of_mem_erase hx⟩

theorem main : OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R1_H3_R2.H1 := by
  intro ε hε W Y F f hY hf hF hFc
  classical
  let deg : ℝ² → ℕ := fun p => (F.filter (fun L => p ∈ L)).card
  have hdegle : ∀ p, deg p ≤ W.card := by
    intro p
    let g : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
      if h : ∃ a' ∈ W, a' ∈ L ∧ a' ≠ p then h.choose else 0
    have hg : ∀ L ∈ F.filter (fun L => p ∈ L), g L ∈ W ∧ g L ∈ L ∧ g L ≠ p := by
      intro L hL
      have h := other_point (hF L (Finset.mem_filter.mp hL).1).1 p
      have e : g L = h.choose := dif_pos h
      rw [e]
      exact h.choose_spec
    refine Finset.card_le_card_of_injOn g (fun L hL => (hg L hL).1) ?_
    intro L hL L' hL' h
    have hL1 := Finset.mem_filter.mp hL
    have hL2 := Finset.mem_filter.mp hL'
    calc L = line[ℝ, p, g L] :=
          (line_eq_of_two (hF L hL1.1).1 hL1.2 (hg L hL).2.1 (hg L hL).2.2.symm).symm
      _ = line[ℝ, p, g L'] := by rw [h]
      _ = L' := line_eq_of_two (hF L' hL2.1).1 hL2.2 (hg L' hL').2.1 (hg L' hL').2.2.symm
  have hsum : F.card ≤ ∑ p ∈ Y 0, deg p := by
    have e : ∑ p ∈ Y 0, deg p = ∑ L ∈ F, ((Y 0).filter (fun p => p ∈ L)).card := by
      simp only [deg, Finset.card_filter]
      exact Finset.sum_comm
    rw [e, Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro L hL
    obtain ⟨p, hp, hpL⟩ := (hF L hL).2 0
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpL⟩⟩
  have hsumR : (F.card : ℝ) ≤ ∑ p ∈ Y 0, (deg p : ℝ) := by exact_mod_cast hsum
  have hsplit := Finset.sum_filter_add_sum_filter_not (Y 0)
    (fun p => ε / 2 * (W.card : ℝ) ≤ (deg p : ℝ)) (fun p => (deg p : ℝ))
  have h1 : ∑ p ∈ (Y 0).filter (fun p => ε / 2 * (W.card : ℝ) ≤ (deg p : ℝ)), (deg p : ℝ) ≤
      (((Y 0).filter (fun p => ε / 2 * (W.card : ℝ) ≤ (deg p : ℝ))).card : ℝ) * W.card := by
    calc _ ≤ ∑ _p ∈ (Y 0).filter (fun p => ε / 2 * (W.card : ℝ) ≤ (deg p : ℝ)), (W.card : ℝ) :=
          Finset.sum_le_sum (fun p _ => by exact_mod_cast hdegle p)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ p ∈ (Y 0).filter (fun p => ¬ ε / 2 * (W.card : ℝ) ≤ (deg p : ℝ)), (deg p : ℝ) ≤
      (((Y 0).filter (fun p => ¬ ε / 2 * (W.card : ℝ) ≤ (deg p : ℝ))).card : ℝ) *
        (ε / 2 * W.card) := by
    calc _ ≤ ∑ _p ∈ (Y 0).filter (fun p => ¬ ε / 2 * (W.card : ℝ) ≤ (deg p : ℝ)),
          (ε / 2 * (W.card : ℝ)) :=
          Finset.sum_le_sum (fun p hp => le_of_lt (not_le.mp (Finset.mem_filter.mp hp).2))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : (((Y 0).filter (fun p => ¬ ε / 2 * (W.card : ℝ) ≤ (deg p : ℝ))).card : ℝ) ≤ W.card := by
    exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans (hY 0))
  have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ ε / 2 * W.card by positivity)
  refine ⟨(Y 0).filter (fun p => ε / 2 * (W.card : ℝ) ≤ (deg p : ℝ)), Finset.filter_subset _ _,
    ?_, fun p hp => (Finset.mem_filter.mp hp).2⟩
  rcases Nat.eq_zero_or_pos W.card with h0 | hpos
  · rw [h0]; simp
  · have hW : (0 : ℝ) < W.card := by exact_mod_cast hpos
    have h5 : ε / 2 * W.card * W.card ≤
        (((Y 0).filter (fun p => ε / 2 * (W.card : ℝ) ≤ (deg p : ℝ))).card : ℝ) * W.card := by
      nlinarith
    exact le_of_mul_le_mul_right h5 hW

end OMAProof99732H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R1_H3_R2.H1 := OMAProof99732H1.main
