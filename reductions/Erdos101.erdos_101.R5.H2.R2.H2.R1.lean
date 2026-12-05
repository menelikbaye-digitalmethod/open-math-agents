import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2

/-! Two overlapping triples of components put all four marked points on the
same cubic. The parent's cubic bound then applies to the entire family. -/

-- Credit: @bennybuoy
namespace OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R5 (four_lines_finite line_through line_mem_four_of_subset)
open OMA.R_Erdos101_erdos_101_R5_H2_R2 (four_lines_le_three_of_deg_le_three)

/-- Discard lines meeting a linear component and pigeonhole the ordered
four-tuples of remaining irreducible factors. There are at most four points
per linear component and at most d to the fourth power factor tuples. -/
def H1 : Prop :=
  ∀ (d : ℕ) (c : ℝ), 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    (∀ p ∈ S, eval (fun i => p i) F = 0) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) → c * (S.card : ℝ)^2 ≤ A.card →
    ∃ G : Fin 4 → MvPolynomial (Fin 2) ℝ,
      (∀ i, Irreducible (G i) ∧ 2 ≤ (G i).totalDegree ∧ (G i).totalDegree ≤ d ∧ G i ∣ F) ∧
      ∃ B ⊆ A, δ * (S.card : ℝ)^2 ≤ (B.card : ℝ) ∧ 3 < B.card ∧
        ∀ L ∈ B, ∃ e : Fin 4 ≃ ↥(S.filter (fun p => p ∈ L)),
          ∀ i, eval (fun k => (e i).val k) (G i) = 0

/-- The nonlinear case of Elekes and Szabó's triple-line rigidity theorem
(Theorem 4.1 of On Triple Lines and Cubic Curves). Three nonlinear
irreducible components supported on one cubic must be associates. -/
def H2 : Prop :=
  ∀ (d : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    ∀ F G H : MvPolynomial (Fin 2) ℝ,
    (∀ P ∈ [F, G, H], Irreducible P ∧ 2 ≤ P.totalDegree ∧ P.totalDegree ≤ d) →
    ∀ B : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ)^2 ≤ B.card →
    (∀ L ∈ B, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ line[ℝ, x, y] = L ∧ z ∈ L ∧
      eval (fun k => x k) F = 0 ∧ eval (fun k => y k) G = 0 ∧ eval (fun k => z k) H = 0) →
    F.totalDegree ≤ 3 ∧ G ∣ F ∧ H ∣ F

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R2.H2 := by
  intro extract rigidity d c hc
  obtain ⟨δ, hδ, N₁, hextract⟩ := extract d c hc
  obtain ⟨N₂, hrigid⟩ := rigidity d δ hδ
  refine ⟨max N₁ N₂, ?_⟩
  intro S hN hcap F hF _ hd hzero
  by_contra! hdense
  let A := (four_lines_finite S).toFinset
  have hA (L) (hL : L ∈ A) := (four_lines_finite S).mem_toFinset.mp hL
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite S)] at hdense
  obtain ⟨G, hG, B, hBA, hBsize, hBfour, hwitness⟩ :=
    hextract S ((le_max_left ..).trans hN) hcap F hF hd hzero A hA hdense
  have triple (j : Fin 4) (h0 : 0 ≠ j) (h1 : 1 ≠ j) :
      (G 0).totalDegree ≤ 3 ∧ G 1 ∣ G 0 ∧ G j ∣ G 0 := by
    refine hrigid S ((le_max_right ..).trans hN) (G 0) (G 1) (G j) ?_ B hBsize ?_
    · intro P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl
      all_goals exact ⟨(hG _).1, (hG _).2.1, (hG _).2.2.1⟩
    · intro L hL
      obtain ⟨e, he⟩ := hwitness L hL
      have hm (i : Fin 4) := Finset.mem_filter.mp (e i).property
      have hinj : Function.Injective (fun i => (e i).val) := Subtype.val_injective.comp e.injective
      have hxy := hinj.ne (by decide : (0 : Fin 4) ≠ 1)
      exact ⟨_, (hm 0).1, _, (hm 1).1, _, (hm j).1, hxy, hinj.ne h0, hinj.ne h1,
        line_through (hA L (hBA hL)) (hm 0).2 (hm 1).2 hxy, (hm j).2, he 0, he 1, he j⟩
  obtain ⟨hcubic, hd₁, hd₂⟩ := triple 2 (by decide) (by decide)
  have hd₃ := (triple 3 (by decide) (by decide)).2.2
  have divides (i : Fin 4) : G i ∣ G 0 := by
    fin_cases i
    exacts [dvd_refl _, hd₁, hd₂, hd₃]
  let T := S.filter (fun p => eval (fun k => p k) (G 0) = 0)
  have hsub : B ⊆ (four_lines_finite T).toFinset := by
    intro L hL
    apply (four_lines_finite T).mem_toFinset.mpr
    apply line_mem_four_of_subset (Finset.filter_subset ..) (hA L (hBA hL))
    intro p hp
    obtain ⟨e, he⟩ := hwitness L hL
    obtain ⟨i, hi⟩ := e.surjective ⟨p, hp⟩
    obtain ⟨Q, hQ⟩ := divides i
    apply Finset.mem_filter.mpr
    refine ⟨(Finset.mem_filter.mp hp).1, ?_⟩
    have hi0 := he i
    rw [hi] at hi0
    rw [hQ, map_mul, hi0, zero_mul]
  have hcount := four_lines_le_three_of_deg_le_three (hG 0).1.ne_zero hcubic
    (S := T) (fun p hp => (Finset.mem_filter.mp hp).2)
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite T)] at hcount
  exact (Nat.not_lt_of_ge ((Finset.card_le_card hsub).trans hcount)) hBfour

end OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R1
