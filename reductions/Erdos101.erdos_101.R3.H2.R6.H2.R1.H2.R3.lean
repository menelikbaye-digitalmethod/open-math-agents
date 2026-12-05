import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R1

-- Reduction Erdos101.erdos_101.R3.H2.R6.H2.R1.H2.R3 of step Erdos101.erdos_101.R3.H2.R6.H2.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R3

open EuclideanGeometry Finset
open scoped Classical

/-- Bound the surviving four-point lines that avoid every original anchor. -/
def H1 : Prop :=
  let supported (G : Finset ℝ²) (p : ℝ²) : Prop :=
    p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∃ F : Finset ℝ², F ⊆ B ∧ F.card ≤ 12 ∧
      ¬ AlgebraicIndependent ℚ (fun z : {a : ℝ² // a ∈ F} × Fin 2 => z.1.val.ofLp z.2)) →
    (∀ p ∈ T, supported B p) →
    (∃ M : Finset (Finset ℝ² × AffineSubspace ℝ ℝ²), B.card < 256*s*(C+1)*M.card ∧
      (M : Set (Finset ℝ² × AffineSubspace ℝ ℝ²)).PairwiseDisjoint Prod.fst ∧ Set.InjOn Prod.snd (M : Set (Finset ℝ² × AffineSubspace ℝ ℝ²)) ∧
      ∀ e ∈ M, e.1 ⊆ B ∧ e.1.Nonempty ∧ e.1.card ≤ 16 ∧
        ∃ P ⊆ T, P.card = 4 ∧ (∀ p ∈ P, supported e.1 p) ∧
          e.2 ∈ linesWithPointsFor 4 (P : Set ℝ²) ∧
            ∀ a ∈ B, ∀ b ∈ B, a ≠ b → e.2 ≠ line[ℝ,a,b]) →
    ∃ D ⊆ B, 16 * s * (C + 1) * D.card ≤ B.card ∧
      ∀ U : Finset ℝ², B \ D ⊆ U → U ⊆ T → (∀ p ∈ U, supported (B \ D) p) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
            ∀ a ∈ B, a ∉ L) →
          4 * s * A.card < T.card ^ 2

/-- Four-point lines incident to a sparse anchor set have subquadratic count. -/
def H2 : Prop :=
  ∀ s C : ℕ, ∃ N : ℕ, ∀ T B U : Finset ℝ², N ≤ T.card →
    B.card ^ 2 ≤ C * T.card → U ⊆ T →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∃ a ∈ B, a ∈ L) →
      4 * s * A.card ≤ T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1.H2 := by
  classical
  intro avoid incident s C hs
  obtain ⟨n, hn⟩ := avoid s C hs
  obtain ⟨m, hm⟩ := incident s C
  refine ⟨max n m, ?_⟩
  intro T B hsize cap sub budget dep gen cert
  obtain ⟨D, hD, cost, sparse⟩ := hn T B ((le_max_left _ _).trans hsize)
    cap sub budget dep gen cert
  refine ⟨D, hD, cost, ?_⟩
  intro U hBU hUT hgen A hA
  let I := A.filter (fun L => ∃ a ∈ B, a ∈ L)
  have hi := hm T B U ((le_max_right _ _).trans hsize) budget hUT I (by
    intro L hL
    obtain ⟨ha, hit⟩ := mem_filter.mp hL
    exact ⟨(hA L ha).1, hit⟩)
  have ho := sparse U hBU hUT hgen (A \ I) (by
    intro L hL
    obtain ⟨ha, miss⟩ := mem_sdiff.mp hL
    exact ⟨(hA L ha).1, fun a hb hp => miss (mem_filter.mpr ⟨ha, a, hb, hp⟩)⟩)
  have hc := card_sdiff_add_card_eq_card (show I ⊆ A from filter_subset _ _)
  nlinarith only [hi, ho, congrArg (fun k : ℕ => 4 * s * k) hc]

end OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R3
