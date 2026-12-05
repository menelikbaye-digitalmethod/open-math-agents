import OMAReductions.R_Erdos101_erdos_101_R7_H2_R3_H2_R1

/-! Reduce transversal-line density to counting triangles with three distinct side lines. -/
namespace OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R1_H3_R1

open EuclideanGeometry
open scoped Classical Finset

/- A triangle is specified by its ordered corners. Its three sides must
come from different edges, excluding triangles internal to a single edge. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ,
    ∀ (α β : Type) (W : Finset α) (T : Finset β) (e : β → Finset α), M ≤ W.card →
      (∀ a ∈ T, e a ⊆ W ∧ (e a).card = 4) →
      (∀ a ∈ T, ∀ b ∈ T, ∀ p ∈ e a, ∀ q ∈ e a, p ≠ q → p ∈ e b → q ∈ e b → a = b) →
      ε * (W.card : ℝ) ^ 2 ≤ T.card →
      ∃ S : Finset (α × α × α), δ * (W.card : ℝ) ^ 3 ≤ S.card ∧
        ∀ v ∈ S,
          ∃ a ∈ T, ∃ b ∈ T, ∃ d ∈ T, a ≠ b ∧ b ≠ d ∧ d ≠ a ∧
            v.1 ≠ v.2.1 ∧ v.2.1 ≠ v.2.2 ∧ v.2.2 ≠ v.1 ∧
            v.1 ∈ e a ∧ v.2.1 ∈ e a ∧ v.2.1 ∈ e b ∧ v.2.2 ∈ e b ∧
            v.2.2 ∈ e d ∧ v.1 ∈ e d

/- Bound ordered triangles whose three side lines all meet the four strips.
The vertices are counted only once, independently of the witnesses. -/
def H2 : Prop :=
  ∀ η c δ : ℝ, 0 < η → 0 < c → 0 < δ → ∃ N : ℕ,
    ∀ (U W : Finset ℝ²) (T : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ U.card → W ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
      ∀ (m : Fin 4 → ℝ) (C : Fin 4 → Finset ℝ), Function.Injective m →
        (∀ k, η * (U.card : ℝ) ≤ (C k).card ∧ 3 * (C k).card ≤ U.card ∧
          ∀ t ∈ C k, 3 ≤ (U.filter (fun q => q 1 = m k * q 0 + t)).card ∧
            (U.filter (fun q => q 1 = m k * q 0 + t)).card ≤ 4) →
        c * (U.card : ℝ) ≤ W.card →
        ∀ (X : Finset ℝ²) (Y : Fin 4 → Finset ℝ²), X ⊆ W →
          (∀ k, Set.InjOn (fun p : ℝ² => p 1 - m k * p 0) (X : Set ℝ²)) →
          (∀ i, Y i ⊆ X) →
          (∀ i j, i < j → ∀ p ∈ Y i, ∀ q ∈ Y j,
            p 1 - m 0 * p 0 < q 1 - m 0 * q 0) →
          (∀ L ∈ T, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ ∀ i, ∃ p ∈ Y i, p ∈ L) →
          let e (L : AffineSubspace ℝ ℝ²) := W.filter (fun p => p ∈ L)
          ∀ S : Finset (ℝ² × ℝ² × ℝ²), (∀ v ∈ S,
            ∃ a ∈ T, ∃ b ∈ T, ∃ d ∈ T, a ≠ b ∧ b ≠ d ∧ d ≠ a ∧
              v.1 ≠ v.2.1 ∧ v.2.1 ≠ v.2.2 ∧ v.2.2 ≠ v.1 ∧
              v.1 ∈ e a ∧ v.2.1 ∈ e a ∧ v.2.1 ∈ e b ∧ v.2.2 ∈ e b ∧
              v.2.2 ∈ e d ∧ v.1 ∈ e d) → (S.card : ℝ) < δ * (W.card : ℝ) ^ 3

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R1.H3 := by
  rintro many few η c ε hη hc hε
  obtain ⟨δ, hδ, M, triangles⟩ := many ε hε
  obtain ⟨N, bound⟩ := few η c δ hη hc hδ
  refine ⟨max N ⌈(M : ℝ) / c⌉₊, ?_⟩
  intro U W B A D hN hWU hBW h5 m C hm hC hW hB hD h3D hA hdeg hbucket X Y hX hi hY ho
  let T := A.filter (fun L => ∀ i, ∃ p ∈ Y i, p ∈ L)
  let e (L : AffineSubspace ℝ ℝ²) := W.filter (fun p => p ∈ L)
  have rich (L) (h : L ∈ T) := (hA L (Finset.mem_filter.mp h).1).1
  have unique (a) (ha : a ∈ T) (b) (hb : b ∈ T) (p) (hp : p ∈ e a)
      (q) (hq : q ∈ e a) (hne : p ≠ q) (hp' : p ∈ e b) (hq' : q ∈ e b) : a = b := by
    have through := fun (L) (hL : L ∈ T) (u : p ∈ e L) (v : q ∈ e L) =>
      R_Erdos101_erdos_101_R7.line_through (rich L hL)
        (Finset.mem_filter.mp u).2 (Finset.mem_filter.mp v).2 hne
    exact (through a ha hp hq).symm.trans (through b hb hp' hq')
  apply lt_of_not_ge
  intro dense
  have hsize : M ≤ W.card := by
    have hu : (M : ℝ) / c ≤ U.card := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
    exact Nat.cast_le.mp (((div_le_iff₀ hc).mp hu).trans (by simpa [mul_comm] using hW))
  obtain ⟨S, lower, witness⟩ := triangles _ _ W T e hsize (fun a ha => ⟨Finset.filter_subset _ _,
    R_Erdos101_erdos_101_R7.four_points (rich a ha)⟩) unique dense
  have upper := bound U W T ((le_max_left _ _).trans hN) hWU h5 m C hm hC hW X Y hX hi hY ho
    (fun L h => ⟨rich L h, (Finset.mem_filter.mp h).2⟩) S witness
  exact upper.not_ge lower

end OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R1_H3_R1
