import OMAReductions.R_Erdos101_erdos_101_R7_H2_R3_H2_R1

-- Reduction Erdos101.erdos_101.R7.H2.R3.H2.R1.H3.R2 of step Erdos101.erdos_101.R7.H2.R3.H2.R1.H3
-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R1_H3_R2

open EuclideanGeometry
open scoped Classical Finset

def H1 : Prop := ∀ (ε : ℝ), 0 < ε → ∀ (W : Finset ℝ²) (Y : Fin 4 → Finset ℝ²)
    (F : Finset (AffineSubspace ℝ ℝ²)) (f : ℝ² → ℝ),
    (∀ i, Y i ⊆ W) →
    (∀ p ∈ Y 0, ∀ q ∈ Y 1, f p < f q) →
    (∀ L ∈ F, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ ∀ i, ∃ p ∈ Y i, p ∈ L) →
    ε * (W.card : ℝ) ^ 2 ≤ F.card →
    ∃ P ⊆ Y 0, ε / 2 * (W.card : ℝ) ≤ P.card ∧
      ∀ p ∈ P, ε / 2 * (W.card : ℝ) ≤ (F.filter (fun L => p ∈ L)).card

def H2 : Prop := ∀ η c ε : ℝ, 0 < η → 0 < c → 0 < ε → ∃ N : ℕ,
    ∀ (U W B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (D : ℕ),
      N ≤ U.card → W ⊆ U → B ⊆ W → NonCollinearFor 5 (U : Set ℝ²) →
      ∀ (m : Fin 4 → ℝ) (C : Fin 4 → Finset ℝ), Function.Injective m →
        (∀ k, η * (U.card : ℝ) ≤ (C k).card ∧ 3 * (C k).card ≤ U.card ∧
          ∀ t ∈ C k, 3 ≤ (U.filter (fun q => q 1 = m k * q 0 + t)).card ∧
            (U.filter (fun q => q 1 = m k * q 0 + t)).card ≤ 4) →
        c * (U.card : ℝ) ≤ W.card → c * (W.card : ℝ) ≤ B.card →
        c * (W.card : ℝ) ≤ D → 3 * D ≤ W.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ ∀ k t,
          (U.filter (fun q => q ∈ L ∧ q 1 = m k * q 0 + t)).card ≤ 1) →
        (∀ p ∈ W, c * (W.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
        (∀ p ∈ B, D ≤ (A.filter (fun L => p ∈ L)).card ∧
          (A.filter (fun L => p ∈ L)).card < 2 * D) →
        ∀ (X : Finset ℝ²) (Y : Fin 4 → Finset ℝ²), X ⊆ W →
          (∀ k, Set.InjOn (fun p : ℝ² => p 1 - m k * p 0) (X : Set ℝ²)) →
          (∀ i, Y i ⊆ X) →
          (∀ i j, i < j → ∀ p ∈ Y i, ∀ q ∈ Y j,
            p 1 - m 0 * p 0 < q 1 - m 0 * q 0) →
          ∀ P ⊆ Y 0, ε * (W.card : ℝ) ≤ P.card →
            ∃ p ∈ P, ((A.filter (fun L => p ∈ L ∧ ∀ i, ∃ q ∈ Y i, q ∈ L)).card : ℝ)
              < ε * (W.card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R1.H3 := by
  intro extract sparse η c ε hη hc hε
  obtain ⟨N, bound⟩ := sparse η c (ε / 2) hη hc (half_pos hε)
  refine ⟨N, ?_⟩
  intro U W B A D hN hWU hBW h5 m C hm hC hW hB hD h3 hA hdeg hb X Y hX hi hY ho
  apply lt_of_not_ge
  intro dense
  let F := A.filter (fun L => ∀ i, ∃ q ∈ Y i, q ∈ L)
  obtain ⟨P, hP, many, rich⟩ := extract ε hε W Y F (fun p => p 1 - m 0 * p 0)
    (fun i => (hY i).trans hX) (ho 0 1 (by decide))
    (fun L hL => ⟨(hA L (Finset.mem_filter.mp hL).1).1, (Finset.mem_filter.mp hL).2⟩) dense
  obtain ⟨p, hp, few⟩ := bound U W B A D hN hWU hBW h5 m C hm hC hW hB hD h3 hA hdeg hb
    X Y hX hi hY ho P hP many
  have sub : F.filter (fun L => p ∈ L) ⊆
      A.filter (fun L => p ∈ L ∧ ∀ i, ∃ q ∈ Y i, q ∈ L) := by
    intro L hL
    obtain ⟨inF, onL⟩ := Finset.mem_filter.mp hL
    obtain ⟨inA, meets⟩ := Finset.mem_filter.mp inF
    exact Finset.mem_filter.mpr ⟨inA, onL, meets⟩
  exact few.not_ge ((rich p hp).trans (Nat.cast_le.mpr (Finset.card_le_card sub)))

end OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R1_H3_R2
