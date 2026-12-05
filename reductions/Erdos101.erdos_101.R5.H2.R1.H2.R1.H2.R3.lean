import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R3

open EuclideanGeometry
open scoped Classical

-- Greedily selecting one point removes at most ten, including the point itself.
def H1 : Prop :=
  ∀ (W : Finset ℝ²) (f : Fin 3 → ℝ² → ℝ),
    (∀ i x, (W.filter (fun v => f i v = x)).card ≤ 4) →
    ∃ T ⊆ W, W.card ≤ 10 * T.card ∧ ∀ i, Set.InjOn (f i) (T : Set ℝ²)

-- On the selected subset, both coordinates and the radial slope distinguish points.
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ U T : Finset ℝ²,
    N ≤ U.card → T ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
    (∀ v ∈ T, 0 < v 0 ∧ 0 < v 1) →
    Set.InjOn (fun v : ℝ² => Real.log (v 0)) (T : Set ℝ²) →
    Set.InjOn (fun v : ℝ² => Real.log (v 1)) (T : Set ℝ²) →
    Set.InjOn (fun v : ℝ² => Real.log (v 1) - Real.log (v 0)) (T : Set ℝ²) →
    (∀ v ∈ T, ∃ S : Finset (AffineSubspace ℝ ℝ²), δ * (U.card : ℝ) ≤ S.card ∧
      ∀ L ∈ S, v ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
    (T.card : ℝ) < δ * (U.card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1.H2 := by
  intro extract sparse η hη
  obtain ⟨N, bound⟩ := sparse (η / 10) (by positivity)
  refine ⟨N, ?_⟩
  intro U W hN hWU hnc X Y Z _ _ _ _ _ _ hpos hx hy hz hdeg
  let f : Fin 3 → ℝ² → ℝ := ![fun v => Real.log (v 0), fun v => Real.log (v 1),
    fun v => Real.log (v 1) - Real.log (v 0)]
  obtain ⟨T, hTW, hcard, hinj⟩ := extract W f (by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz)
  have hsmall := bound U T hN (hTW.trans hWU) hnc
    (fun v hv => ⟨(hpos v (hTW hv)).1, (hpos v (hTW hv)).2.1⟩)
    (hinj 0) (hinj 1) (hinj 2) (by
      intro v hv
      obtain ⟨S, hS, hL⟩ := hdeg v (hTW hv)
      exact ⟨S, le_trans (mul_le_mul_of_nonneg_right (by linarith : η / 10 ≤ η)
        (Nat.cast_nonneg _)) hS, hL⟩)
  have hc : (W.card : ℝ) ≤ 10 * (T.card : ℝ) := by exact_mod_cast hcard
  linarith

end OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R3
