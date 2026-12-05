import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R4

/-! Separate fully curve-supported quadruples from lines with one off-curve point. -/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ W : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
        4 ≤ (W.filter (fun p => p ∈ L ∧ eval (fun i => p i) F = 0)).card) →
      (A.card : ℝ) ≤ η * (W.card : ℝ) ^ 2

def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ W : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ) ^ 2 ≤ B.card →
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
        3 = (W.filter (fun p => p ∈ L ∧ eval (fun i => p i) F = 0)).card) →
      ∃ φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²), (∀ x ∈ W, (φ (1, x)).1 ≠ 0) ∧
        let ψ (x : ℝ²) : ℝ² := ((φ (1, x)).1)⁻¹ • (φ (1, x)).2
        ∃ T : Finset (W × W × W), ρ * (W.card : ℝ) ^ 2 ≤ T.card ∧
          (T : Set (W × W × W)).InjOn (fun e => line[ℝ, ψ (e.1 : ℝ²), ψ (e.2.1 : ℝ²)]) ∧
          (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
            line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ B ∧
            (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
          ∃ h s : ℝ² → ℝˣ, (∀ x ∈ W, s (ψ x) ≠ 1) ∧
            let X (x : W) : ℝ × ℝ² := ((h (ψ x) : ℝ), (h (ψ x) : ℝ) • ψ x)
            ∀ e ∈ T, X e.2.2 = (1 - (s (ψ e.1) : ℝ)) • X e.1 + (s (ψ e.1) : ℝ) • X e.2.1

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4.H2 := by
  intro sparse lift d η hη
  have hhalf : 0 < η / 2 := by positivity
  obtain ⟨N₁, hN₁⟩ := sparse d (η / 2) hhalf
  obtain ⟨ρ, hρ, N₂, hN₂⟩ := lift d (η / 2) hhalf
  refine ⟨ρ, hρ, max N₁ N₂, ?_⟩
  intro W hN hcap F hF hd B hdense hB
  let count (L : AffineSubspace ℝ ℝ²) :=
    (W.filter (fun p => p ∈ L ∧ eval (fun i => p i) F = 0)).card
  let A := B.filter (fun L => 4 ≤ count L)
  let C := B.filter (fun L => ¬ 4 ≤ count L)
  have ha := hN₁ W ((le_max_left _ _).trans hN) hcap F hF hd A (by
    intro L hL
    obtain ⟨hb, hc⟩ := Finset.mem_filter.mp hL
    exact ⟨(hB L hb).1, hc⟩)
  have hsum : A.card + C.card = B.card := Finset.card_filter_add_card_filter_not ..
  have hsumR : (A.card : ℝ) + C.card = B.card := by exact_mod_cast hsum
  have hc : η / 2 * (W.card : ℝ) ^ 2 ≤ C.card := by linarith
  obtain ⟨φ, hw, T, ht, hi, hm, hs⟩ :=
    hN₂ W ((le_max_right _ _).trans hN) hcap F hF hd C hc (by
      intro L hL
      obtain ⟨hb, hn⟩ := Finset.mem_filter.mp hL
      have hlo : 3 ≤ count L := (hB L hb).2
      exact ⟨(hB L hb).1, show 3 = count L by omega⟩)
  refine ⟨φ, hw, T, ht, hi, ?_, hs⟩
  intro e he
  obtain ⟨hxy, hxz, hyz, hline, hz⟩ := hm e he
  exact ⟨hxy, hxz, hyz, (Finset.mem_filter.mp hline).1, hz⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H2_R2
