import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R2

namespace OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H1_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/- Each marked line meets each other line at most once. Thus no fiber can
absorb more than |U| marks, and light fibers together absorb at most half
the required mass. -/
def H1 : Prop :=
  ∀ (η : ℝ), 0 < η → ∀ (U Q : Finset ℝ²) (f : ℝ² → ℝ²),
    η * (U.card : ℝ) ^ 2 ≤ Q.card →
    (∀ q ∈ Q, (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) →
    (∀ q ∈ Q, f q ∈ U ∧ q 1 = f q 0 * q 0 - f q 1) →
    ∃ T : Finset ℝ², T ⊆ U ∧ η / 2 * U.card ≤ T.card ∧
      ∀ a ∈ T, η / 2 * U.card ≤ (Q.filter (fun q => f q = a)).card

/- Inverse incidence question for an unweighted family of popular lines.
Frequency here counts all fourfold intersections, without any marking. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (U Q T : Finset ℝ²), N ≤ U.card → T ⊆ U → ε * U.card ≤ T.card →
    (∀ q : ℝ², (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
    (∀ q ∈ Q, (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) →
    (∀ a ∈ T, ε * U.card ≤ (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      c * U.card ≤ (T.filter (fun a => eval (fun i => a i) F = 0)).card

/- Disjoint fibers over the curve give at least c ε |U|² marked points.
Pair counting gives |Q| ≤ |U|². Samples entirely from these fibers
have a common nonzero coefficient vector in the matrix kernel. -/
def H3 : Prop :=
  ∀ (d : ℕ) (ε c : ℝ), 0 < ε → 0 < c → ∃ δ : ℝ, 0 < δ ∧
    ∀ (U Q T : Finset ℝ²) (f : ℝ² → ℝ²) (F : MvPolynomial (Fin 2) ℝ),
    (∀ q ∈ Q, (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) →
    (∀ a ∈ T, ε * U.card ≤ (Q.filter (fun q => f q = a)).card) →
    F ≠ 0 → F.totalDegree ≤ d →
    c * U.card ≤ (T.filter (fun a => eval (fun i => a i) F = 0)).card →
    let s := d + 1
    let I := Fin s × Fin s
    δ * (Q.card : ℝ) ^ (s * s) ≤
      (Finset.univ.filter (fun t : I → {q // q ∈ Q} =>
        (Matrix.of (fun i j : I =>
          (f (t i).val 0) ^ j.1.val * (f (t i).val 1) ^ j.2.val)).det = 0)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2.H1 := by
  intro hpop hcurve hsample η hη
  have hε : 0 < η / 2 := half_pos hη
  obtain ⟨d, c, hc, N, hfit⟩ := hcurve (η / 2) hε
  obtain ⟨δ, hδ, hdraw⟩ := hsample d (η / 2) c hε hc
  refine ⟨d + 1, Nat.succ_pos _, δ, hδ, N, ?_⟩
  intro U Q f hN hsize hcap hfour hf
  obtain ⟨T, hTU, hT, hfib⟩ := hpop η hη U Q f hsize hfour hf
  obtain ⟨F, hF, hd, hcount⟩ := hfit U Q T hN hTU hT hcap hfour (by
    intro a ha
    apply (hfib a ha).trans
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hq, he⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hq, he ▸ (hf q hq).2⟩)
  exact hdraw U Q T f F hfour hfib hF hd hcount

end OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H1_R2
