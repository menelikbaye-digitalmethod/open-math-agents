import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R2_H3_R3

-- Reduction Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R2.H3.R3.H4.R1 of step Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R2.H3.R3.H4
-- Credit: @survexman

/-!
# Four-point lines on a bounded-degree curve: isolating the Elekes–Szabó core

`H1` is the clean incidence statement: for a finite set `S` of regular real points of a plane
curve `F = 0` of degree at most `d`, no five collinear, the four-point lines of `S` that are not
contained in the curve number at most `ε * |S|^2` once `|S|` is large. Compared to the step it
drops the three unused premises, the lower bound `4 ≤ deg F`, the tangency condition, and the
slack parameter `n` (it is stated in `|S|` itself). It follows from the Raz–Sharir–de Zeeuw form
of the Elekes–Szabó theorem (collinear triples on three constant-degree curves are
`O(n^(11/6))` unless their union is a line or a cubic): a regular point lies on exactly one
component, line components carry at most four points of `S`, and four points of a non-component
line always include a triple whose components do not form a line or cubic.

`H2` is the trivial pair count for four-point lines, which covers small `S`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R2_H3_R3_H4_R1

open EuclideanGeometry MvPolynomial OMA.R_Erdos101_erdos_101_R1
open scoped Classical Finset Polynomial
open scoped BigOperators

/-- Elekes–Szabó core: few four-point lines not contained in a bounded-degree curve. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
  NonCollinearFor 5 (S : Set ℝ²) →
  ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
  (∀ p ∈ S, eval (fun i => p i) F = 0 ∧
    (eval (fun i => p i) (pderiv 0 F) ≠ 0 ∨ eval (fun i => p i) (pderiv 1 F) ≠ 0)) →
  ∀ A : Finset (AffineSubspace ℝ ℝ²),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    ∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) F ≠ 0) →
  (A.card : ℝ) ≤ ε * (S.card : ℝ)^2

/-- Pair count: each four-point line is spanned by 12 ordered pairs of points of `S`. -/
def H2 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  12 * A.card ≤ S.card * S.card - S.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R2_H3_R3.H4 := by
  intro h1 h2 _ _ _ Regular tangent Good d ε hε
  obtain ⟨N0, hN0⟩ := h1 d ε hε
  refine ⟨N0 + ⌈(N0 : ℝ) / ε⌉₊, fun n hn S hSn h5 F hF0 hF4 hFd hFS A hA => ?_⟩
  have hSn' : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  by_cases hc : N0 ≤ S.card
  · have h := hN0 S hc h5 F hF0 hFd hFS A (fun L hL => ⟨(hA L hL).1, (hA L hL).2.1⟩)
    have hsq : (S.card : ℝ)^2 ≤ (n : ℝ)^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hSn' 2
    calc (A.card : ℝ) ≤ ε * (S.card : ℝ)^2 := h
      _ ≤ ε * (n : ℝ)^2 := mul_le_mul_of_nonneg_left hsq hε.le
  · have h12 := h2 S A (fun L hL => (hA L hL).1)
    have hlt : S.card ≤ N0 := by omega
    have hAN : A.card ≤ N0 * N0 := by
      have h3 : S.card * S.card ≤ N0 * N0 := Nat.mul_le_mul hlt hlt
      omega
    have hAN' : (A.card : ℝ) ≤ (N0 : ℝ) * (N0 : ℝ) := by exact_mod_cast hAN
    have hN0n : (N0 : ℝ) ≤ (n : ℝ) := by
      have : N0 ≤ n := by omega
      exact_mod_cast this
    have hceil : (N0 : ℝ) / ε ≤ (n : ℝ) := by
      have h4 : ⌈(N0 : ℝ) / ε⌉₊ ≤ n := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h4)
    have hεn : (N0 : ℝ) ≤ ε * (n : ℝ) := by
      rw [div_le_iff₀ hε] at hceil
      linarith
    have hN0nn : (0 : ℝ) ≤ (N0 : ℝ) := Nat.cast_nonneg N0
    calc (A.card : ℝ) ≤ (N0 : ℝ) * (N0 : ℝ) := hAN'
      _ ≤ (ε * (n : ℝ)) * (n : ℝ) := mul_le_mul hεn hN0n hN0nn (by positivity)
      _ = ε * (n : ℝ)^2 := by ring

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R2_H3_R3_H4_R1
