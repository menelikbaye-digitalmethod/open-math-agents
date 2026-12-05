import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1

/-! # Reduction of step R1.H2 (topological recognition) by dimension

The parent hypothesis H2 asks for topological recognition (a compact smooth n-manifold
homotopy equivalent to the standard n-sphere is homeomorphic to it) simultaneously for
n in SmoothTrueValues = {1, 2, 3, 5, 6, 12, 56, 61}. The mathematics is disjoint per
dimension range, so we split it into four separately provable statements with exactly
the parent shape:

- `H1` (dimensions one and two): classification of compact one- and two-manifolds
  (the circle case and Rado's theorem for surfaces).
- `H2` (dimension three): Perelman's theorem for simply connected closed 3-manifolds,
  with Moise smoothing uniqueness to transfer the topological statement.
- `H3` (dimensions five and six): Smale's h-cobordism theorem gives a smooth
  (hence topological) recognition.
- `H4` (dimensions twelve, fifty-six, sixty-one): Wang and Xu, Corollary 1.15,
  the exotic-sphere analysis of the Kervaire-Milnor computation.

`main` is a pure case dispatch on the dimension; all mathematical content of the parent
step lives in the four leaves, each of which is a self-contained recognition problem.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1

open Metric PoincareConjecture Set TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

/-- Recognition in dimensions one and two: classification of compact one- and
two-manifolds (the circle case and Rado's theorem for surfaces). -/
def H1 : Prop :=
  ∀ (n : ℕ), n ∈ ({1, 2} : Set ℕ) →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      [PathConnectedSpace M] [CompactSpace M] [SecondCountableTopology M],
      let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
      M ≃ₕ S → Nonempty (M ≃ₜ S)

/-- Recognition in dimension three: Perelman plus Moise smoothing uniqueness. -/
def H2 : Prop :=
  ∀ (n : ℕ), n ∈ ({3} : Set ℕ) →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      [PathConnectedSpace M] [CompactSpace M] [SecondCountableTopology M],
      let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
      M ≃ₕ S → Nonempty (M ≃ₜ S)

/-- Recognition in dimensions five and six: Smale's h-cobordism theorem. -/
def H3 : Prop :=
  ∀ (n : ℕ), n ∈ ({5, 6} : Set ℕ) →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      [PathConnectedSpace M] [CompactSpace M] [SecondCountableTopology M],
      let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
      M ≃ₕ S → Nonempty (M ≃ₜ S)

/-- Recognition in dimensions twelve, fifty-six and sixty-one: Wang and Xu,
Corollary 1.15 (Kervaire-Milnor exotic spheres). -/
def H4 : Prop :=
  ∀ (n : ℕ), n ∈ ({12, 56, 61} : Set ℕ) →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      [PathConnectedSpace M] [CompactSpace M] [SecondCountableTopology M],
      let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
      M ≃ₕ S → Nonempty (M ≃ₜ S)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1.H2 := by
  intro h1 h2 h3 h4 n hn M top haus charts smooth path compact countable S hequiv
  have hd : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 12 ∨ n = 56 ∨ n = 61 := by
    simpa [SmoothTrueValues] using hn
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 1 (by simp) M hequiv
  · exact h1 2 (by simp) M hequiv
  · exact h2 3 (by simp) M hequiv
  · exact h3 5 (by simp) M hequiv
  · exact h3 6 (by simp) M hequiv
  · exact h4 12 (by simp) M hequiv
  · exact h4 56 (by simp) M hequiv
  · exact h4 61 (by simp) M hequiv

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1
