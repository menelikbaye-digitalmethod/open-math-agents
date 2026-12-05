import Mathlib

/-! # Is there such a thing as a symplectic length? (MathOverflow 496114)
Reading taken: main states that L_c > 0 for every compact symplectic manifold of dimension 2k (k positive)
and every smooth non-constant path c on [0,1].
* A symplectic manifold is a Hausdorff, second countable space with an atlas into R^(2k) whose
  transition maps are smooth and preserve the standard symplectic form (equivalent by Darboux).
* A symplectic ball is the image of an injective symplectic map from the open Euclidean ball of
  radius r > 0 in R^(2k). Its symplectic volume is the Lebesgue volume of that ball
  (normalisation omega^k / k!; another constant factor would not affect positivity).
* L_c is the infimum, over finite covers of c([0,1]) by such balls, of the sum of vol^(1/(2k)).
-/

namespace OMA.S_mo_496114

open scoped Manifold ContDiff

/-- Coordinates of R^(2k): the pair (i, false) is x_i and (i, true) is y_i. -/
abbrev E (k : ℕ) := Fin k × Bool → ℝ

/-- The standard symplectic form. -/
def form {k : ℕ} (u v : E k) : ℝ :=
  ∑ i : Fin k, (u (i, false) * v (i, true) - u (i, true) * v (i, false))

/-- Smooth maps on s whose derivative preserves the standard form. -/
def IsSymplecticOn {k : ℕ} (f : E k → E k) (s : Set (E k)) : Prop :=
  ContDiffOn ℝ ∞ f s ∧ ∀ x ∈ s, ∀ u v, form (fderiv ℝ f x u) (fderiv ℝ f x v) = form u v

/-- The open Euclidean ball of radius r centred at the origin. -/
def stdBall (k : ℕ) (r : ℝ) : Set (E k) := {x | ∑ j, x j ^ 2 < r ^ 2}

/-- A symplectic embedding of the ball of radius r into M. -/
def IsSymplecticBall {k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E k) M]
    (r : ℝ) (φ : E k → M) : Prop :=
  0 < r ∧ Set.InjOn φ (stdBall k r) ∧ ContinuousOn φ (stdBall k r) ∧
    ∀ e ∈ atlas (E k) M, IsSymplecticOn (fun x => e (φ x)) (stdBall k r ∩ φ ⁻¹' e.source)

/-- The values of the sum over all finite covers of the path by symplectic balls. -/
def coverSums (k : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (E k) M]
    (c : ℝ → M) : Set ℝ :=
  {L | ∃ (N : ℕ) (r : Fin N → ℝ) (φ : Fin N → E k → M),
    (∀ i, IsSymplecticBall (r i) (φ i)) ∧
    c '' Set.Icc 0 1 ⊆ ⋃ i, φ i '' stdBall k (r i) ∧
    L = ∑ i, (MeasureTheory.volume (stdBall k (r i))).toReal ^ ((2 * k : ℝ)⁻¹)}

theorem main : ∀ (k : ℕ), 0 < k →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
      [ChartedSpace (E k) M],
    (∀ e ∈ atlas (E k) M, ∀ e' ∈ atlas (E k) M,
      IsSymplecticOn (fun x => e' (e.symm x)) (e.symm.trans e').source) →
    ∀ c : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E k) ∞ c (Set.Icc 0 1) →
    (∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, c s ≠ c t) →
    0 < sInf (coverSums k c) := by
  sorry

end OMA.S_mo_496114
