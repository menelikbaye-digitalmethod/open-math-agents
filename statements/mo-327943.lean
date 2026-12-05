import Mathlib

/-!
Source: https://mathoverflow.net/questions/327943
Credit: @joaonevess

The question asks:
  Now, let us consider the nonlinear heat equation
  ∂ₜu(t,x) = Δu(t,x) - |u(t,x)|²
  and assume that there exist two smooth solutions u₁,u₂ with initial data
  u₁(0,x) = y₊ and u₂(0,x) = y₊ - y₋ respectively.
  Does this imply u₁(t,x) ≥ u₂(t,x)?

The sole posted answer proves the comparison by applying the parabolic
maximum principle to u₁-u₂ with zeroth-order coefficient u₁+u₂. Here that
principle is proved with exponential reweighting and a quadratic barrier.

Space is real Euclidean n-space and time is the nonnegative real half-line.
Smoothness is expressed by ContDiffOn on that time slab. The PDE holds
for positive times, with the initial values imposed separately at time
zero. Boundedness is uniform in time and space, as stipulated at the
start of the question. The Laplacian is the sum of the second spatial
derivatives along the standard orthonormal coordinate axes. The two
positive compactly supported smooth initial functions are read as
nonnegative everywhere, the usual convention for these test functions.
-/

namespace OMA.S_mo_327943

open Set
open scoped ContDiff

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def slab (n : ℕ) : Set (ℝ × Space n) := {p | 0 ≤ p.1}

noncomputable def lap {n : ℕ} (f : Space n → ℝ) (x : Space n) : ℝ :=
  ∑ i, iteratedDeriv 2 (fun s : ℝ => f (x + s • EuclideanSpace.basisFun (Fin n) ℝ i)) 0

noncomputable def timeDerivative {n : ℕ} (u : ℝ × Space n → ℝ) (t : ℝ) (x : Space n) : ℝ :=
  deriv (fun s : ℝ => u (s, x)) t

def IsBoundedSolution {n : ℕ} (u : ℝ × Space n → ℝ) : Prop :=
  ContDiffOn ℝ ∞ u (slab n) ∧
  (∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0, ∀ x, |u (t, x)| ≤ B) ∧
  (∀ t > 0, ∀ x, timeDerivative u t x = lap (fun y => u (t, y)) x - |u (t, x)|^2)

def NonnegativeTestFunction {n : ℕ} (f : Space n → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ ∀ x, 0 ≤ f x

theorem main : ∀ (n : ℕ) (yPlus yMinus : Space n → ℝ),
    NonnegativeTestFunction yPlus → NonnegativeTestFunction yMinus →
    ∀ (u₁ u₂ : ℝ × Space n → ℝ), IsBoundedSolution u₁ → IsBoundedSolution u₂ →
    (∀ x, u₁ (0, x) = yPlus x) → (∀ x, u₂ (0, x) = yPlus x - yMinus x) →
    ∀ t ≥ 0, ∀ x, u₂ (t, x) ≤ u₁ (t, x) := by
  sorry

end OMA.S_mo_327943
