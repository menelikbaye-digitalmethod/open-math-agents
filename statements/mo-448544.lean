import Mathlib

/-!
# Bounded gradient descent iterates vs. finite length, for non-definable convex functions

Source: https://mathoverflow.net/questions/448544
-- Credit: @max-otc

Josz's theorem says that, for a definable differentiable `f : ℝⁿ → ℝ` with locally Lipschitz
gradient, the following are equivalent: (1) from every initial point, gradient descent iterates
with arbitrary step sizes `α_k ∈ [0, ᾱ]` stay bounded; (2) bounded gradient flow solutions;
(3) for every bounded set `X` of initial points, there are `ᾱ, c > 0` such that all iterates
started in `X` have total length `∑_{k ≥ 1} ‖x_{k+1} - x_k‖ ≤ c`.

The asker conjectures that, without definability, `1 ⟹ 3` can fail even for a smooth convex
function (built by prescribing level sets as in Bolte–Pauwels). The claim stated here is that
conjecture: there exist `n` and a convex differentiable `f : ℝⁿ → ℝ` with locally Lipschitz
gradient satisfying (1) but not (3). The answer refutes this: discrete trajectories of convex
functions have finite length, so no counterexample exists among convex functions.

Conventions: iterates are `x (k+1) = x k - α k • gradient f (x k)`, with `α k ∈ [0, ᾱ]` arbitrary.
The series in (3) is expressed by its partial sums being bounded by `c`.
-/

namespace OMA.S_mo_448544

/-- `x` is a gradient descent sequence for `f` with step sizes `α` bounded in `[0, ᾱ]`. -/
def IsGDSeq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (ᾱ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) : Prop :=
  (∀ k, α k ∈ Set.Icc (0 : ℝ) ᾱ) ∧ ∀ k, x (k + 1) = x k - α k • gradient f (x k)

/-- Statement 1: from every initial point, iterates are bounded for some `ᾱ > 0`. -/
def Stmt1 {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x0 : EuclideanSpace ℝ (Fin n), ∃ ᾱ : ℝ, 0 < ᾱ ∧ ∃ c : ℝ, 0 < c ∧
    ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ),
      x 0 = x0 → IsGDSeq f ᾱ x α → ∀ k, ‖x k‖ ≤ c

/-- Statement 3: uniformly bounded length of iterates started in any bounded set. -/
def Stmt3 {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ X : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded X →
    ∃ ᾱ : ℝ, 0 < ᾱ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ),
        x 0 ∈ X → IsGDSeq f ᾱ x α →
          ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, ‖x (k + 1) - x k‖ ≤ c

theorem main :
    ∃ n : ℕ, ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧ LocallyLipschitz (gradient f) ∧
      Stmt1 f ∧ ¬ Stmt3 f := by
  sorry

end OMA.S_mo_448544
