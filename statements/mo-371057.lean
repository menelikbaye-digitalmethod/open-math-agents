import Mathlib

/-!
# Can this function be minimized?

Source: https://mathoverflow.net/questions/371057
Credit: @xor2k

The question (MathOverflow 371057) reads:
  Let X be a locally convex TVS, and let A and B be convex and compact subsets of X with
  A ⊂ B. Let f: A × B → [0,∞] have the following properties:
  (1) For all b ∈ B, f(·, b) is lower semicontinuous.
  (2) For all b ∈ B, f(·, b) is convex.
  (3) For all a ∈ A, f(a, ·) is continuous.
  (4) For all a ∈ A, the function f(a, ·) is minimized uniquely at a, i.e. f(a,a) < f(a,b)
  for all b ≠ a.
  Does it follow that for all b ∈ B, the function g_b: A → [0,∞] defined by
  g_b(a) = f(a,b) - f(a,a) attains a minimum?

What is stated: `main` is the answer YES to this question.

Reading choices:
* X is a real topological vector space that is locally convex and, in addition, Hausdorff
  (`T2Space`); the extra Hausdorff hypothesis only weakens `main`.
* A is assumed nonempty (for A empty no function on A attains a minimum, a degenerate case
  the asker plainly does not mean); this also only weakens `main`.
* f is a function on X × X with values in [0,∞] = `ℝ≥0∞`; only its values on A × B enter
  the hypotheses and the conclusion, so this is the same as a function on A × B.
* (1) is lower semicontinuity of f(·, b) on A (`LowerSemicontinuousOn`), (3) is continuity
  of f(a, ·) on B (`ContinuousOn`), both for the subspace topologies; [0,∞] carries its
  usual order topology.
* (2) is the usual convexity of a [0,∞]-valued function on the convex set A, with the
  convention 0 · ∞ = 0 of `ℝ≥0∞` (see `ConvexOnENN`).
* g_b(a) = f(a,b) - f(a,a) is the subtraction of `ℝ≥0∞`; by (4) the value f(a,a) is finite
  whenever B has a point other than a, so this is the ordinary difference (∞ when
  f(a,b) = ∞).
* g_b attains a minimum: some a ∈ A has g_b(a) ≤ g_b(a') for all a' ∈ A.
-/

open scoped ENNReal

namespace OMA.S_mo_371057

/-- Convexity of a `[0,∞]`-valued function `φ` on a convex set `s`:
`φ (t x + (1 - t) y) ≤ t φ x + (1 - t) φ y` for `x, y ∈ s` and `0 ≤ t ≤ 1`. -/
def ConvexOnENN {X : Type} [AddCommGroup X] [Module ℝ X] (s : Set X) (φ : X → ℝ≥0∞) :
    Prop :=
  Convex ℝ s ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    φ (t • x + (1 - t) • y) ≤ ENNReal.ofReal t * φ x + ENNReal.ofReal (1 - t) * φ y

/-- The answer YES: under (1) to (4), for every b ∈ B the function
g_b(a) = f(a,b) - f(a,a) attains a minimum on A. -/
theorem main : ∀ (X : Type) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X]
    (A B : Set X) (f : X → X → ℝ≥0∞),
    Convex ℝ A → IsCompact A → A.Nonempty → Convex ℝ B → IsCompact B → A ⊆ B →
    (∀ b ∈ B, LowerSemicontinuousOn (fun a => f a b) A) →
    (∀ b ∈ B, ConvexOnENN A (fun a => f a b)) →
    (∀ a ∈ A, ContinuousOn (fun b => f a b) B) →
    (∀ a ∈ A, ∀ b ∈ B, b ≠ a → f a a < f a b) →
    ∀ b ∈ B, ∃ a ∈ A, ∀ a' ∈ A, f a b - f a a ≤ f a' b - f a' a' := by
  sorry

end OMA.S_mo_371057
