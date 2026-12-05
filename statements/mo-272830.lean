import Mathlib

/-!
# The exponential of the Lie group of smooth positive functions

Source: https://mathoverflow.net/questions/272830
Credit: @harryxo

The question asks whether the exponential of the current Lie group of positive
real-valued functions on a compact manifold is a global diffeomorphism.

Formalization notes:
* The Fréchet model uses smooth functions on an arbitrary compact smooth real
  manifold of finite dimension. The Lie algebra consists of smooth real-valued
  functions, and the group consists of the everywhere positive ones, with
  pointwise multiplication. The Lie group exponential is pointwise real
  exponentiation, as evaluation at each point is a smooth group homomorphism.
* Smoothness on these function spaces is expressed by the convenient curve
  criterion. By the smooth exponential law, a smooth curve of functions is a
  family whose evaluation is jointly smooth on `ℝ × M`. The positive functions
  form an open subset in the compact smooth topology, so they have the same
  curve criterion, with the positivity condition built in.
* `main` asserts a bijection given by pointwise exponentiation, such that both
  directions send smooth curves to smooth curves. A disproof would show that
  this fails on some compact smooth manifold.
-/

namespace OMA.S_mo_272830

open scoped ContDiff Manifold

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev SmoothFun (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M] :=
  { f : M → ℝ // ContMDiff (𝓘(ℝ, Model n)) (𝓘(ℝ, ℝ)) ∞ f }

abbrev PositiveFun (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M] :=
  { f : M → ℝ // ContMDiff (𝓘(ℝ, Model n)) (𝓘(ℝ, ℝ)) ∞ f ∧ ∀ x, 0 < f x }

/-- Joint smoothness of the evaluation of a real-parameter family. -/
def SmoothFamily (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M]
    (f : ℝ × M → ℝ) : Prop :=
  ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, Model n))) (𝓘(ℝ, ℝ)) ∞ f

theorem main : ∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓘(ℝ, Model n)) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M],
    ∃ e : SmoothFun n M ≃ PositiveFun n M,
      (∀ f x, (e f).val x = Real.exp (f.val x)) ∧
      (∀ c : ℝ → SmoothFun n M,
        SmoothFamily n M (fun p => (c p.1).val p.2) →
        SmoothFamily n M (fun p => (e (c p.1)).val p.2)) ∧
      (∀ c : ℝ → PositiveFun n M,
        SmoothFamily n M (fun p => (c p.1).val p.2) →
        SmoothFamily n M (fun p => (e.symm (c p.1)).val p.2)) := by
  sorry

end OMA.S_mo_272830
