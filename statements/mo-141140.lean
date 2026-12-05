import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Does the topological Varopoulos algebra consist of functions that are continuous and Varopoulos norm bounded?

Source: https://mathoverflow.net/questions/141140

The factors are an arbitrary nonempty finite family of compact Hausdorff spaces. Membership
in the topological Varopoulos algebra means a countable sum of products of continuous
complex-valued factors with summable products of their supremum norms. The finite restriction condition asks
for a common upper bound for the projective norms on all products of finite subsets. On a finite
product, the projective norm is the infimum of the costs of exact finite decompositions, so the
bound is expressed using decompositions of cost at most the bound plus any positive error.
-/

open scoped BigOperators

namespace OMA.S_mo_141140

universe u

/-- The finite restrictions have uniformly bounded projective norms. -/
def BoundedFiniteRestrictions {n : ℕ} {X : Fin n → Type u}
    (f : ((i : Fin n) → X i) → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z : (i : Fin n) → Finset (X i)) (ε : ℝ), 0 < ε →
    ∃ (m : ℕ) (a : Fin m → (i : Fin n) → (Z i → ℂ)),
      (∀ z : (i : Fin n) → Z i, f (fun i => (z i : X i)) = ∑ k, ∏ i, a k i (z i)) ∧
      (∑ k, ∏ i, ‖a k i‖) ≤ C + ε

/-- Membership in the topological Varopoulos algebra, expressed by an absolutely summable
decomposition into products of continuous functions. -/
def TopologicalVaropoulos {n : ℕ} {X : Fin n → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    (f : ((i : Fin n) → X i) → ℂ) : Prop :=
  ∃ a : ℕ → (i : Fin n) → C(X i, ℂ),
    Summable (fun k => ∏ i, ‖a k i‖) ∧
    ∀ x, HasSum (fun k => ∏ i, a k i (x i)) (f x)

/-- The proposed equality between the topological algebra and the continuous functions with
uniformly bounded finite restriction norms. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ (X : Fin n → Type u)
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    (f : ((i : Fin n) → X i) → ℂ),
    TopologicalVaropoulos f ↔ Continuous f ∧ BoundedFiniteRestrictions f := by sorry

end OMA.S_mo_141140
