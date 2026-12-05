import Mathlib

/-!
# Principal circle bundles over compact homogeneous spaces

Ian Gershon Teixeira, MathOverflow question 454339 (CC BY-SA 4.0).
https://mathoverflow.net/questions/454339
Lean statement by @Abomination81.
-/

namespace OMA.S_mo_454339

open Set
open scoped Manifold ContDiff

/-- The space admits a continuous transitive action by some finite-dimensional
real Lie group. The acting group can depend on the space. -/
def LieHomogeneous (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (n : ℕ) (G : Type) (_ : Group G) (_ : TopologicalSpace G)
    (_ : T2Space G) (_ : SecondCountableTopology G)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) G) (_ : LieGroup (𝓡 n) ∞ G)
    (_ : MulAction G X), ContinuousSMul G X ∧ MulAction.IsPretransitive G X

/-- A principal circle bundle has local product charts over the base in which
the circle acts by multiplication on the second factor. Since the circle is
abelian, a principal right action is equivalently written as a left action. -/
def IsPrincipalCircleBundle {B E : Type} [TopologicalSpace B] [TopologicalSpace E]
    (π : E → B) [MulAction Circle E] : Prop :=
  Continuous π ∧ ContinuousSMul Circle E ∧
    (∀ (z : Circle) (e : E), π (z • e) = π e) ∧
    ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ φ : (π ⁻¹' U) ≃ₜ (U × Circle),
        (∀ e : π ⁻¹' U, ((φ e).1 : B) = π (e : E)) ∧
        ∀ (z : Circle) (e e' : π ⁻¹' U),
          (e' : E) = z • (e : E) → (φ e').2 = z * (φ e).2

/-- Is the total space of every principal circle bundle over a compact
homogeneous space itself homogeneous under some Lie group? The opening question
does not specify connectedness. Its list of one- and two-dimensional bases assumes
the base is connected, and we use that convention here. -/
theorem main : ∀ (B E : Type) [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
    [TopologicalSpace E] [T2Space E] (π : E → B) [MulAction Circle E],
    IsPrincipalCircleBundle π → LieHomogeneous B → LieHomogeneous E := by
  sorry

end OMA.S_mo_454339
