import Mathlib

/-!
# semigroups acting as continuous functions on regular rooted trees

Source: https://mathoverflow.net/questions/53847
Credit: @marcusbuffett
-/

namespace OMA.S_mo_53847

open scoped BigOperators

/-- A rooted unit star with one edge per element of A. For finite A, the
subspace topology is the edge-length topology of this regular rooted tree. -/
def UnitStar (A : Type*) [DecidableEq A] : Set (A → ℝ) :=
  {v | ∃ a : A, ∃ t ∈ Set.Icc (0 : ℝ) 1, v = Pi.single a t}

def StarVertex {A : Type*} [DecidableEq A] (v : A → ℝ) : Prop :=
  v = 0 ∨ ∃ a : A, v = Pi.single a 1

def ActsFaithfully {S T : Type*} [Semigroup S] [TopologicalSpace T] (root : T)
    (vertices : Set T) : Prop :=
  ∃ F : S → C(T, T), Function.Injective F ∧
    (∀ s t, F (s * t) = (F s).comp (F t)) ∧
    (∀ s, F s root = root ∧ Set.MapsTo (F s) vertices vertices)

instance : Semigroup (Set (ℕ → ℝ)) where
  mul a _ := a
  mul_assoc _ _ _ := rfl

theorem main :
    (∀ (T : Type*) [MetricSpace T] [TopologicalSpace.SeparableSpace T] (r : T) (V : Set T),
      ¬ ActsFaithfully (S := Set (ℕ → ℝ)) r V) ∧
    (∀ (S : Type*) [Semigroup S] [Fintype (WithOne S)] [DecidableEq (WithOne S)],
      ∃ r : UnitStar (WithOne S), r.val = 0 ∧
        ActsFaithfully (S := S) r {v | StarVertex v.val}) := by
  sorry

end OMA.S_mo_53847
