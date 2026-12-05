import Mathlib

/-! # Domain of definition of a certain mapping
Source: https://mathoverflow.net/questions/407900 -/

namespace OMA.S_mo_407900
open Set

/-- For fixed target exponential branch `V`, admissibility means that the
composite of the source exponential and `f` lifts through that branch. -/
def Admissible {E F M : Type*} (e : E → M) (e' : F → M) (f : M → M)
    (V : Set F) (U : Set E) : Prop :=
  ∃ L : U → V, ∀ u : U, e' (L u : F) = f (e (u : E))

/-- On the flat circle of circumference `P`, at zero and with `f = id`,
the exponential is reduction modulo `P`. Branches are open injectivity
neighborhoods of zero in its tangent line. -/
def CircleDomain (P : ℝ) (U : Set ℝ) : Prop :=
  IsOpen U ∧ 0 ∈ U ∧ ∃ V : Set ℝ, IsOpen V ∧ 0 ∈ V ∧
    InjOn (fun t : ℝ => (t : AddCircle P)) V ∧
    Admissible (fun t : ℝ => (t : AddCircle P))
      (fun t : ℝ => (t : AddCircle P)) id V U

/-- A fixed inverse branch gives the preimage domain in the first clause.
Without choosing a branch there need not be a greatest domain, even on
flat circles for the identity diffeomorphism. -/
theorem main :
    (∀ {E F M : Type} (e : E → M) (e' : F → M) (f : M → M)
      (V : Set F), InjOn e' V →
      IsGreatest {U : Set E | Admissible e e' f V U} (e ⁻¹' (f ⁻¹' (e' '' V)))) ∧
    (∀ P : ℝ, 0 < P → ¬ ∃ U : Set ℝ, IsGreatest {U | CircleDomain P U} U) := by
  sorry
end OMA.S_mo_407900
