import Mathlib

/-!
# When every finitely generated module is cyclic

Dr. Evil, MathOverflow question 222706, and the answer by David Handelman.
https://mathoverflow.net/questions/222706

A rank-two free left module is a direct summand of the regular left module
exactly when every finitely generated left module is cyclic. Equivalently,
every finitely generated right module is cyclic. This gives the sufficient
condition in the answer for the torsion modules asked about in the question.
-/

namespace OMA.S_mo_222706

universe u

def AllFiniteCyclic (R : Type u) [Ring R] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
    ∃ m : M, Submodule.span R {m} = ⊤

theorem main : ∀ (R : Type u) [Ring R],
    (AllFiniteCyclic R ↔
      ∃ (p : R →ₗ[R] R × R) (s : R × R →ₗ[R] R), p.comp s = LinearMap.id) ∧
    (AllFiniteCyclic R ↔ AllFiniteCyclic Rᵐᵒᵖ) := by
  sorry

end OMA.S_mo_222706
