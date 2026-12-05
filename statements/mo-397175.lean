import Mathlib

/-!
# Schur-Weyl duality and denseness of unitaries
Source: https://mathoverflow.net/questions/397175
Credit: @Aryan-Poonacha
Does the statement still hold if V is not any unitary but is just dense in the set of all unitaries?
No separate mathematical ask is omitted. An orthonormal tensor basis identifies the indices with tuples.
The hypothesis is the all-unitary Schur–Weyl duality given in the question.
No accepted answer on 2026-11-29 UTC. Andreas Blass's comment supplies the continuity
argument, which the author endorses. The Lean formalization here is my own.
-/
namespace OMA.S_mo_397175

open scoped BigOperators

abbrev TensorOp (d k : ℕ) := Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ

def unitaries (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {V | V.conjTranspose * V = 1 ∧ V * V.conjTranspose = 1}

noncomputable def tensorPower {d : ℕ} (k : ℕ) (V : Matrix (Fin d) (Fin d) ℂ) :
    TensorOp d k := fun a b => ∏ r, V (a r) (b r)

noncomputable def permOp (d : ℕ) {k : ℕ} (σ : Equiv.Perm (Fin k)) : TensorOp d k := by
  classical
  exact fun a b => if a = b ∘ σ then 1 else 0

noncomputable def permSpan (d k : ℕ) : Submodule ℂ (TensorOp d k) :=
  Submodule.span ℂ (Set.range (permOp d (k := k)))

theorem main : ∀ (d k : ℕ) (A : TensorOp d k) (D : Set (unitaries d)), Dense D →
    ((∀ V : unitaries d, Commute A (tensorPower k V.val)) ↔ A ∈ permSpan d k) →
    ((∀ V ∈ D, Commute A (tensorPower k V.val)) ↔ A ∈ permSpan d k) := by
  sorry

end OMA.S_mo_397175
