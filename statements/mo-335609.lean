import Mathlib

/-!
# Characterisation of representation-directed algebras

Source: https://mathoverflow.net/questions/335609
Credit: @romechenko

The indecomposables are the finite-dimensional modules. The hypothesis
on their endomorphism rings means that every endomorphism is scalar.
Representation-directedness means there is no nonempty cycle of nonzero
non-isomorphisms between indecomposables. The implication is stated for
arbitrary finite-dimensional algebras, which includes the question with
the extra representation-finite hypothesis.
-/

namespace OMA.S_mo_335609

open CategoryTheory

universe u

def FiniteIndecomposable (K : Type u) [Field K] {A : Type u} [Ring A] [Algebra K A]
    (M : ModuleCat.{u} A) : Prop :=
  Module.Finite K ((ModuleCat.restrictScalars (algebraMap K A)).obj M) ∧ Indecomposable M

def HasIndecomposableCycle (K A : Type u) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ n : ℕ, 0 < n ∧
    ∃ M : Fin (n + 1) → ModuleCat.{u} A,
      (∀ i, FiniteIndecomposable K (M i)) ∧
      Nonempty (M 0 ≅ M (Fin.last n)) ∧
      ∀ i : Fin n, ∃ f : M i.castSucc ⟶ M i.succ, f ≠ 0 ∧ ¬ IsIso f

theorem main :
    ∀ (K A : Type u) [Field K] [Ring A] [Algebra K A] [Module.Finite K A],
      (∀ M : ModuleCat.{u} A, FiniteIndecomposable K M →
        (∀ f : M ⟶ M, ∃ c : K, ∀ v : M, f v = (algebraMap K A c) • v) ∧
        ∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext M M i)) →
      ¬ HasIndecomposableCycle K A := by
  sorry

end OMA.S_mo_335609
