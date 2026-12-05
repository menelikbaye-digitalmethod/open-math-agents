import Mathlib

/-!
# MathOverflow 314570

Source: https://mathoverflow.net/questions/314570

Is there an acyclic quiver algebra with at least three simple
modules that is derived-invariant, meaning every quiver algebra
derived-equivalent to it is isomorphic to it? Comments treat only
the hereditary / `n`-Kronecker case with two simples, and do not
settle the question for three or more simples. There are no
answers. Over an algebraically closed field, acyclic quiver
algebras are the basic finite-dimensional algebras whose Ext-quiver
is acyclic; only that form of the existence question is formalized.
-/

open CategoryTheory Limits ModuleCat

namespace OMA.S_mo_314570

universe u

/-- An object that cannot be written as a nontrivial biproduct. -/
def IsIndecomposable {C : Type*} [Category* C] [Abelian C] (X : C) : Prop :=
  ¬ IsZero X ∧ ∀ (Y Z : C), Nonempty (X ≅ biprod Y Z) → IsZero Y ∨ IsZero Z

/-- A module is basic when it is a finite direct sum of pairwise
non-isomorphic indecomposable modules. -/
def IsBasicModule {A : Type u} [Ring A] (M : ModuleCat.{u} A) : Prop :=
  ∃ (n : ℕ) (S : Fin n → ModuleCat.{u} A),
    (∀ i, IsIndecomposable (S i)) ∧
      (∀ i j, i ≠ j → IsEmpty (S i ≅ S j)) ∧
        Nonempty (M ≅ ∐ S)

/-- The Ext-quiver of a finite-dimensional algebra is acyclic: there
is no cycle of simple modules with nonzero `Ext¹` between consecutive
ones. -/
def IsAcyclicExtQuiver {k A : Type u} [Field k] [Ring A] [Algebra k A]
    [EnoughProjectives (ModuleCat.{u} A)] : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (S : Fin n → ModuleCat.{u} A),
    (∀ i, Simple (S i)) →
      (∀ i, ¬ IsZero (((Ext k (ModuleCat.{u} A) 1).obj (.op (S i))).obj
        (S ⟨(i.1 + 1) % n, Nat.mod_lt _ ‹0 < n›⟩))) →
        False

/-- Two algebras are derived-equivalent when their derived categories
of left modules are equivalent. -/
def IsDerivedEquivalent (A B : Type u) [Ring A] [Ring B] : Prop :=
  letI := HasDerivedCategory.standard (ModuleCat.{u} A)
  letI := HasDerivedCategory.standard (ModuleCat.{u} B)
  Nonempty (DerivedCategory (ModuleCat.{u} A) ≌ DerivedCategory (ModuleCat.{u} B))

/-- Does there exist a basic finite-dimensional algebra with at least
three simple modules, acyclic Ext-quiver, and the property that every
basic finite-dimensional algebra derived-equivalent to it is
isomorphic to it? -/
theorem main :
    ∃ (k A : Type u) (_ : Field k) (_ : IsAlgClosed k) (_ : Ring A)
      (_ : Algebra k A) (_ : Module.Finite k A)
      (_ : EnoughProjectives (ModuleCat.{u} A)),
      IsBasicModule (ModuleCat.of A A) ∧
        IsAcyclicExtQuiver (k := k) (A := A) ∧
          (∃ (t : ℕ) (S : Fin t → ModuleCat.{u} A),
            3 ≤ t ∧
              (∀ i, Simple (S i)) ∧
                (∀ i j, i ≠ j → IsEmpty (S i ≅ S j)) ∧
                  (∀ (M : ModuleCat.{u} A), Simple M → ∃ i, Nonempty (M ≅ S i))) ∧
            ∀ (B : Type u) [Ring B] [Algebra k B] [Module.Finite k B],
              IsBasicModule (ModuleCat.of B B) →
                IsDerivedEquivalent A B →
                  Nonempty (A ≃ₐ[k] B) := by
  sorry

end OMA.S_mo_314570
