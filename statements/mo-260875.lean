import Mathlib

/-!
# Finitistic dimension equal to cofinistic dimension for QF-3?

Source: https://mathoverflow.net/questions/260875 (Mare, 29 January 2017)
Credit: @sobrien032

> Is the finitistic dimension of $A$ equal to the finitistic dimension of the opposite algebra $A^{op}$?

`main` states the affirmative claim for every finite-dimensional algebra over a field.

Conventions:
* Algebras are associative and unital, with arbitrary base field. The regular module is the
  left module `A`, and `QF3` says it admits a monomorphism into a projective and injective module.
* In the standard finite-dimensional representation-theory convention, `findim` uses finitely
  generated left modules, equivalently modules finite-dimensional over the base field.
  Applying the same definition to `Aᵐᵒᵖ` uses right modules over `A`.
* Mathlib's `projectiveDimension` lives in `WithBot ℕ∞`, assigns bottom to the zero module,
  and assigns top to infinite projective dimension. The supremum ranges over the finite
  projective dimensions, with a floor of zero and with an unbounded supremum equal to top.
* The motivation about random tests is background and imposes no additional hypothesis.
-/

namespace OMA.S_mo_260875

open CategoryTheory

universe u

def QF3 (A : Type u) [Ring A] : Prop :=
  ∃ I : ModuleCat.{u} A, Projective I ∧ Injective I ∧
    ∃ f : ModuleCat.of A A ⟶ I, Mono f

noncomputable def findim (A : Type u) [Ring A] : WithBot ℕ∞ :=
  max 0 (⨆ (M : ModuleCat.{u} A) (_ : Module.Finite A M)
    (_ : projectiveDimension M ≠ ⊤), projectiveDimension M)

theorem main : ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A]
    [FiniteDimensional K A], QF3 A → findim A = findim Aᵐᵒᵖ := by
  sorry

end OMA.S_mo_260875
