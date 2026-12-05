import Mathlib

/-!
# Can a semigroup with zero be globally isomorphic to a semigroup without zero?

Source: https://mathoverflow.net/questions/238817
Credit: @petepp2

Two semigroups are globally isomorphic if their power semigroups are isomorphic, where the power
semigroup `P(S)` consists of all non-empty subsets of `S` with the product `AB = {ab}`. Can a
semigroup with zero be globally isomorphic to a semigroup without zero?

We state the positive answer. A zero of `S` is an element `z` with `zs = sz = z` for all `s`.
-/

namespace OMA.S_mo_238817

/-- `S` has a zero element. -/
def HasZero (S : Type) [Semigroup S] : Prop := ∃ z : S, ∀ s, z * s = z ∧ s * z = z

/-- `S` and `T` are globally isomorphic: there is a bijection between their non-empty subsets
preserving the product of subsets. -/
def GloballyIso (S T : Type) [Semigroup S] [Semigroup T] : Prop :=
  ∃ f : {A : Set S // A.Nonempty} ≃ {B : Set T // B.Nonempty},
    ∀ A B : {A : Set S // A.Nonempty},
      (f ⟨Set.image2 (· * ·) A.1 B.1, A.2.image2 B.2⟩).1 = Set.image2 (· * ·) (f A).1 (f B).1

/-- MathOverflow 238817: some semigroup with zero is globally isomorphic to a semigroup without
zero. -/
theorem main : ∃ (S T : Type) (_ : Semigroup S) (_ : Semigroup T),
    HasZero S ∧ ¬ HasZero T ∧ GloballyIso S T := by
  sorry

end OMA.S_mo_238817
