import Mathlib

/-!
# A depth bound in terms of the number of simple modules

Source: https://mathoverflow.net/questions/457538/a-depth-version-of-a-conjecture-of-yamagata
Credit: @romechenko

For a fixed field and a fixed number of isomorphism classes of simple
modules, the question asks whether the depths of the non-self-injective
finite-dimensional algebras are bounded. Bounding the grade of a simple
module means that some Ext group into the regular module is nonzero in
a degree at most the bound.
-/

namespace OMA.S_mo_457538

open CategoryTheory

universe u

/-- A complete list of pairwise nonisomorphic simple left modules. -/
def HasSimpleCount (A : Type u) [Ring A] (n : ℕ) : Prop :=
  ∃ S : Fin n → ModuleCat.{u} A,
    (∀ i, Simple (S i)) ∧
    (∀ i j, i ≠ j → ¬ Nonempty (S i ≅ S j)) ∧
    (∀ M : ModuleCat.{u} A, Simple M → ∃ i, Nonempty (M ≅ S i))

theorem main :
    ∀ (K : Type u) [Field K] (n : ℕ), 1 ≤ n →
      ∃ bound : ℕ,
        ∀ (A : Type u) [Ring A] [Algebra K A] [FiniteDimensional K A],
          ¬ Injective (ModuleCat.of A A) → HasSimpleCount A n →
          ∀ S : ModuleCat.{u} A, Simple S →
            ∃ i ≤ bound, Nontrivial (Abelian.Ext.{u} S (ModuleCat.of A A) i) := by
  sorry

end OMA.S_mo_457538
