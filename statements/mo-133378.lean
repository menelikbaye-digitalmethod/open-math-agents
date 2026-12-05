import Mathlib

namespace OMA.S_mo_133378

open CategoryTheory CategoryTheory.Abelian

def FinitelyGeneratedByYoneda {A : Type u} [Ring A] (M N : ModuleCat.{u} A) : Prop :=
  ∃ (r : ℕ) (d : Fin r → ℕ) (g : ∀ i, Ext M N (d i)),
    ∀ U : (n : ℕ) → AddSubgroup (Ext M N n),
      (∀ i, g i ∈ U (d i)) →
      (∀ (i j : ℕ) (a : Ext M M i) (x : Ext M N j), x ∈ U j →
        a.comp x rfl ∈ U (i + j)) →
      ∀ n, U n = ⊤

theorem main : ∀ (k : Type u) [Field k],
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A), Nontrivial A ∧
      FiniteDimensional k A ∧ ∀ (M N : ModuleCat.{u} A),
        Module.Finite A M → Module.Finite A N → FinitelyGeneratedByYoneda M N := by
  sorry

end OMA.S_mo_133378
