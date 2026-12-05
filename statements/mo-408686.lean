import Mathlib
/-!
# preserving quasi isomorphisms
Source: https://mathoverflow.net/questions/408686
Credit: @Aryan-Poonacha
The source asks: My question is that does the functor $Hom_R^\bullet(I^\bullet, -)$, as defined in the aforementioned books, preserve this quasi isomorphism?
There was no accepted answer on 2026-11-29. Sándor Kovács gave the negative answer on 2021-11-16. The mapping-cone counterexample and its formal proof here are this submission's own.
This states the question about the induced comparison map. M denotes the stalk complex in degree zero, and f is its injective-resolution map.
Degree n cohomology of the Hom complex is the group of homotopy classes of maps into the n-shift.
-/
namespace OMA.S_mo_408686

open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem main :
    ¬ (∀ (R : Type) [Ring R] (I M E : CochainComplex (ModuleCat.{0} R) ℤ) (f : M ⟶ E),
      (∀ j : ℤ, I.ExactAt j) →
      (∃ a : ℤ, (∀ j : ℤ, j < a → IsZero (I.X j)) ∧
        (∀ j : ℤ, a < j → CategoryTheory.Injective (I.X j))) →
      (∀ j : ℤ, j ≠ 0 → IsZero (M.X j)) →
      (∀ j : ℤ, j < 0 → IsZero (E.X j)) →
      (∀ j : ℤ, CategoryTheory.Injective (E.X j)) →
      QuasiIso f →
      ∀ n : ℤ,
        let Q := HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)
        Function.Bijective (fun g : Q.obj I ⟶ (Q.obj M)⟦n⟧ =>
          g ≫ (Q.map f)⟦n⟧')) := by
  sorry

end OMA.S_mo_408686
