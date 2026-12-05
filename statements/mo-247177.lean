import Mathlib

/-!
# The zeta function of a finite category determines the finite category?

Source: https://mathoverflow.net/questions/247177
Credit: @thomasfredrickson

The question asks whether Noguchi's zeta function of a finite category (arXiv:1203.6133,
Definition 2.1) determines the finite category, by analogy with graphs that are determined by
their Ihara zeta function.

Formalization notes:
* A finite category is a small category with finitely many objects and finitely many morphisms
  (`FinCategory`).
* Noguchi's zeta function of a finite category `I` is the formal power series
  `ζ_I(z) = exp (∑_{m ≥ 1} #N(I)_m z^m / m)`, where `N(I)_m` is the set of chains
  `X_0 → X_1 → ⋯ → X_m` of `m` composable morphisms of `I` (the `m`-simplices of the nerve).
  Here `N(I)_m` is `ComposableArrows I m` (functors `Fin (m + 1) ⥤ I`), `chainCount I m` is its
  cardinality, and `zeta I` is the power series over `ℚ` obtained by substituting
  `∑_{m ≥ 1} (#N(I)_m / m) X^m` (no constant term) into `exp`.
* Determines is read in the weakest sense, up to equivalence of categories: `main` says that any
  two finite categories with the same zeta function are equivalent. Refuting `main` therefore also
  refutes the version up to isomorphism.
-/

open CategoryTheory

namespace OMA.S_mo_247177

/-- `#N(I)_m`: the number of chains of `m` composable morphisms in `I`. -/
noncomputable def chainCount (I : Type) [SmallCategory I] (m : ℕ) : ℕ :=
  Nat.card (ComposableArrows I m)

/-- Noguchi's zeta function `exp (∑_{m ≥ 1} #N(I)_m z^m / m)`, as a formal power series over `ℚ`. -/
noncomputable def zeta (I : Type) [SmallCategory I] : PowerSeries ℚ :=
  PowerSeries.subst
    (PowerSeries.mk fun m => if m = 0 then (0 : ℚ) else (chainCount I m : ℚ) / m)
    (PowerSeries.exp ℚ)

theorem main : ∀ (C : Type) [SmallCategory C] [FinCategory C]
    (D : Type) [SmallCategory D] [FinCategory D],
    zeta C = zeta D → Nonempty (C ≌ D) := by
  sorry

end OMA.S_mo_247177
