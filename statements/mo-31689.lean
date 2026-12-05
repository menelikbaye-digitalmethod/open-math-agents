import Mathlib

/-!
# Ideals: weak equivalence and finite equivalence

Source: https://mathoverflow.net/questions/31689
Credit: @TannerHurst

The question (MathOverflow 31689, asked in 2010) concerns an order `R` in a number field. Two
`R`-ideals `I` and `J` are weakly equivalent if there are (necessarily invertible) ideals `X` and
`Y` with `I X = J` and `J Y = I`; the asker notes that this is equivalent to `I_P` and `J_P` lying
in the same ideal class of `R_P` for every prime `P`, and that weakly equivalent ideals are
finitely equivalent: for every nonzero `α ∈ R` the finite `R`-modules `I / α I` and `J / α J` are
isomorphic. The question asks whether the converse holds.

What is stated: the converse as asked, that finitely equivalent ideals of an order in a number
field are weakly equivalent.

Conventions:
* An order in a number field `K` is a domain `R` with an algebra map to `K` making `K` its field of
  fractions (`IsFractionRing R K`) and with `R` finitely generated as an abelian group
  (`Module.Finite ℤ R`); these are exactly the subrings of `K` that are lattices of full rank.
* `R`-ideals are nonzero fractional ideals (`FractionalIdeal R⁰ K`), and so are `X` and `Y`. They
  have to be fractional: for integral ideals `I X = J` and `J Y = I` would force `I = J`. Integral
  nonzero ideals are a special case.
* `I / α I` is the quotient of the `R`-module `I` by its submodule `(α) • I`, and finitely
  equivalent means that these quotients for `I` and `J` are isomorphic as `R`-modules for every
  nonzero `α ∈ R`.
-/

namespace OMA.S_mo_31689

open nonZeroDivisors

/-- In an order `R` of a number field `K`, two nonzero fractional ideals `I` and `J` such that
`I / α I ≅ J / α J` as `R`-modules for every nonzero `α ∈ R` are weakly equivalent: `I X = J`
and `J Y = I` for some fractional ideals `X` and `Y`. -/
theorem main : ∀ (R K : Type) [CommRing R] [IsDomain R] [Field K] [NumberField K] [Algebra R K]
    [IsFractionRing R K], Module.Finite ℤ R →
    ∀ I J : FractionalIdeal R⁰ K, I ≠ 0 → J ≠ 0 →
    (∀ α : R, α ≠ 0 →
      Nonempty ((↥(I : Submodule R K) ⧸
          (Ideal.span {α} • ⊤ : Submodule R ↥(I : Submodule R K))) ≃ₗ[R]
        (↥(J : Submodule R K) ⧸ (Ideal.span {α} • ⊤ : Submodule R ↥(J : Submodule R K))))) →
    ∃ X Y : FractionalIdeal R⁰ K, I * X = J ∧ J * Y = I := by
  sorry

end OMA.S_mo_31689
