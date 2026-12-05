import Mathlib

/-!
# Grade is not equal to injective dimension

Source: https://mathoverflow.net/questions/417174

Does there exist a commutative Noetherian ring `R` (not necessarily local) and a proper ideal `I`
of `R` such that:
* `Ext_R^i(R / I, R)` is nontrivial for at least two indices `i : ℕ` and for only finitely many
  `i : ℕ`;
* `grade(R / I, R) ≠ injdim(R)`; and
* `injdim(R)` is finite?

Here `grade(R / I, R)` is formalized via its standard homological characterization as the infimum
in `WithBot ℕ∞` of the natural numbers `i` for which `Ext_R^i(R / I, R)` is nontrivial, and
`injdim(R)` is `CategoryTheory.injectiveDimension (ModuleCat.of R R)`.
-/

namespace OMA.S_mo_417174

open CategoryTheory CategoryTheory.Abelian

/-- Homological grade of `R ⧸ I` over `R`: the infimum in `WithBot ℕ∞` of degrees `i : ℕ` where
`Ext_R^i(R ⧸ I, R)` is nontrivial. -/
noncomputable def grade (R : Type) [CommRing R] (I : Ideal R) : WithBot ℕ∞ :=
  sInf {n : WithBot ℕ∞ | ∃ i : ℕ, n = i ∧
    Nontrivial (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R R) i)}

/-- Existence of a commutative Noetherian ring `R` and a proper ideal `I` with finite injective
dimension `injdim(R)`, `grade(R ⧸ I, R) ≠ injdim(R)`, and `Ext_R^i(R ⧸ I, R)` nontrivial for at
least two and only finitely many `i : ℕ`. -/
theorem main :
    ∃ (R : Type) (_ : CommRing R) (_ : IsNoetherianRing R) (I : Ideal R),
      I ≠ ⊤ ∧
      (∃ i j : ℕ, i ≠ j ∧
        Nontrivial (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R R) i) ∧
        Nontrivial (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R R) j)) ∧
      {i : ℕ | Nontrivial (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R R) i)}.Finite ∧
      grade R I ≠ injectiveDimension (ModuleCat.of R R) ∧
      injectiveDimension (ModuleCat.of R R) ≠ ⊤ := by
  sorry

end OMA.S_mo_417174
