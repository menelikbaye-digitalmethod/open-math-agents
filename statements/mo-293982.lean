import Mathlib
/-! # Characters on PGL(2)
Source: https://mathoverflow.net/questions/293982

Characters on PGL are modeled, as in the question, by their pullbacks to GL,
i.e. homomorphisms trivial on scalar matrices. We use the determinant
factorization of GL characters stated in the question as a premise.
The answer is quadratic characters, including the trivial character.
The second clause describes the subgroup F^{×2} U, uniformly for every
subgroup U of F×. The third clause states equality of conductor exponents
as equality of least triviality levels, for any unit filtration U.
In the local-field application take U(0)=O× and U(r)=1+p^r O for r>0.
Triviality at level r means conductor at most r, not strictly less than r.
No existence of a finite conductor is asserted for arbitrary nonsmooth characters.
-/
namespace OMA.S_mo_293982
abbrev G (F : Type*) [Field F] := Matrix.GeneralLinearGroup (Fin 2) F
abbrev D (F : Type*) [Field F] : G F →* Fˣ := Units.map (Matrix.detMonoidHom (n := Fin 2) (R := F))
abbrev scalar (F : Type*) [Field F] : Fˣ →* G F := Units.map (Matrix.scalar (Fin 2) (α := F)).toMonoidHom

theorem main : ∀ (F : Type*) [Field F],
 (∀ ψ : G F →* ℂˣ, ∃ χ : Fˣ →* ℂˣ, ψ = χ.comp (D F)) →
 (∀ ψ : G F →* ℂˣ, (∀ a, ψ (scalar F a) = 1) ↔
   ∃! χ : Fˣ →* ℂˣ, ψ = χ.comp (D F) ∧ ∀ a, χ (a^2) = 1) ∧
 (∀ (χ : Fˣ →* ℂˣ) (U : Subgroup Fˣ),
   ((∀ a, (χ.comp (D F)) (scalar F a) = 1) ∧ (∀ g : G F, D F g ∈ U → χ (D F g) = 1)) ↔
   (∀ x : Fˣ, (∃ (a u : Fˣ), u ∈ U ∧ x = a^2*u) → χ x = 1)) ∧
 (∀ (χ : Fˣ →* ℂˣ) (U : ℕ → Subgroup Fˣ) (r : ℕ),
   IsLeast {n | ∀ g : G F, D F g ∈ U n → (χ.comp (D F)) g = 1} r ↔
   IsLeast {n | ∀ u ∈ U n, χ u = 1} r) := by sorry
end OMA.S_mo_293982
