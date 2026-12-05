import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Set.Finite.Basic

/-!
# Mod p reduction of geometrically irreducible bivariate polynomials (Bertini-Noether)

Let f ∈ ℤ[t, x] be a polynomial of positive total degree that is irreducible in Q̄[t, x].
Then for all but finitely many primes p, the mod-p reduction of f is irreducible in F̄_p[t, x].

Source: https://mathoverflow.net/questions/327425
-/

namespace OMA.S_mo_327425

/-- A bivariate integer polynomial f is geometrically irreducible mod p if its image in
(AlgebraicClosure (ZMod p))[t, x] is irreducible. -/
def IsGeomIrreducibleMod (f : MvPolynomial (Fin 2) ℤ) (p : ℕ) [Fact p.Prime] : Prop :=
  Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) f)

theorem main :
    ∀ f : MvPolynomial (Fin 2) ℤ,
      0 < f.totalDegree →
      Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) f) →
      {p : ℕ | ∃ hp : Fact p.Prime, ¬ @IsGeomIrreducibleMod f p hp}.Finite := by
  sorry

end OMA.S_mo_327425
