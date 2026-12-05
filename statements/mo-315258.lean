import Mathlib

/-!
# MathOverflow 315258

Source: https://mathoverflow.net/questions/315258

Let `f : 𝔸ⁿ → 𝔸ᵐ` be a morphism of affine spaces over an algebraically
closed field `k`. If `f` is surjective on `R`-points for every PID `R`
over `k`, is it also surjective on `R`-points for every Dedekind domain
over `k`?
-/

open MvPolynomial Function

/-- The map on `R`-points induced by a morphism `𝔸ⁿ → 𝔸ᵐ` given by an
`m`-tuple of polynomials in `n` variables. -/
noncomputable def affineMap {k : Type} [CommSemiring k] {n m : Type} {R : Type}
    [CommSemiring R] [Algebra k R] (f : m → MvPolynomial n k) :
    (n → R) → (m → R) :=
  fun x i => aeval x (f i)

namespace OMA.S_mo_315258

theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (n m : ℕ)
      (f : Fin m → MvPolynomial (Fin n) k),
      (∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra k R],
        Surjective (affineMap f : (Fin n → R) → (Fin m → R))) →
      (∀ (R : Type) [CommRing R] [IsDomain R] [IsDedekindDomain R] [Algebra k R],
        Surjective (affineMap f : (Fin n → R) → (Fin m → R))) := by
  sorry

end OMA.S_mo_315258
