import Mathlib

/-! # For a family of short exact sequences of coherent sheaves, can we define the splitting subscheme?
Source: https://mathoverflow.net/questions/420573

We test the proposed subscheme already for the projective double point
`X = Spec k[ε]/(ε²)` and `T = Spec R`, the affine plane. In the affine
module description we use the standard inclusion and projection in
`0 → R^m → R^m ⊕ R → R → 0`. Multiplication by ε on the middle term is
`(z,t) ↦ (A z + t u, 0)` and on the ends it is `A` and zero. The two
identities below are precisely what makes this an action of the dual
numbers. All three modules are finite free over the parameter ring.
After evaluation at v a section is determined by the image `(z,1)` of
1; it commutes with ε exactly when this vector is killed by ε.
A subscheme must have locally closed image, so it suffices to test even
the weaker locally closed enhancement on rational (closed) points. -/
namespace OMA.S_mo_420573
open MvPolynomial Matrix
noncomputable def point {k : Type} [Field k] (v : Fin 2 → k) : PrimeSpectrum (MvPolynomial (Fin 2) k) :=
  ⟨RingHom.ker (eval v), RingHom.ker_isPrime _⟩
theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
  let R := MvPolynomial (Fin 2) k
  ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) R) (u : Fin m → R),
    A * A = 0 → A.mulVec u = 0 →
    ∃ S : Set (PrimeSpectrum R), IsLocallyClosed S ∧ ∀ v : Fin 2 → k,
      point v ∈ S ↔ ∃ z : Fin m → k,
        (A.map (eval v)).mulVec z + (fun j => eval v (u j)) = 0 := by sorry
end OMA.S_mo_420573
