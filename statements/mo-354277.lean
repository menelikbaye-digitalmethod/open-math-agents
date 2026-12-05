import Mathlib

/-!
Source: https://mathoverflow.net/questions/354277

Mathlib has no class of Poisson algebras, so the asker's definition is spelled out: a Poisson
bracket on `A = K[x_1, …, x_n]` (`K` a field of characteristic zero) is a `K`-bilinear Lie
bracket (alternating, Jacobi identity) which is a derivation in each argument. The ideal
`I = (f_1, …, f_m)` is a Poisson ideal when `{I, A} ⊆ I`, and the question asks for an example
in which the structure polynomials `Z_ij^k` with `{x_i, f_j} = ∑_k Z_ij^k f_k` are nonzero.
Since such `Z` are not unique, nonzero is read in the strong sense: they exist, and every
admissible family `Z` has a nonzero entry (equivalently, some `{x_i, f_j}` is nonzero).
-/

namespace OMA.S_mo_354277

open MvPolynomial

/-- A Poisson bracket on a commutative `K`-algebra `A`: a `K`-bilinear Lie bracket (alternating,
Jacobi identity) which is a derivation in each argument. -/
def IsPoissonBracket (K A : Type*) [CommRing K] [CommRing A] [Algebra K A]
    (br : A →ₗ[K] A →ₗ[K] A) : Prop :=
  (∀ a, br a a = 0) ∧
  (∀ a b c, br a (br b c) + br b (br c a) + br c (br a b) = 0) ∧
  (∀ a b c, br a (b * c) = br a b * c + b * br a c) ∧
  (∀ a b c, br (a * b) c = br a c * b + a * br b c)

/-- The ideal `I` is a Poisson ideal for `br`: `{I, A} ⊆ I`. -/
def IsPoissonIdeal {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (br : A →ₗ[K] A →ₗ[K] A) (I : Ideal A) : Prop :=
  ∀ a ∈ I, ∀ b, br a b ∈ I

/-- The family `Z` expresses the brackets of the variables with the generators:
`{x_i, f_j} = ∑_k Z_ij^k f_k`. -/
def IsStructureFamily {K : Type*} [CommRing K] {n m : ℕ}
    (br : MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n) K)
    (f : Fin m → MvPolynomial (Fin n) K) (Z : Fin n → Fin m → Fin m → MvPolynomial (Fin n) K) :
    Prop :=
  ∀ i j, br (X i) (f j) = ∑ k, Z i j k * f k

theorem main :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (n m : ℕ)
      (br : MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n) K)
      (f : Fin m → MvPolynomial (Fin n) K),
      IsPoissonBracket K (MvPolynomial (Fin n) K) br ∧
      IsPoissonIdeal br (Ideal.span (Set.range f)) ∧
      (∃ Z, IsStructureFamily br f Z) ∧
      ∀ Z, IsStructureFamily br f Z → ∃ i j k, Z i j k ≠ 0 := by sorry

end OMA.S_mo_354277
