import Mathlib

/-!
# Do quadratic differential graded-commutative algebras have rational homology series?

Source: https://mathoverflow.net/questions/259536

Let A be a nonnegatively graded-commutative algebra over a field of characteristic zero with a
differential of degree −1. Suppose A is finitely generated in degrees at most one, has relations
in degrees at most two, and its degree-zero component is finite-dimensional. Is the Hilbert
series of its homology rational?

Formalization notes
* The degrees are homological. A finite homogeneous presentation uses a weighted free algebra
  whose generators have degree zero or one. Its kernel is generated as a two-sided ideal by
  homogeneous relations of degree at most two. This also encodes presentations in the
  graded-commutative category because the graded commutation relations have degree at most two.
* The differential is a square-zero linear map on the whole algebra, with the signed Leibniz rule
  on homogeneous elements. The n-th homology is the degree-n cycles modulo degree-n boundaries.
* The series has rational-number coefficients given by the homology dimensions. Rationality
  means that multiplication by a polynomial with nonzero constant term yields a polynomial.
* A disproof would give an algebra satisfying these hypotheses whose homology series is not rational.
-/

namespace OMA.S_mo_259536

/-- Homological degree of a word in a set of generators of degree zero or one. -/
def wordDegree {m : ℕ} (weight : Fin m → Fin 2) (word : List (Fin m)) : ℕ :=
  (word.filter fun i => weight i == 1).length

/-- The degree-n component of the weighted free associative algebra. -/
def freeGrade (k : Type*) [Field k] {m : ℕ} (weight : Fin m → Fin 2) (n : ℕ) :
    Submodule k (FreeAlgebra k (Fin m)) :=
  Submodule.span k {p | ∃ word : List (Fin m), wordDegree weight word = n ∧
    (word.map (FreeAlgebra.ι k)).prod = p}

/-- A finite homogeneous presentation with relations in degree at most two. -/
structure Presentation (k : Type*) [Field k] {A : Type*} [Ring A] [Algebra k A]
    (grade : ℕ → Submodule k A) where
  size : ℕ
  weight : Fin size → Fin 2
  generator : Fin size → A
  homogeneous : ∀ i, generator i ∈ grade (weight i : ℕ)
  surjective : Function.Surjective (FreeAlgebra.lift k generator)
  relations :
    let ker := TwoSidedIdeal.ker (FreeAlgebra.lift k generator).toRingHom
    ker = TwoSidedIdeal.span {p | p ∈ ker ∧ ∃ n ≤ 2, p ∈ freeGrade k weight n}

/-- Degree-n cycles, as a submodule of the underlying algebra. -/
def cycles {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (grade : ℕ → Submodule k A) (d : A →ₗ[k] A) (n : ℕ) : Submodule k A :=
  grade n ⊓ LinearMap.ker d

/-- Homology in degree n. The hypotheses ensure the boundaries are cycles. -/
abbrev homology {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (grade : ℕ → Submodule k A) (d : A →ₗ[k] A) (n : ℕ) :=
  cycles grade d n ⧸ ((Submodule.map d (grade (n + 1))).comap (cycles grade d n).subtype)

noncomputable def hilbertSeries {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (grade : ℕ → Submodule k A) (d : A →ₗ[k] A) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (Module.finrank k (homology grade d n) : ℚ)

theorem main : ∀ (k A : Type*) [Field k] [CharZero k] [Ring A] [Algebra k A]
    (grade : ℕ → Submodule k A) [GradedAlgebra grade] [FiniteDimensional k (grade 0)]
    (_presentation : Presentation k grade)
    (_gradedComm : ∀ (i j : ℕ) (x y : A), x ∈ grade i → y ∈ grade j →
      x * y = (-1 : k) ^ (i * j) • (y * x))
    (d : A →ₗ[k] A)
    (_degreeZero : ∀ x ∈ grade 0, d x = 0)
    (_degreeSucc : ∀ n x, x ∈ grade (n + 1) → d x ∈ grade n)
    (_squareZero : ∀ x, d (d x) = 0)
    (_leibniz : ∀ (i j : ℕ) (x y : A), x ∈ grade i → y ∈ grade j →
      d (x * y) = d x * y + (-1 : k) ^ i • (x * d y)),
    ∃ p q : Polynomial ℚ, q.coeff 0 ≠ 0 ∧
      hilbertSeries grade d * (q : PowerSeries ℚ) = (p : PowerSeries ℚ) := by
  sorry

end OMA.S_mo_259536
