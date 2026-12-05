import Mathlib

/-!
# Determinants of octonionic hermitian matrices

Source: https://mathoverflow.net/questions/239954 (asv, 28 May 2016)
Credit: @sobrien032

Question. Is it true that $\det A^{\mathbb{R}}$ is the 8th power of some other polynomial on the
space of octonionic hermitian $n\times n$ matrices?

`main` states the affirmative answer: for every size, a single real polynomial for that
size gives the identity on the whole space of octonionic Hermitian matrices.

Conventions:
* An octonion is written in real coordinates in the basis
  `(1, i, j, k, ℓ, iℓ, jℓ, kℓ)`. For the quaternion pairs representing `a + bℓ` and
  `c + dℓ`, the Cayley–Dickson product is `(a*c - (star d)*b, d*a + b*(star c))`.
  Here `star` denotes Mathlib quaternion conjugation. Octonion conjugation negates the
  seven imaginary coordinates.
* `HermitianCoord n` indexes the independent real entries: one real number on each
  diagonal and eight coordinates at each strict upper-triangular position.
  `hermitianEntry` fills the lower triangle by conjugation. These coordinates describe
  every Hermitian matrix, since a conjugation-fixed octonion is real.
* `realization` is the real matrix of the action `x ↦ A x` on column vectors, as the asker
  specifies in the comments. Its `(i,k),(j,l)` entry is coordinate `k` of the product of
  `Aᵢⱼ` with octonion basis vector `l`. The basis identifies the space with `ℝ^(8n)`.
  Any other real linear identification conjugates this matrix and preserves its determinant.
* The polynomial has real coefficients and is expressed in the independent Hermitian
  coordinates. The size ranges over natural numbers. Size zero, if included, has determinant
  one and the constant polynomial one supplies the identity.
* The quaternionic theorem is motivation. Its normalization, uniqueness and Sylvester
  criterion are outside the octonionic question. The remark and size-two comment discuss
  particular instances of the eighth-power question, which is stated for all sizes.
-/

namespace OMA.S_mo_239954

/-- The real diagonal coordinates and the eight coordinates of each upper-triangular entry. -/
abbrev HermitianCoord (n : ℕ) :=
  Fin n ⊕ ({ij : Fin n × Fin n // ij.1 < ij.2} × Fin 8)

/-- Octonion coordinates grouped into the two quaternion coordinates. -/
def toQuaternionPair {R : Type*} [CommRing R] (a : Fin 8 → R) :
    QuaternionAlgebra R (-1) 0 (-1) × QuaternionAlgebra R (-1) 0 (-1) :=
  (⟨a 0, a 1, a 2, a 3⟩, ⟨a 4, a 5, a 6, a 7⟩)

/-- The coordinate vector of a pair of quaternions. -/
def ofQuaternionPair {R : Type*} [CommRing R]
    (a b : QuaternionAlgebra R (-1) 0 (-1)) : Fin 8 → R :=
  ![a.re, a.imI, a.imJ, a.imK, b.re, b.imI, b.imJ, b.imK]

/-- The Cayley–Dickson product in octonion coordinates. -/
def octMul {R : Type*} [CommRing R] (x y : Fin 8 → R) : Fin 8 → R :=
  let (a, b) := toQuaternionPair x
  let (c, d) := toQuaternionPair y
  ofQuaternionPair (a * c - star d * b) (d * a + b * star c)

/-- Octonion conjugation in coordinates. -/
def octConj {R : Type*} [CommRing R] (a : Fin 8 → R) (k : Fin 8) : R :=
  if k = 0 then a k else -a k

/-- The octonion entries of the Hermitian matrix specified by the independent coordinates. -/
def hermitianEntry {R : Type*} [CommRing R] {n : ℕ} (a : HermitianCoord n → R) :
    Matrix (Fin n) (Fin n) (Fin 8 → R) :=
  fun i j =>
    if h : i < j then
      fun k => a (.inr (⟨(i, j), h⟩, k))
    else if h : j < i then
      octConj (fun k => a (.inr (⟨(j, i), h⟩, k)))
    else
      fun k => if k = 0 then a (.inl i) else 0

/-- The matrix of left action on octonion column vectors in the standard real basis. -/
def realization {R : Type*} [CommRing R] {n : ℕ} (a : HermitianCoord n → R) :
    Matrix (Fin n × Fin 8) (Fin n × Fin 8) R :=
  fun (i, k) (j, l) => octMul (hermitianEntry a i j) (fun b => if b = l then 1 else 0) k

/-- At every size, the determinant of the real realization is an eighth power of a polynomial. -/
theorem main : ∀ n : ℕ, ∃ p : MvPolynomial (HermitianCoord n) ℝ,
    ∀ a : HermitianCoord n → ℝ, (realization a).det = (MvPolynomial.eval a p) ^ 8 := by
  sorry

end OMA.S_mo_239954
