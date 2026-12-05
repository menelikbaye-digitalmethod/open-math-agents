import Mathlib

/-!
# Can the abelianisation homomorphism be made rational?

Source: https://mathoverflow.net/questions/435761
Credit: @Andyi955

Let `G` be an affine algebraic group defined over `ℚ`. Abelianisation of the group of
`ℚ`-points `G(ℚ)` followed by rationalisation yields a canonical homomorphism
`φ : G(ℚ) → G(ℚ)^ab ⊗_ℤ ℚ`. The question asks whether there always exist an affine
algebraic group `H` defined over `ℚ`, a morphism `f : G → H` of affine algebraic groups
defined over `ℚ`, and a group isomorphism `λ : H(ℚ) → G(ℚ)^ab ⊗_ℤ ℚ` such that
`λ ∘ f_ℚ = φ`.

Conventions:
* Over a field, every affine algebraic group (affine group scheme of finite type) is
  linear, i.e. isomorphic to a Zariski-closed subgroup scheme of `GL_n` for some `n : ℕ`.
  We represent an affine algebraic group over `ℚ` by its embedding dimension `dim : ℕ` and
  a set `eqns` of defining polynomials in the matrix entries `X_{i,j}` and `(det X)⁻¹`
  whose zero locus in `GL_dim(R)` forms a subgroup for every commutative `ℚ`-algebra `R`
  (in `Type 0`, which suffices by Yoneda since finitely generated `ℚ`-algebras live in
  `Type 0`).
* A morphism `f : G → H` of affine algebraic groups over `ℚ` is a family of group
  homomorphisms `f_R : G(R) →* H(R)` for all commutative `ℚ`-algebras `R` whose matrix
  entries are given by fixed polynomials in `ℚ[X_{i,j}, (det X)⁻¹]`.
* The target group `G(ℚ)^ab ⊗_ℤ ℚ` is formalized as
  `TensorProduct ℤ (Additive (Abelianization (G.points ℚ))) ℚ`, and `φ` sends
  `g ↦ Additive.ofMul (Abelianization.of g) ⊗ₜ 1`.
-/

namespace OMA.S_mo_435761

/-- Coordinate evaluation of a matrix `g ∈ GL_n(R)` on the generators `X_{i,j}` (`some (i, j)`)
and `(det X)⁻¹` (`none`) of the coordinate ring `ℚ[GL_n]`. -/
noncomputable def glCoord {n : ℕ} {R : Type} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) : Option (Fin n × Fin n) → R
  | some (i, j) => g.1 i j
  | none => ((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ)

/-- The `R`-points cut out in `GL_n(R)` by a set of defining polynomials in `ℚ[GL_n]`. -/
def evalZero {n : ℕ} (eqns : Set (MvPolynomial (Option (Fin n × Fin n)) ℚ))
    (R : Type) [CommRing R] [Algebra ℚ R] : Set (Matrix.GeneralLinearGroup (Fin n) R) :=
  {g | ∀ p ∈ eqns, MvPolynomial.aeval (glCoord g) p = 0}

/-- An affine algebraic group defined over `ℚ`, realized as a Zariski-closed subgroup scheme
of `GL_dim` over `ℚ` via its functor of points on commutative `ℚ`-algebras. -/
structure AffineAlgebraicGroup where
  dim : ℕ
  eqns : Set (MvPolynomial (Option (Fin dim × Fin dim)) ℚ)
  one_mem : ∀ (R : Type) [CommRing R] [Algebra ℚ R],
    (1 : Matrix.GeneralLinearGroup (Fin dim) R) ∈ evalZero eqns R
  mul_mem : ∀ (R : Type) [CommRing R] [Algebra ℚ R] {g h},
    g ∈ evalZero eqns R → h ∈ evalZero eqns R → g * h ∈ evalZero eqns R
  inv_mem : ∀ (R : Type) [CommRing R] [Algebra ℚ R] {g},
    g ∈ evalZero eqns R → g⁻¹ ∈ evalZero eqns R

/-- The subgroup `G(R) ≤ GL_{G.dim}(R)` of `R`-points of an affine algebraic group `G`. -/
def AffineAlgebraicGroup.points (G : AffineAlgebraicGroup)
    (R : Type) [CommRing R] [Algebra ℚ R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin G.dim) R) where
  carrier := evalZero G.eqns R
  one_mem' := G.one_mem R
  mul_mem' := G.mul_mem R
  inv_mem' := G.inv_mem R

/-- A morphism `f : G → H` of affine algebraic groups defined over `ℚ`: a natural family of
group homomorphisms `G(R) →* H(R)` whose matrix entries are polynomial functions of the
matrix entries and inverse determinant on `G`. -/
structure Morphism (G H : AffineAlgebraicGroup) where
  poly : Fin H.dim → Fin H.dim → MvPolynomial (Option (Fin G.dim × Fin G.dim)) ℚ
  toFun : ∀ (R : Type) [CommRing R] [Algebra ℚ R], G.points R →* H.points R
  map_entry : ∀ (R : Type) [CommRing R] [Algebra ℚ R] (g : G.points R) (i j : Fin H.dim),
    (toFun R g).1.1 i j = MvPolynomial.aeval (glCoord g.1) (poly i j)

/-- The canonical abelianisation-then-rationalisation map `Γ → Γ^ab ⊗_ℤ ℚ`. -/
noncomputable def abRatMap {Γ : Type*} [Group Γ] (g : Γ) :
    TensorProduct ℤ (Additive (Abelianization Γ)) ℚ :=
  TensorProduct.tmul ℤ (Additive.ofMul (Abelianization.of g)) (1 : ℚ)

/-- Does every affine algebraic group `G` over `ℚ` admit an affine algebraic group `H` over `ℚ`,
a morphism `f : G → H`, and a group isomorphism `e : H(ℚ) ≃ G(ℚ)^ab ⊗_ℤ ℚ` such that
`e ∘ f_ℚ = φ`? -/
theorem main :
    ∀ G : AffineAlgebraicGroup,
      ∃ (H : AffineAlgebraicGroup) (f : Morphism G H)
        (e : H.points ℚ ≃ TensorProduct ℤ (Additive (Abelianization (G.points ℚ))) ℚ),
        (∀ x y, e (x * y) = e x + e y) ∧
        (∀ g, e (f.toFun ℚ g) = abRatMap g) := by
  sorry

end OMA.S_mo_435761
