import Mathlib

/-!
# An equality regarding Dirac operator
[Source](https://mathoverflow.net/questions/419285)

For a spinor bundle `S` over a Riemannian manifold with metric `g`, Levi-Civita
connection `lc`, Clifford multiplication `cliff`, spin connection `spinConn`,
and Dirac operator `D_A φ = ∑ i, cliff (e i) (spinConn (e i) φ)` in a local
orthonormal frame `e`, we have the pointwise divergence identity
`⟨D_A² φ, φ⟩ - |D_A φ|² = div V`, where `V` is the vector field dual to the
1-form `X ↦ ⟨cliff X (D_A φ), φ⟩`.
-/

namespace OMA.S_mo_419285

/-- Algebraic model of a spinor bundle with a spin connection over a local
orthonormal frame of a Riemannian manifold, formulated over the commutative
`ℝ`-algebra `F` of smooth functions. -/
structure SpinorBundle (F Vec Spinor : Type)
    [CommRing F] [Algebra ℝ F]
    [AddCommGroup Vec] [Module F Vec]
    [AddCommGroup Spinor] [Module F Spinor] (n : ℕ) where
  /-- Action of vector fields as derivations on smooth functions. -/
  deriv : Vec → Derivation ℝ F F
  /-- Riemannian metric on vector fields. -/
  g : Vec →ₗ[F] Vec →ₗ[F] F
  g_symm : ∀ X Y, g X Y = g Y X
  /-- Levi-Civita connection on vector fields. -/
  lc : Vec → Vec → Vec
  lc_metric : ∀ X Y Z, deriv X (g Y Z) = g (lc X Y) Z + g Y (lc X Z)
  /-- Local orthonormal frame of the tangent bundle. -/
  e : Fin n → Vec
  e_orthonormal : ∀ i j, g (e i) (e j) = if i = j then 1 else 0
  e_decomp : ∀ X, X = ∑ i : Fin n, g (e i) X • e i
  /-- Fiberwise inner product on spinor fields. -/
  inner : Spinor →ₗ[F] Spinor →ₗ[F] F
  inner_symm : ∀ φ ψ, inner φ ψ = inner ψ φ
  /-- Clifford multiplication of tangent vectors on spinors. -/
  cliff : Vec →ₗ[F] Spinor →ₗ[F] Spinor
  cliff_skew : ∀ X φ ψ, inner (cliff X φ) ψ = -inner φ (cliff X ψ)
  cliff_rel : ∀ X Y φ, cliff X (cliff Y φ) + cliff Y (cliff X φ) = -(2 : F) • (g X Y • φ)
  /-- Spin connection on the spinor bundle. -/
  spinConn : Vec → Spinor → Spinor
  spinConn_metric : ∀ X φ ψ, deriv X (inner φ ψ) = inner (spinConn X φ) ψ + inner φ (spinConn X ψ)
  spinConn_cliff : ∀ X Y φ, spinConn X (cliff Y φ) = cliff (lc X Y) φ + cliff Y (spinConn X φ)

/-- Divergence of a vector field in the local orthonormal frame. -/
def SpinorBundle.div {F Vec Spinor : Type}
    [CommRing F] [Algebra ℝ F]
    [AddCommGroup Vec] [Module F Vec]
    [AddCommGroup Spinor] [Module F Spinor] {n : ℕ}
    (B : SpinorBundle F Vec Spinor n) (V : Vec) : F :=
  ∑ i : Fin n, B.g (B.lc (B.e i) V) (B.e i)

/-- Dirac operator `D_A φ = ∑ i, e_i · ∇_{A, e_i} φ` associated to the spin connection. -/
def SpinorBundle.dirac {F Vec Spinor : Type}
    [CommRing F] [Algebra ℝ F]
    [AddCommGroup Vec] [Module F Vec]
    [AddCommGroup Spinor] [Module F Spinor] {n : ℕ}
    (B : SpinorBundle F Vec Spinor n) (φ : Spinor) : Spinor :=
  ∑ i : Fin n, B.cliff (B.e i) (B.spinConn (B.e i) φ)

theorem main :
    ∀ (F : Type) [CommRing F] [Algebra ℝ F]
      (Vec Spinor : Type) [AddCommGroup Vec] [Module F Vec]
      [AddCommGroup Spinor] [Module F Spinor]
      (n : ℕ) (B : SpinorBundle F Vec Spinor n) (φ : Spinor),
      let V : Vec := ∑ i : Fin n, B.inner (B.cliff (B.e i) (B.dirac φ)) φ • B.e i
      (∀ X : Vec, B.g V X = B.inner (B.cliff X (B.dirac φ)) φ) ∧
      B.inner (B.dirac (B.dirac φ)) φ - B.inner (B.dirac φ) (B.dirac φ) = B.div V := by
  sorry

end OMA.S_mo_419285
