import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Maximal $\mathbb{Q}$-split torus in the center of the Weil restriction of $\mathrm{GL}_n$

Source: https://mathoverflow.net/questions/360995

For a number field $K$ and positive $n$, the Weil restriction is given by its
functor of points $R \mapsto \mathrm{GL}_n(K \otimes_{\mathbb Q} R)$ on commutative
$\mathbb Q$-algebras. Its center is the subgroup of scalar matrices over
$K \otimes_{\mathbb Q} R$ at each $R$.

A split subtorus of rank $r$ in the center is represented by a natural, pointwise
injective group homomorphism from $(R^\times)^r$ into this center. This is the
functor-of-points description of a split torus embedded as an algebraic subgroup.
Maximality is inclusion of subgroup functors on all commutative $\mathbb Q$-algebras.

The diagonal scalar subgroup is a maximal split subtorus. Every maximal split
subtorus has real points exactly the scalar matrices coming from
$\mathbb R^\times$ via $a \mapsto 1 \otimes a$. Under the archimedean product
decomposition these are diagonal units, with the same real scalar in every
real factor and its complex image in every complex factor. The statement also
identifies the rational points, as in the question's edit.
-/

namespace OMA.S_mo_360995

open scoped TensorProduct

/-- Points of the Weil restriction over a commutative rational algebra. -/
abbrev WeilGL (K : Type) [Field K] [Algebra ℚ K] (n : ℕ)
    (R : Type) [CommRing R] [Algebra ℚ R] :=
  Matrix.GeneralLinearGroup (Fin n) (K ⊗[ℚ] R)

/-- A family of point subgroups of the Weil restriction. -/
abbrev PointSubgroups (K : Type) [Field K] [Algebra ℚ K] (n : ℕ) :=
  ∀ (R : Type) [CommRing R] [Algebra ℚ R], Subgroup (WeilGL K n R)

/-- An embedded split torus in the center, specified on points. -/
structure SplitTorusEmbedding (K : Type) [Field K] [Algebra ℚ K] (n r : ℕ) where
  app : ∀ (R : Type) [CommRing R] [Algebra ℚ R], (Fin r → Rˣ) →* WeilGL K n R
  naturality : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (f : R →ₐ[ℚ] S) (x : Fin r → Rˣ),
    Matrix.GeneralLinearGroup.map
      (Algebra.TensorProduct.map (AlgHom.id ℚ K) f).toRingHom (app R x) =
      app S (fun i ↦ Units.map f.toRingHom (x i))
  injective : ∀ (R : Type) [CommRing R] [Algebra ℚ R], Function.Injective (app R)
  central : ∀ (R : Type) [CommRing R] [Algebra ℚ R] (x : Fin r → Rˣ),
    app R x ∈ Subgroup.center (WeilGL K n R)

/-- The point subgroups of a rational split subtorus of the center. -/
def IsSplitSubtorus {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    (A : PointSubgroups K n) : Prop :=
  ∃ (r : ℕ) (e : SplitTorusEmbedding K n r),
    ∀ (R : Type) [CommRing R] [Algebra ℚ R], (e.app R).range = A R

/-- Maximality among rational split subtori of the center. -/
def IsMaximalSplitSubtorus {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    (A : PointSubgroups K n) : Prop :=
  IsSplitSubtorus A ∧ ∀ B : PointSubgroups K n, IsSplitSubtorus B →
    (∀ (R : Type) [CommRing R] [Algebra ℚ R], A R ≤ B R) →
    ∀ (R : Type) [CommRing R] [Algebra ℚ R], B R ≤ A R

/-- Scalar matrices from the units of the base algebra. -/
noncomputable def diagonal (K : Type) [Field K] [Algebra ℚ K] (n : ℕ)
    (R : Type) [CommRing R] [Algebra ℚ R] : Rˣ →* WeilGL K n R :=
  (Matrix.GeneralLinearGroup.scalar (Fin n)).comp
    (Units.map (Algebra.TensorProduct.includeRight : R →ₐ[ℚ] K ⊗[ℚ] R).toRingHom)

/-- The diagonal scalar subtorus on points. -/
noncomputable def diagonalSubgroups (K : Type) [Field K] [Algebra ℚ K] (n : ℕ) :
    PointSubgroups K n :=
  fun R _ _ ↦ (diagonal K n R).range

theorem main :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n],
      IsMaximalSplitSubtorus (diagonalSubgroups K n) ∧
        ∀ A : PointSubgroups K n, IsMaximalSplitSubtorus A →
          A ℝ = (diagonal K n ℝ).range ∧ A ℚ = (diagonal K n ℚ).range := by sorry

end OMA.S_mo_360995
