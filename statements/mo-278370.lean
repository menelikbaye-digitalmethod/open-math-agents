import Mathlib

/-!
# Are two Lie algebra deformations with cohomologous tangents isomorphic?

Source: https://mathoverflow.net/questions/278370
Credit: @xor2k

The question (MathOverflow 278370) reads, in part:
  Let (g,[-,-]) be a finite-dimensional Lie algebra.  I'm interested in real Lie algebras, but
  feel free to complexify if this helps.
  Say I'm interested in classifying isomorphism classes of Lie algebra deformations of g, by
  which I (here, today) mean isomorphism classes of Lie algebra structures on the vector space
  g[[t]] of formal power series in t with coefficients in g, which agree with (g,[-,-]) for t=0.
  [...]
  Question  If two (integrable) deformations of g are infinitesimally equivalent (so that the
  cocycles defining the infinitesimal deformations are cohomologous) are they necessarily
  isomorphic?  (You may assume that the deformations are polynomial in t.)

What is stated: `main` is the answer YES to this question, for every finite-dimensional real Lie
algebra. The rephrasing of the post in terms of gauge equivalence of Maurer-Cartan elements is
not stated separately.

Conventions and reading choices:
* g is a finite-dimensional real Lie algebra `L`; g[[t]] is the type `ℕ → L` of coefficient
  sequences of formal power series.
* A deformation is a sequence `φ : ℕ → (L →ₗ[ℝ] L →ₗ[ℝ] L)` of bilinear maps (the bracket at
  t-degree k), with `φ 0` the bracket of g, each `φ k` alternating, and the Jacobi identity of
  `φ(t) = Σ t^k φ k` holding coefficient by coefficient: for every n and a, b, c in g,
  Σ_{i+j=n} (φ i (φ j a b) c + φ i (φ j b c) a + φ i (φ j c a) b) = 0
  (this is the Maurer-Cartan equation of the post, [φ(t), φ(t)] = 0). As the post allows, the
  deformations are assumed polynomial in t (only finitely many `φ k` are nonzero).
* The bracket of the deformation on g[[t]] is the t-bilinear extension `bracket φ`:
  the t^n coefficient of [u, v] is the sum of φ k (u i) (v j) over k + i + j = n.
* Infinitesimally equivalent: the tangent cocycles `φ₁ 1` and `φ₂ 1` differ by a
  Chevalley-Eilenberg coboundary, φ₁ 1 a b - φ₂ 1 a b = [h a, b] + [a, h b] - h [a, b] for some
  linear map h : g → g.
* Isomorphic: there is a bijection Φ of g[[t]] with Φ [u, v]₁ = [Φ u, Φ v]₂ for all u, v. No
  linearity of Φ over ℝ or over ℝ[[t]] and no condition at t = 0 is required; this is the
  weakest notion, so a NO for it is a NO for every stronger notion of isomorphism or
  equivalence of deformations.
-/

namespace OMA.S_mo_278370

variable {L : Type} [LieRing L] [LieAlgebra ℝ L]

/-- The bracket on g[[t]] (coefficient sequences `ℕ → L`) defined by the family `φ` of
bilinear maps: the t^n coefficient of `bracket φ u v` is the sum of `φ k (u i) (v j)` over
`k + i + j = n`. -/
def bracket (φ : ℕ → L →ₗ[ℝ] L →ₗ[ℝ] L) (u v : ℕ → L) : ℕ → L := fun n =>
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, φ p.1 (u q.1) (v q.2)

/-- `φ` is a polynomial deformation of the Lie algebra `L`: it agrees with the bracket of `L` at
t = 0, every `φ k` is alternating, the Jacobi identity holds in every t-degree, and only
finitely many `φ k` are nonzero. -/
def IsDeformation (φ : ℕ → L →ₗ[ℝ] L →ₗ[ℝ] L) : Prop :=
  (∀ a b : L, φ 0 a b = ⁅a, b⁆) ∧
  (∀ (k : ℕ) (a : L), φ k a a = 0) ∧
  (∀ (n : ℕ) (a b c : L), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      (φ p.1 (φ p.2 a b) c + φ p.1 (φ p.2 b c) a + φ p.1 (φ p.2 c a) b) = 0) ∧
  (∃ N : ℕ, ∀ k, N < k → φ k = 0)

/-- The tangent cocycles `φ₁ 1` and `φ₂ 1` are cohomologous: their difference is the
Chevalley-Eilenberg coboundary of a linear map `h : L → L`. -/
def InfEquivalent (φ₁ φ₂ : ℕ → L →ₗ[ℝ] L →ₗ[ℝ] L) : Prop :=
  ∃ h : L →ₗ[ℝ] L, ∀ a b : L, φ₁ 1 a b - φ₂ 1 a b = ⁅h a, b⁆ + ⁅a, h b⁆ - h ⁅a, b⁆

/-- The Lie algebra structures on g[[t]] defined by `φ₁` and `φ₂` are isomorphic: some
bijection of g[[t]] carries the first bracket to the second. -/
def Isomorphic (φ₁ φ₂ : ℕ → L →ₗ[ℝ] L →ₗ[ℝ] L) : Prop :=
  ∃ Φ : (ℕ → L) → (ℕ → L), Function.Bijective Φ ∧
    ∀ u v : ℕ → L, Φ (bracket φ₁ u v) = bracket φ₂ (Φ u) (Φ v)

/-- Two infinitesimally equivalent (polynomial) deformations of a finite-dimensional real Lie
algebra are isomorphic. -/
theorem main :
    ∀ (L : Type) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
      (φ₁ φ₂ : ℕ → L →ₗ[ℝ] L →ₗ[ℝ] L),
      IsDeformation φ₁ → IsDeformation φ₂ → InfEquivalent φ₁ φ₂ → Isomorphic φ₁ φ₂ := by
  sorry

end OMA.S_mo_278370
