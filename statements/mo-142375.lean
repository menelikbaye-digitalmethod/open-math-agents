import Mathlib

/-!
# Pseudoinverse of the Neumann Laplacian

Source: https://mathoverflow.net/questions/142375
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source):

> Suppose you have the following PDE: find `u ∈ H^1(Ω)` such that
> `-Δu = f`, `∂u/∂n = 0`. Further assume a solvability condition `∫_Ω f dx = 0`.
> It is known, that this problem is solvable up to a constant. So speaking in terms of operators
> this means that the operator `A : H^1(Ω) → H̃^{-1}(Ω)` defined by
> `(Au, v) := ∫_Ω ∇u ∇v dx` is not invertible. However one can always build up the
> moore-penrose pseudoinverse `A^†`. So the minimum-norm-solution is given by `u = A^† f`.
>
> My question is, whether `A^†` is also bounded and maybe coercive (or semi-elliptic)?

In a comment the asker adds: 'for an bounded linear elliptic (coercive) operator there holds that
the inverse operator is elliptic (coercive) as well. So my question is if one can make statements
about the pseudoinverse as well.'

Reading choices (for the reviewer):

* Abstract Hilbert-space model. `H^1(Ω)` is an arbitrary real Hilbert space `H`; the dual
  `H̃^{-1}` is identified with `H` itself through the Riesz map, so `A` becomes a bounded
  operator `A : H →L[ℝ] H` with `⟪A u, v⟫ = ∫ ∇u · ∇v`.
* The form `∫ ∇u · ∇v` is symmetric, so `A` is assumed symmetric: `⟪A u, v⟫ = ⟪u, A v⟫`.
* The PDE input the asker takes for granted ('solvable up to a constant'; the Neumann
  Poincaré–Wirtinger inequality) becomes the hypothesis that `A` is coercive on
  `(ker A)ᗮ`: there is `c > 0` with `c ‖u‖² ≤ ⟪A u, u⟫` for `u ∈ (ker A)ᗮ`. For the Neumann
  Laplacian, `ker A` = constants and `(ker A)ᗮ` (in the `H^1` inner product) = mean-zero
  functions, where this is exactly Poincaré–Wirtinger.
* Moore–Penrose pseudoinverse, defined without projections (`IsPinv A B`): for every `f`,
  `B f ∈ (ker A)ᗮ` (minimum norm) and `f - A (B f)` is orthogonal to `range A` (least squares,
  `A (B f)` is the projection of `f` onto the range). `B` is an arbitrary function `H → H` here,
  so neither linearity nor continuity is assumed.
* 'Bounded': the pseudoinverse is a continuous linear map `H →L[ℝ] H`; it is unique among all
  functions satisfying `IsPinv`.
* 'Coercive (or semi-elliptic)': `0 ≤ ⟪A^† f, f⟫` for all `f` (semi-ellipticity on all of `H`),
  and on the range of `A` (the mean-zero data, where the problem is solvable) there is
  `c' > 0` with `c' ‖f‖² ≤ ⟪A^† f, f⟫`. Coercivity on all of `H` is impossible whenever
  `ker A ≠ 0`, since `A^†` vanishes on `(range A)ᗮ = ker A`.
* `H` is taken in `Type` (universe 0).
-/

namespace OMA.S_mo_142375

open scoped RealInnerProductSpace

/-- `B` is the Moore–Penrose pseudoinverse of `A`: `B f ∈ (ker A)ᗮ` and
`f - A (B f) ⊥ range A` for every `f`. -/
def IsPinv {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (B : H → H) : Prop :=
  ∀ f : H, B f ∈ A.kerᗮ ∧ ∀ v : H, ⟪A v, f - A (B f)⟫ = 0

/-- For a bounded symmetric operator `A` on a real Hilbert space that is coercive on
`(ker A)ᗮ` (the abstract Neumann Laplacian), the Moore–Penrose pseudoinverse exists, is a
bounded linear operator, is unique, satisfies `0 ≤ ⟪A^† f, f⟫`, and is coercive on `range A`. -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (A : H →L[ℝ] H),
      (∀ u v : H, ⟪A u, v⟫ = ⟪u, A v⟫) →
      (∃ c : ℝ, 0 < c ∧ ∀ u ∈ A.kerᗮ, c * ‖u‖ ^ 2 ≤ ⟪A u, u⟫) →
      ∃ B : H →L[ℝ] H,
        IsPinv A ⇑B ∧
        (∀ B' : H → H, IsPinv A B' → B' = ⇑B) ∧
        (∀ f : H, 0 ≤ ⟪B f, f⟫) ∧
        ∃ c' : ℝ, 0 < c' ∧ ∀ f ∈ A.range, c' * ‖f‖ ^ 2 ≤ ⟪B f, f⟫ := by
  sorry

end OMA.S_mo_142375
