import Mathlib

/-!
# Hessians of Fourier transforms of positive radial functions

Source: https://mathoverflow.net/questions/103457
Asked by Liviu Nicolaescu (2012), no answers: the question states the problem and a
conjecture, it does not prove it.

Setup of the source. Let `w : ℝ → [0,∞)` be a Schwartz function, put
`f(t) = w(t^2)`, and for a positive integer `m` let `F_m(x) = f(|x|) = w(|x|^2)` on `ℝ^m`.
Write `Fhat_m` for the Fourier transform of `F_m` and `H_m(w, ξ)` for the Hessian of
`Fhat_m` at `ξ`. For symmetric matrices, `A < B` means that `B - A` is positive definite.
The source defines

  `W_m` = the set of weights `w` such that `H_m(w, ξ) > H_m(w, 0)` for all `ξ ≠ 0`,

and `W = ⋂_{m>0} W_m`. Its Conjecture (a) is the claim stated below: `w ∈ W` if and only
if `w` is completely monotone, i.e. `(-1)^k w^{(k)}(t) ≥ 0` for all `t > 0` and all `k ≥ 0`.

Translation notes.

* `F_m` is radial and even, so its Fourier transform is real valued: the sine part of
  `∫ exp(-i⟪x,ξ⟫) F_m(x) dx` is the integral of an odd function. `fhat` is that real
  Fourier transform, written as the cosine integral; this is the Fourier transform, not a
  modification of it.
* The normalisation of the Fourier transform only rescales `ξ` (by `2π`, or by a positive
  constant), i.e. it composes `ξ ↦ Fhat_m(ξ)` with a diffeomorphism of `ℝ^m` fixing `0`.
  The condition `H_m(w, ξ) > H_m(w, 0)` for all `ξ ≠ 0` is therefore independent of the
  convention, and `fhat` uses the `2π` convention of Mathlib.
* `H_m(w, ξ)` is the matrix of second partial derivatives of `Fhat_m` at `ξ`, which is what
  `hessian` records in the standard basis; `W_m` is `InW m w`, and `W = ⋂_{m>0} W_m` is
  `∀ m, 0 < m → InW m w` because `m` ranges over the positive integers.

The two directions of the conjecture are not symmetric in the source: the implication
completely monotone ⇒ `w ∈ W` is argued there (items B and C, via Hausdorff-Bernstein),
while the converse is the open content. The statement below is the conjecture as the
source states it, an equivalence, with no hypothesis added and none dropped.
-/

namespace OMA.S_mo_103457

open MeasureTheory

/-- The radial function `F_m(x) = w(|x|^2)` of the source, in `m` variables. -/
noncomputable def radial (m : ℕ) (w : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  w (‖x‖ ^ 2)

/-- The Fourier transform of `radial m w`, which is real valued because `radial m w` is
radial and even; written as the cosine integral, in the `2π` convention. -/
noncomputable def fhat (m : ℕ) (w : ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ x, Real.cos (2 * Real.pi * inner ℝ x ξ) * radial m w x

/-- The Hessian of `fhat m w` at `ξ`, in the standard basis of `ℝ^m`. -/
noncomputable def hessian (m : ℕ) (w : ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin m))
    (i j : Fin m) : ℝ :=
  (iteratedFDeriv ℝ 2 (fhat m w) ξ)
    ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]

/-- The source's set `W_m`: the weights whose Hessian map has a strict absolute minimum
at the origin, `H_m(w, ξ) > H_m(w, 0)` for every `ξ ≠ 0`. -/
noncomputable def InW (m : ℕ) (w : ℝ → ℝ) : Prop :=
  ∀ ξ : EuclideanSpace ℝ (Fin m), ξ ≠ 0 →
    Matrix.PosDef (fun i j : Fin m => hessian m w ξ i j - hessian m w 0 i j)

/-- `w` is completely monotone: `(-1)^k w^{(k)}(t) ≥ 0` for every `t > 0` and every `k`. -/
def CompletelyMonotone (w : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ t : ℝ, 0 < t → 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k w t

/-- Conjecture (a) of the source: the weight `w` belongs to `W = ⋂_{m>0} W_m` if and only
if `w` is completely monotone. -/
theorem main : ∀ (w : SchwartzMap ℝ ℝ), (∀ t : ℝ, 0 ≤ w t) →
    ((∀ m : ℕ, 0 < m → InW m (w : ℝ → ℝ)) ↔ CompletelyMonotone (w : ℝ → ℝ)) := by
  sorry

end OMA.S_mo_103457
