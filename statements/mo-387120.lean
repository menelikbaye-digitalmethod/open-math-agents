import Mathlib

/-!
# The coercivity implication in Villani's multiplier estimate

Source: https://mathoverflow.net/questions/387120
Credit: @harryxo

The post asks why the gap in (8.5) yields a positive constant λ with
`((h,Lh)) ≥ λ ((h,h))` when the real inner product is given by (8.4).
The equations are in Theorem 40 of Villani's Hypocoercivity,
https://arxiv.org/pdf/math/0609050, p. 64.

Formalization notes:
* `modifiedInner` is the real polarization of (8.4), including its negative
  cross term. The derivatives A and C take values in the Hilbert space F,
  which allows the vector-valued derivatives in Section 1.1. M denotes the
  resulting multiplier on F, with the symmetry identity for self-adjointness.
* `energy` is the quadratic form of the operator in (8.5). Following (3.5),
  the gap is expressed as coercivity on the domain orthogonal to the kernel
  of L. The preceding estimate in Theorem 40 is used on that same domain.
* The values of A, C and L outside the arguments of the two forms are
  immaterial. The statement isolates the implication asked about in the post.
-/

open scoped InnerProductSpace

namespace OMA.S_mo_387120

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

noncomputable def modifiedInner (A C : E → F) (M : F →L[ℝ] F)
    (a b c : ℝ) (h k : E) : ℝ :=
  ⟪h, k⟫_ℝ + a * ⟪M (A h), M (A k)⟫_ℝ -
    b * (⟪M (M (A h)), C k⟫_ℝ + ⟪M (M (A k)), C h⟫_ℝ) +
    c * ⟪M (M (M (C h))), M (M (M (C k)))⟫_ℝ

noncomputable def energy (A C : E → F) (M : F →L[ℝ] F) (h : E) : ℝ :=
  ‖A h‖ ^ 2 + ‖M (M (C h))‖ ^ 2

theorem main : ∀ {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (D : Set E) (A C : E → F) (L : E → E) (M : F →L[ℝ] F),
    M.toLinearMap.IsSymmetric → ∀ (a b c K κ : ℝ), 0 < K → 0 < κ →
    (∀ h ∈ D, K * energy A C M h ≤ modifiedInner A C M a b c h (L h)) →
    (∀ h ∈ D, κ * ‖h‖ ^ 2 ≤ energy A C M h) →
    ∃ rate : ℝ, 0 < rate ∧ ∀ h ∈ D,
      rate * modifiedInner A C M a b c h h ≤ modifiedInner A C M a b c h (L h) := by
  sorry

end OMA.S_mo_387120
