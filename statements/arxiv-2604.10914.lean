import Mathlib

/-!
# Which dimensions d ≡ 0 (mod 8) satisfy dim S_{d/2}(SL₂(ℤ)) ≤ 1

Source: https://arxiv.org/abs/2604.10914 (Jian Zhou, Cusp Form Dimensions, Lattice Uniqueness,
and LP Sharpness for Sphere Packing in Dimensions 8 and 24, Section 4 (The Primal Constraint),
the sentence following Remark 4.3, and the abstract)

> The condition dim S_k ≤ 1 is satisfied for d = 8, 16, 24, 32, 40, but LP sharpness holds only
> for d = 8 and 24.

where k = d/2 and S_k = S_k(SL₂(ℤ)); and from the abstract:

> The first condition, dim S_{d/2}(SL₂(ℤ)) ≤ 1, bounds the freedom in theta series and rules out
> all d ≥ 48.

What is stated: the numerical claim about cusp forms behind the paper's first (primal)
condition: for every d ≡ 0 (mod 8) with d ≥ 8, the space of cusp forms of weight d/2 for
SL₂(ℤ) has dimension at most 1 if and only if d ≤ 40, i.e. exactly for d = 8, 16, 24, 32, 40
(so the condition fails for all d ≥ 48). The conjectural link with LP sharpness of the
Cohn-Elkies bound is not stated here.

Conventions: S_k(SL₂(ℤ)) is Mathlib's `CuspForm 𝒮ℒ k` (cusp forms of weight k for the image
of SL(2, ℤ) in GL(2, ℝ)), with the integer weight `((d / 2 : ℕ) : ℤ)`; its dimension is the
complex vector space rank `Module.rank ℂ` (a cardinal). The range d ≡ 0 (mod 8), d ≥ 8 is the
one considered in the paper (`d % 8 = 0`), and for such d the condition d ≤ 40 is the list
d ∈ {8, 16, 24, 32, 40}.
-/

open scoped MatrixGroups

namespace OMA.S_arxiv_2604_10914

theorem main : ∀ d : ℕ, 8 ≤ d → d % 8 = 0 →
    (Module.rank ℂ (CuspForm 𝒮ℒ ((d / 2 : ℕ) : ℤ)) ≤ 1 ↔ d ≤ 40) := by
  sorry

end OMA.S_arxiv_2604_10914
