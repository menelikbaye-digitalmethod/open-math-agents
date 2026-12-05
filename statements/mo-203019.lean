import Mathlib
/-! # Vector bundle is semistable if only if it's pull back is semistable?
https://mathoverflow.net/questions/203019

A sufficient set of conditions: the ambient variety is projective space over
ℂ, the divisor is a hyperplane of positive dimension, and the bundle is a
direct sum of twists of the structure sheaf, with arbitrary rank and twists.
We use the standard hyperplane polarizations. By a linear change of coordinates
it suffices to take the coordinate hyperplane. Restricting to it sets the last
homogeneous coordinate to zero; each `O(b i)` restricts to `O(b i)` on that
hyperplane (the same twist of the new homogeneous coordinate ring).

We use a polynomial form of the determinant test for slope semistability
of a split bundle on positive-dimensional projective space. The determinant
of any rank-r subsheaf is O(a), since the Picard group is ℤ, and the inclusion
induces a nonzero map O(a) → ∧ʳ E (take the double dual of the determinant).
The components of such a map are homogeneous forms of degrees
`(∑ i ∈ I, b i) - a`, indexed by the r-element subsets I of the summands.
Negative-degree components must vanish. Conversely, testing all such maps
is necessary here: a nonzero component gives `a ≤ ∑ i ∈ I, b i`, and the
right-hand side is the degree of the actual rank-r direct subbundle indexed
by I. Thus testing all these maps is equivalent to testing all subsheaves.
-/
namespace OMA.S_mo_203019

open scoped BigOperators

/-- A homogeneous coordinate description of slope semistability of
`⨁ i, O(b i)` on `ℙ^(m-1)` for `m ≥ 2`. -/
def SplitSS (m : ℕ) {n : ℕ} (b : Fin n → ℤ) : Prop :=
  ∀ (r : ℕ) (_ : 0 < r) (_ : r < n) (a : ℤ)
    (f : {I : Finset (Fin n) // I.card = r} → MvPolynomial (Fin m) ℂ),
    (∀ I, f I = 0 ∨ ∃ d : ℕ, (d : ℤ) = (∑ i ∈ I.1, b i) - a ∧ (f I).IsHomogeneous d) →
    (∃ I, f I ≠ 0) →
    a * (n : ℤ) ≤ (∑ i, b i) * (r : ℤ)

/-- Here `d + 1` is the ambient projective dimension and `d` is the
hyperplane's dimension. The right hand side tests the restricted bundle. -/
theorem main : ∀ (d n : ℕ), 0 < d → 0 < n → ∀ b : Fin n → ℤ,
    SplitSS (d + 2) b ↔ SplitSS (d + 1) b := by sorry

end OMA.S_mo_203019
