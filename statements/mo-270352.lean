import Mathlib

/-!
# A Sylvester-Gallai theorem for graphs of polynomials of degree at most d

Source: https://mathoverflow.net/questions/270352

The question recalls the Sylvester-Gallai theorem (finitely many points in the Euclidean plane are
either all collinear, or there is a line which contains exactly two of them) and asks whether it
can be generalised as follows:

  Let a finite set of ≥ d + 1 points in the plane with pairwise distinct x coordinates be given.
  Assume that any graph of a degree ≤ d polynomial through any d + 1 of the points passes through
  at least one more of the given points. Prove that all the given points belong to the graph of a
  polynomial of degree ≤ d.

`main` states this generalisation, for every `d ≥ 1`.

Conventions.
* The plane is `ℝ × ℝ`; a point `p` has x coordinate `p.1` and y coordinate `p.2`. The given finite
  set of points is `S : Finset (ℝ × ℝ)`, with at least `d + 1` elements.
* Pairwise distinct x coordinates: two points of `S` with the same first coordinate are equal.
* A polynomial of degree at most `d` is a `P : Polynomial ℝ` with `P.natDegree ≤ d` (this includes
  the constants and the zero polynomial). Its graph passes through `p` when `P.eval p.1 = p.2`.
* Hypothesis: for every subset `T` of `S` with exactly `d + 1` points and every polynomial `P` of
  degree at most `d` whose graph passes through all points of `T`, the graph of `P` passes through
  some point of `S` that is not in `T`.
* Conclusion: there is one polynomial of degree at most `d` whose graph passes through all points
  of `S`.
* The degree `d` is a positive integer. For `d = 1` this is the Sylvester-Gallai theorem for point
  sets with distinct x coordinates: graphs of polynomials of degree at most 1 are exactly the
  non-vertical lines, and no vertical line contains two of the points. For `d = 0` the sentence of
  the question fails for a trivial reason (take the four points (0,0), (1,0), (2,1), (3,1): every
  horizontal line through one of them contains another one, and they are not on one horizontal
  line), so `d = 0` is not part of the generalisation that is asked about.
-/

namespace OMA.S_mo_270352

theorem main : ∀ d : ℕ, 1 ≤ d → ∀ S : Finset (ℝ × ℝ),
    d + 1 ≤ S.card →
    (∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q) →
    (∀ T : Finset (ℝ × ℝ), T ⊆ S → T.card = d + 1 →
      ∀ P : Polynomial ℝ, P.natDegree ≤ d → (∀ p ∈ T, P.eval p.1 = p.2) →
        ∃ q ∈ S, q ∉ T ∧ P.eval q.1 = q.2) →
    ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧ ∀ p ∈ S, P.eval p.1 = p.2 := by
  sorry

end OMA.S_mo_270352
