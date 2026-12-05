import Mathlib

/-!
# Sum of two parts of a continuous stochastic process

Source: https://mathoverflow.net/questions/210059
Credit: @joaonevess

The question asks whether the family e_i(t) + e_i(t+1) is a basis for L²[0,1],
given the basis e_i of L²(0,2). In the post's words, the request is to
check whether the displayed family is a basis for L²[0,1] or not.

A basis is read as a real orthonormal Hilbert basis, as in the
Karhunen–Loève expansion, and the countable indexing is left invariant
under relabeling. Both intervals use restricted Lebesgue measure. Using
half-open intervals gives the same L² spaces because endpoints are null.
The equality is almost everywhere, as required for L² classes. The
basis question is deterministic and independent of the choice of the
centered process used to motivate the fold.

The thread's Fourier answer gives the obstruction: a nonzero basis
vector can cancel with its unit translate. The displayed Fourier
frequencies there need correction for the interval of length two.
The proof uses the same cancellation with a normalized step function
extended to a Hilbert basis. Its two values are opposite on the two
halves, so the image has a zero member and cannot even be linearly
independent.
-/

namespace OMA.S_mo_210059

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable abbrev intervalMeasure (a : ℝ) : Measure ℝ := volume.restrict (Ioc 0 a)

noncomputable abbrev IntervalL2 (a : ℝ) := Lp ℝ 2 (intervalMeasure a)

theorem main :
  ∀ (ι : Type) [Countable ι] (b : HilbertBasis ι ℝ (IntervalL2 2)),
    ∃ c : HilbertBasis ι ℝ (IntervalL2 1),
      ∀ i, ∀ᵐ t ∂intervalMeasure 1, c i t = b i t + b i (t + 1) := by
  sorry

end OMA.S_mo_210059
