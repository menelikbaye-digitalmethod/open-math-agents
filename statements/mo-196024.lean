import Mathlib

/-!
# Points on k circles

Source: https://mathoverflow.net/questions/196024
Credit: @harryxo

For each positive integer k, the question asks for bounds on the smallest number
f(k) such that a finite planar set lies on k circles whenever every f(k)-point
subset lies on k circles.

Formalization notes.

* The complex plane represents the real Euclidean plane. A circle has a center
  in that plane and a strictly positive real radius. Points lie on its boundary.
* A cover is an indexed family of k circles. Circles may be repeated, so this
  also expresses coverability by at most k circles.
* The test at size n applies to sets with at least n points, so n-point
  subsets exist. Smaller sets can still be tested at smaller sizes.
* The theorem gives the bounds 2k + 1 and (k + 1)². It exhibits a valid
  threshold and bounds every valid threshold from below, hence bounds the
  least valid threshold asked for in the question.
-/

namespace OMA.S_mo_196024

def Covered (k : ℕ) (s : Finset ℂ) : Prop :=
  ∃ (center : Fin k → ℂ) (radius : Fin k → ℝ),
    (∀ i, 0 < radius i) ∧
      ∀ z ∈ s, ∃ i, Complex.normSq (z - center i) = radius i ^ 2

def Threshold (k n : ℕ) : Prop :=
  ∀ s : Finset ℂ, n ≤ s.card →
    (∀ t ⊆ s, t.card = n → Covered k t) → Covered k s

theorem main : ∀ k : ℕ, 0 < k →
    Threshold k ((k + 1) ^ 2) ∧ ∀ n : ℕ, Threshold k n → 2 * k + 1 ≤ n := by
  sorry

end OMA.S_mo_196024
