import Mathlib

namespace OMA.S_arxiv_2306_09268

open MeasureTheory
open scoped BigOperators

private abbrev E (n : ℕ) := Fin n → ℝ

private def dot {n : ℕ} (x y : E n) : ℝ :=
  ∑ i, x i * y i

private def polarAt {n : ℕ} (K : Set (E n)) (x : E n) : Set (E n) :=
  {y | ∀ z ∈ K, dot y (z - x) ≤ 1}

private noncomputable def forwardBall {n : ℕ} (K : Set (E n)) (c : E n) (r : ℝ) :
    Set (E n) :=
  (fun y : E n => c + (1 - Real.exp (-r)) • (y - c)) '' K

/-- Holmes–Thompson volume multiplied by the volume of the Euclidean
unit ball. This common factor cancels in both comparisons. -/
private noncomputable def funkVolume {n : ℕ} (K : Set (E n)) (c : E n) (r : ℝ) :
    ℝ :=
  ∫ x in forwardBall K c r, (volume (polarAt K x)).toReal

private def simplex (n : ℕ) : Set (E n) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1}

private noncomputable def barycenter (n : ℕ) : E n :=
  fun _ => 1 / ((n : ℝ) + 1)

/-- Faifman, Vernicos and Walsh, arXiv:2306.09268, Conjecture 1.1
and the following nonsymmetric conjecture
(https://arxiv.org/html/2306.09268).
The centered simplex gives the unrestricted minimum. Under central
symmetry the lower bound is the explicit Hanner-polytope volume.
Translation puts the center of the compared ball at the origin. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∀ (K : Set (E n)), Convex ℝ K → IsCompact K →
      (0 : E n) ∈ interior K →
      ∀ r : ℝ, 0 < r →
        funkVolume (simplex n) (barycenter n) r ≤ funkVolume K 0 r ∧
        ((∀ x : E n, x ∈ K ↔ -x ∈ K) →
          (2 : ℝ) ^ n / (n.factorial : ℝ) * (Real.log (2 * Real.exp r - 1)) ^ n ≤
            funkVolume K 0 r) := by
  sorry

end OMA.S_arxiv_2306_09268
