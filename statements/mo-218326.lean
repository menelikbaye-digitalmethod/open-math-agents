import Mathlib

/-!
# A tail bound for the norm of a whitened Gaussian matrix

Source: https://mathoverflow.net/questions/218326
Credit: axk (MathOverflow question); Davidson and Szarek,
https://case.edu/artsci/math/szarek/TeX/DavSzaHB.pdf, Theorem II.13.

For independent standard Gaussian A and B, bound the operator norm
of (BBᵀ)^(-1/2)A by the ratio of the largest singular value of A
to the smallest singular value of B. The stated bound is in the
regime where the lower estimate for the denominator is positive.
A second estimate covers all m ≥ k, including square B, using
the distance from each column of a square Gaussian submatrix to
the span of the other columns.
-/

namespace OMA.S_mo_218326

open MeasureTheory

abbrev Mat (k n : ℕ) := Matrix (Fin k) (Fin n) ℝ

local instance (k n : ℕ) : MeasurableSpace (Mat k n) :=
  inferInstanceAs (MeasurableSpace (Fin k → Fin n → ℝ))

noncomputable def gaussianMatrix (k n : ℕ) : Measure (Mat k n) :=
  Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1

noncomputable def norm₂ {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, x i ^ 2)

def Good {k n m : ℕ} (A : Mat k n) (B : Mat k m) (C : ℝ) : Prop :=
  let Q := B * B.transpose
  IsUnit Q.det ∧
    ∃ S : Mat k k, S.PosDef ∧ S * S = Q⁻¹ ∧
      ∀ x : Fin n → ℝ, norm₂ ((S * A).mulVec x) ≤ C * norm₂ x

noncomputable def probabilityGood (k n m : ℕ) (C : ℝ) : ℝ :=
  (((gaussianMatrix k n).prod (gaussianMatrix k m)) {z | Good z.1 z.2 C}).toReal

theorem main :
    (∀ (k n m : ℕ) (s t : ℝ), 0 < k → k ≤ n → 0 < s → 0 < t →
      Real.sqrt k + s < Real.sqrt m →
      let C := (Real.sqrt n + Real.sqrt k + t) / (Real.sqrt m - Real.sqrt k - s)
      1 - Real.exp (-(s ^ 2) / 2) - Real.exp (-(t ^ 2) / 2) ≤ probabilityGood k n m C) ∧
    (∀ (k n m : ℕ) (s t : ℝ), 0 < k → k ≤ n → k ≤ m → 0 < s → 0 < t →
      let C := (Real.sqrt n + Real.sqrt k + t) / s
      1 - (k : ℝ) * Real.sqrt k * s - Real.exp (-(t ^ 2) / 2) ≤ probabilityGood k n m C) := by
  sorry

end OMA.S_mo_218326
