import Mathlib

open MeasureTheory Finset

namespace OMA.S_mo_71471

/-- The product of powers of the sum of squares and the ordinary sum, integrated over the box. -/
noncomputable def boxMoment (b a : ℝ) (n k m : ℕ) : ℝ :=
  ∫ x : Fin n → ℝ, (∑ i, x i ^ 2) ^ k * (∑ i, x i) ^ m
    ∂Measure.pi (fun _ : Fin n => volume.restrict (Set.Ioc b a))

/-- Each reversed coordinate interval contributes a sign. -/
noncomputable def orientedBoxMoment (b a : ℝ) (n k m : ℕ) : ℝ :=
  if b ≤ a then boxMoment b a n k m else (-1 : ℝ) ^ n * boxMoment a b n k m

/-- The univariate moment for a coordinate of the box. -/
noncomputable def moment (b a : ℝ) (j : ℕ) : ℝ :=
  (a ^ (j + 1) - b ^ (j + 1)) / (j + 1)

/-- Evaluate the box moment by repeatedly adding a coordinate. -/
noncomputable def boxTable (b a : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, k, m => if k = 0 ∧ m = 0 then 1 else 0
  | n + 1, k, m =>
    ∑ p ∈ range (k + 1), ∑ q ∈ range (m + 1),
      (k.choose p : ℝ) * (m.choose q : ℝ) *
        moment b a (2 * p + q) * boxTable b a n (k - p) (m - q)

/-- A closed formula and a two-index recurrence for the multinomial integral. -/
theorem main : ∀ (b a : ℝ) (n k m : ℕ),
    orientedBoxMoment b a n k m = boxTable b a n k m ∧
    orientedBoxMoment b a n k m =
      ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
        ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
          (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) *
            ∏ i, moment b a (2 * p i + q i) := by
  sorry

end OMA.S_mo_71471
