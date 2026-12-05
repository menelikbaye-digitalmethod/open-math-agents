import Mathlib

/-!
# Critical moments for Haar orthogonal matrices

Source: https://arxiv.org/html/2012.15851, Conjecture 1.7.

The inner integral averages the characteristic-polynomial modulus over the
unit circle. The outer integral is with respect to Haar probability on O(n).
-/

namespace OMA.S_arxiv_2012_15851

open MeasureTheory Filter
open scoped BigOperators Topology

local instance (n : ℕ) : MeasurableSpace (Matrix.orthogonalGroup (Fin n) ℝ) := borel _

/-- The Barnes G-function at 1 + z, written using its Weierstrass product
for the positive real z needed in the conjecture. -/
noncomputable def barnesGOneAdd (z : ℝ) : ℝ :=
  Real.exp (z / 2 * Real.log (2 * Real.pi) -
    (z + (1 + Real.eulerMascheroniConstant) * z ^ 2) / 2 +
    ∑' j : ℕ, let m := (j : ℝ) + 1
              m * Real.log (1 + z / m) - z + z ^ 2 / (2 * m))

noncomputable def circleAverage (f : ℝ → ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) / (2 * Real.pi)

noncomputable def charModulus {n : ℕ}
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (θ : ℝ) : ℝ :=
  ‖Matrix.det (1 - Complex.exp ((θ : ℂ) * Complex.I) •
    (A.val.map ((↑) : ℝ → ℂ)))‖

noncomputable def constant (k : ℝ) : ℝ :=
  let s := 1 / Real.sqrt k
  (k - 1) / Real.Gamma (1 - 1 / k) ^ k *
    circleAverage (fun θ => ‖(1 : ℂ) - Complex.exp (2 * (θ : ℂ) * Complex.I)‖ ^
      (k + Real.sqrt k - 2)) *
    (barnesGOneAdd s ^ 2 / barnesGOneAdd (2 * s)) ^ k

theorem main :
    ∀ μ : (n : ℕ) → Measure (Matrix.orthogonalGroup (Fin n) ℝ),
      (∀ n, IsProbabilityMeasure (μ n)) →
      (∀ n, (μ n).IsMulLeftInvariant) →
      ∀ k : ℝ, 1 < k →
        Tendsto (fun n : ℕ =>
          (∫ A, (circleAverage (fun θ =>
            charModulus A θ ^ (2 / Real.sqrt k))) ^ k ∂(μ n)) /
              ((n : ℝ) * Real.log n)) atTop (𝓝 (constant k)) := by
  sorry

end OMA.S_arxiv_2012_15851
