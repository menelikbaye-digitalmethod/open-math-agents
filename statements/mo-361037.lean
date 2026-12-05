import Mathlib

/-! Source: https://mathoverflow.net/questions/361037 -/

namespace OMA.S_mo_361037

open MeasureTheory Set

/-- Recover the conditional density given k sample points in a cell from
the conditional density given one point. Given the cell area s, the
counts have Poisson or binomial likelihood, respectively. The factors
independent of s cancel upon normalization. We work with densities on
(0,1), so there are no endpoint atoms that conditioning on one point
could have discarded. -/
theorem main :
    ∀ (f : ℝ → ℝ),
      let μ := volume.restrict (Ioo (0 : ℝ) 1)
      let normalize := fun u : ℝ → ℝ => fun s => u s / ∫ x, u x ∂μ
      let post := fun w : ℝ → ℝ => normalize (fun s => f s * w s)
      let poisson := fun (lam : ℝ) (k : ℕ) (s : ℝ) => Real.exp (-lam * s) * s ^ k
      let binomial := fun (n k : ℕ) (s : ℝ) => s ^ k * (1 - s) ^ (n - k)
      (∀ (lam : ℝ) (k : ℕ), 0 < lam →
        (∫ s, f s * poisson lam 1 s ∂μ) ≠ 0 →
        ∀ s ∈ Ioo (0 : ℝ) 1,
          post (poisson lam k) s =
            normalize (fun x => post (poisson lam 1) x * (x ^ k / x)) s) ∧
      (∀ (n k : ℕ), 0 < n → k ≤ n →
        (∫ s, f s * binomial n 1 s ∂μ) ≠ 0 →
        ∀ s ∈ Ioo (0 : ℝ) 1,
          post (binomial n k) s =
            normalize (fun x => post (binomial n 1) x *
              (x ^ k * (1 - x) ^ (n - k) / (x * (1 - x) ^ (n - 1)))) s) := by sorry

end OMA.S_mo_361037
