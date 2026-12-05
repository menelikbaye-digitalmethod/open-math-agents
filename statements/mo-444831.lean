import Mathlib

/-! Source: https://mathoverflow.net/questions/444831 -/

namespace OMA.S_mo_444831

open scoped BigOperators

-- For negative bases use the real part of the principal complex power, as in Real.rpow.
noncomputable def term {ι : Type*} (a r : ι → ℝ) (i : ι) (k : ℕ) (x : ℂ) : ℂ :=
  (a i : ℂ) * (Complex.log (r i : ℂ) * x) ^ k / k.factorial

noncomputable def approx {ι : Type*} (s : Finset ι) (a r : ι → ℝ) (N : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range N, Polynomial.monomial k
    (∑ i ∈ s.filter (fun i => r i ≠ 0), term a r i k 1)

/-- A sum of real powers with real coefficients admits an explicit precomputed polynomial approximation on every bounded interval, with the zero-base term handled exactly. -/
theorem main : ∀ {ι : Type} (s : Finset ι) (a r : ι → ℝ) (R ε : ℝ),
    0 ≤ R → 0 < ε →
    ∃ N : ℕ, ∀ x : ℝ, |x| ≤ R →
      |(∑ i ∈ s, a i * r i ^ x) -
        (((approx s a r N).eval (x : ℂ)).re +
          if x = 0 then ∑ i ∈ s.filter (fun i => r i = 0), a i else 0)| < ε := by sorry

end OMA.S_mo_444831
