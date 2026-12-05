import Mathlib

open scoped BigOperators

namespace OMA.S_mo_157383

noncomputable def falling (x : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (x - (j : ℂ))

noncomputable def newton (x : ℂ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), falling x m / (m.factorial : ℂ) *
    ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * (-1) ^ (m - k) * f k

noncomputable def rationalSum (x : ℂ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  falling x n / (n.factorial : ℂ) *
    ∑ k ∈ Finset.range (n + 1),
      (x - (n : ℂ)) / (x - (k : ℂ)) * (n.choose k : ℂ) * (-1) ^ (n - k) * f k

noncomputable def baryWeight (x : ℂ) (n k : ℕ) : ℂ :=
  (-1) ^ k / ((x - (k : ℂ)) * (k.factorial : ℂ) * ((n - k).factorial : ℂ))

noncomputable def barycentric (x : ℂ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  (∑ k ∈ Finset.range (n + 1), baryWeight x n k * f k) /
    (∑ k ∈ Finset.range (n + 1), baryWeight x n k)

/-- The three finite approximants agree at every argument where the rational
expressions are defined, so their limits agree whenever they converge.
Source: https://mathoverflow.net/questions/157383 -/
theorem main :
    ∀ (f : ℕ → ℂ) (x : ℂ), (∀ k : ℕ, x ≠ (k : ℂ)) →
      ∀ n : ℕ, newton x f n = rationalSum x f n ∧
        rationalSum x f n = barycentric x f n := by
  sorry

end OMA.S_mo_157383
