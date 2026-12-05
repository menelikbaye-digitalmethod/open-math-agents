import Mathlib

/-! Source: https://mathoverflow.net/questions/331407 -/

namespace OMA.S_mo_331407

noncomputable def f (n : ℕ) (t u : ℝ) : ℝ :=
  (1 - u) ^ n * Real.log (1 - u) / (1 - u * t) ^ (n + 1)

noncomputable def pTerm (n k : ℕ) (u : ℝ) : ℝ :=
  (-1) ^ k * ((n.descFactorial k : ℕ) : ℝ) * (1 - u) ^ (n - k)

noncomputable def logTerm (k : ℕ) (u : ℝ) : ℝ :=
  match k with
  | 0 => Real.log (1 - u)
  | k + 1 => (-1 : ℝ) ^ (k + 1) *
      ((-1 : ℝ) ^ k * k.factorial * (1 - u) ^ (-1 - (k : ℤ)))

noncomputable def denTerm (n k : ℕ) (t u : ℝ) : ℝ :=
  t ^ k * ((-1 : ℝ) ^ k *
    ((∏ j ∈ Finset.range k, ((-(n + 1 : ℤ) : ℝ) - j)) *
      (1 - u * t) ^ (-(n + 1 : ℤ) - (k : ℤ))))

noncomputable def bound (n : ℕ) (t u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
    |(n.choose i : ℝ) * ((i.choose j : ℝ) * pTerm n j u * logTerm (i - j) u) *
      denTerm n (n - i) t u|

/-- An explicit bound from the two applications of Leibniz's rule. -/
theorem main : ∀ (n : ℕ) (t u : ℝ),
    2 ≤ n → 0 < t → t < 1 → 0 < u → u < 1 →
    |iteratedDeriv n (f n t) u| ≤ bound n t u := by sorry

end OMA.S_mo_331407
