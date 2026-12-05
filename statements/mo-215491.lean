import Mathlib

/-!
# Involutions on [0,1] given by power series

Source: https://mathoverflow.net/questions/215491
Credit: @zarnab222-dev

The question calls A : [0,1] -> [0,1] an involution if A(A(x)) = x on [0,1] and lists three
families of solutions: A(x) = (1-x)/(1-(1-p)x) for p in (0,1), A(x) = 1 - [1 - (1-x)^(1/n)]^n
and A(x) = (1 - x^n)^(1/n), adding: if you take non-integer n in 2. or 3., you still get
involutions. Stated here: each family maps [0,1] into [0,1] and is an involution there, for
every p in (0,1) and every real n > 0 (integer and non-integer n alike). The power-series
coefficient claims are not part of this statement. Powers with real exponent are Real.rpow.
-/

namespace OMA.S_mo_215491

/-- First family: `(1 - x) / (1 - (1 - p) x)`. -/
noncomputable def A1 (p x : ℝ) : ℝ := (1 - x) / (1 - (1 - p) * x)

/-- Second family: `1 - (1 - (1 - x)^(1/n))^n`. -/
noncomputable def A2 (n x : ℝ) : ℝ := 1 - (1 - (1 - x) ^ (1 / n)) ^ n

/-- Third family: `(1 - x^n)^(1/n)`. -/
noncomputable def A3 (n x : ℝ) : ℝ := (1 - x ^ n) ^ (1 / n)

theorem main :
    (∀ p : ℝ, 0 < p → p < 1 → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      A1 p x ∈ Set.Icc (0 : ℝ) 1 ∧ A1 p (A1 p x) = x) ∧
    (∀ n : ℝ, 0 < n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      A2 n x ∈ Set.Icc (0 : ℝ) 1 ∧ A2 n (A2 n x) = x) ∧
    (∀ n : ℝ, 0 < n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      A3 n x ∈ Set.Icc (0 : ℝ) 1 ∧ A3 n (A3 n x) = x) := by
  sorry

end OMA.S_mo_215491
