import Mathlib

/-! Source: https://mathoverflow.net/questions/400670/finding-tighter-upper-bound-of-a-complicated-function
The source asks for the maximum and explicitly requests a uniform upper bound below 1.41.
Here `sourceRatio` is its expression, with `p = 1-x` and `stepSize n p = 1-r`.
-/

open Finset

namespace OMA.S_mo_400670

noncomputable def mass (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (n.choose j : ℝ) * p^j * (1-p)^(n-j)

noncomputable def occupied (n : ℕ) (p : ℝ) : ℝ := 1 - (1-p)^n

noncomputable def twiceOccupied (n : ℕ) (p : ℝ) : ℝ := occupied n p - mass n p 1

noncomputable def stepSize (n : ℕ) (p : ℝ) : ℝ := (1 + (n : ℝ)*p)⁻¹

noncomputable def average (j : ℕ) (d : ℝ) : ℝ :=
  (1 - (1-d)^(j+1))/(d*((j : ℝ)+1))

noncomputable def rejection (n : ℕ) (p : ℝ) : ℝ :=
  (∑ j ∈ range n, mass n p (j+1) * (1 - average j (stepSize n p))) / occupied n p

noncomputable def ratio (n : ℕ) (p : ℝ) : ℝ :=
  let a := occupied n p + twiceOccupied n p * rejection n p
  occupied n p / (1 - (1 - a / n)^n)

/-- The conditional acceptance probability called `u` in the source. -/
noncomputable def acceptance (n : ℕ) (p : ℝ) : ℝ :=
  (∑ j ∈ range n, mass n p (j+1) * average j (stepSize n p)) / occupied n p

noncomputable def sourceRatio (n : ℕ) (x : ℝ) : ℝ :=
  let p := 1-x
  let f := 1-x^n
  let u := acceptance n p
  f/(1-(1-(f+(f-(n:ℝ)*x^(n-1)*p)*(1-u))/n)^n)

theorem main : ∀ (n : ℕ), 0 < n → ∀ x ∈ Set.Ico (0:ℝ) 1, sourceRatio n x ≤ (176:ℝ)/125 := by sorry

end OMA.S_mo_400670
