import Mathlib
namespace OMA.S_oeis_a358560

/-- Seiichi Manyama's factorial sum, with zero-based indexing. -/
noncomputable def a (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n/3+1),
    ((n-k).factorial : ℝ) / ((k.factorial:ℝ)*(n-3*k).factorial)

noncomputable def X (n : ℕ) : ℝ := n/3
noncomputable def h (n : ℕ) : ℝ := (X n)^(1/3:ℝ)
noncomputable def A : ℝ := (2:ℝ)^(1/3:ℝ)

/-- With X=n/3, h=(n/3)^(1/3), A=2^(1/3), this is
2^(2n/3) * n^(n/3) / (3^(n/3) * exp(n/3 - 2^(1/3)*(n/3)^(2/3)
  + n^(1/3)/(2^(4/3)*3^(7/3)))). -/
noncomputable def normal (n : ℕ) : ℝ :=
  (4:ℝ)^(X n)*(X n)^(X n)*Real.exp (-X n + A*(h n)^2-A^2*(h n)/36)

noncomputable def constant : ℝ := Real.sqrt 2*Real.exp (-1/81)/3

open Filter in
def Statement : Prop := Tendsto (fun n : ℕ => a n / normal n) atTop (nhds constant)

theorem main : Statement := by sorry
end OMA.S_oeis_a358560
