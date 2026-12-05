import Mathlib

/-!
# Hilliard's successive logarithmic-integral floors

The real li(x)=Ei(log x) and the integral from 2 displayed in the formula
line differ by li(2). The conjecture holds with both choices.
For positive t, the series for Ei(t) is DLMF 6.6.1.
Sources: https://oeis.org/A111495, https://oeis.org/A111497,
and https://dlmf.nist.gov/6.6.E1 .
-/
namespace OMA.S_oeis_a111495

noncomputable def summand (k : ℕ) (t : ℝ) : ℝ :=
  t^(k+1) / ((k+1).factorial : ℝ) / (k+1)

noncomputable def primitive (t : ℝ) : ℝ := Real.log t + ∑' k, summand k t

/-- Value at exp(t), with the flag selecting the integral from 2. -/
noncomputable def li (offset : Bool) (t : ℝ) : ℝ :=
  primitive t + if offset then -primitive (Real.log 2) else Real.eulerMascheroniConstant

noncomputable def a (offset : Bool) (n : ℕ) : ℤ :=
  ⌊(10:ℝ)^n/li offset ((n:ℝ)*Real.log 10)-1⌋

theorem main :
    (∀ x : ℝ, 2 ≤ x → li true (Real.log x) = ∫ u in (2:ℝ)..x, 1 / Real.log u) ∧
    ∀ offset : Bool, (a offset 2-a offset 1=2 ∧ a offset 4-a offset 3=3) ∧
      ∀ n : ℕ, 1 ≤ n → a offset (n+1)-a offset n=2 ∨ a offset (n+1)-a offset n=3 := by
  sorry

end OMA.S_oeis_a111495
