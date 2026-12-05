import Mathlib

/-!
# OEIS A282794: Indices k of nontrivial Riemann zeta zeros such that
floor(Im(zetazero(k))/(2*Pi)*log(Im(zetazero(k))/(2*Pi*e)) + 7/8) - k + 1 = -1.

Source: https://oeis.org/A282794
Reformulation: the floor equals k - 2.
`a` is a computable table of the listed terms (offset 1).
-/

namespace OMA.S_oeis_a282794

noncomputable def zeroCount (T : ℝ) : ℕ :=
  {s : ℂ | riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T}.ncard

noncomputable def gam (k : ℕ) : ℝ := sInf {T : ℝ | k ≤ zeroCount T}

noncomputable def Y (k : ℕ) : ℝ :=
  gam k / (2 * Real.pi) * Real.log (gam k / (2 * Real.pi * Real.exp 1)) + 7 / 8

def P (k : ℕ) : Prop := ⌊Y k⌋ - (k : ℤ) + 1 = -1

def a (n : ℕ) : ℕ :=
  [136,213,256,379,399,509,531,580,639,696,705,779,795,809,871,994,1018,1048,1073,1088,1096,1113,1137,1158,1167,1209,1233,1265,1296,1321,1331,1346,1404,1445,1487].getD (n - 1) 0

theorem main : ∀ k : ℕ, 1 ≤ k → (P k ↔ ⌊Y k⌋ = (k : ℤ) - 2) := by
  sorry

end OMA.S_oeis_a282794
