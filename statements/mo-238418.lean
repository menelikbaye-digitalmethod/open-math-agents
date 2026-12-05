import Mathlib
/-! # Factoring Bessel functions into an amplitude and a phase
https://mathoverflow.net/questions/238418
-/
namespace OMA.S_mo_238418
open Real Set
noncomputable def J (ν x : ℝ) : ℝ := ∑' k : ℕ, (-1 : ℝ)^k * (x/2)^(2*(k:ℝ)+ν) / ((k.factorial : ℝ) * Gamma ((k:ℝ)+ν+1))
noncomputable def Ci (x : ℝ) := sin x / x - ∫ t in Ioi x, sin t / t^2
/-- Maclaurin coefficients of Ai, from y'' = x y and its standard initial values. -/
noncomputable def aiCoeff : ℕ → ℝ
  | 0 => 1 / ((3:ℝ)^(2/3:ℝ) * Gamma (2/3))
  | 1 => -1 / ((3:ℝ)^(1/3:ℝ) * Gamma (1/3))
  | 2 => 0
  | n+3 => aiCoeff n / (((n:ℝ)+3)*((n:ℝ)+2))
noncomputable def AiNeg (x : ℝ) := ∑' n : ℕ, aiCoeff n * (-x)^n
def Regular (f : ℝ → ℝ) := AnalyticOnNhd ℝ f (Ioi 0) ∧ ∀ n : ℕ, MonotoneOn (iteratedDeriv n f) (Ioi 0) ∨ AntitoneOn (iteratedDeriv n f) (Ioi 0)
def Factors (f A p : ℝ → ℝ) := Regular A ∧ Regular p ∧ ∀ x > 0, 0 < A x ∧ f x = A x * sin (p x)
def UniqueFactor (f : ℝ → ℝ) := ∃ A p, Factors f A p ∧ ∀ B q, Factors f B q → EqOn B A (Ioi 0) ∧ ∃ m : ℤ, ∀ x > 0, q x = p x + 2*π*m
 theorem main : (∀ ν : ℝ, 0 < ν → UniqueFactor (J ν)) ∧ UniqueFactor Ci ∧ UniqueFactor AiNeg := by sorry
end OMA.S_mo_238418
