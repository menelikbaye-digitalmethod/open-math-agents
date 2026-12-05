import Mathlib

/-!
Sharp Gagliardo–Nirenberg inequality outside the unit ball (critical dimension three).
Source: https://mathoverflow.net/questions/117478
Credit: @RGerhardt-Pressmind

No zero boundary condition is imposed. Restrictions of smooth compactly supported
ambient functions are dense in H¹ of this smooth exterior domain. In dimension
three the Sobolev embedding also gives convergence in L⁴. Thus the admissible
constants on this test class are exactly the admissible H¹ constants.
-/
namespace OMA.S_mo_117478

open MeasureTheory
abbrev Space := EuclideanSpace ℝ (Fin 3)
def exterior : Set Space := {x | 1 < ‖x‖}
noncomputable def den (m e : ℝ) : ℝ := Real.sqrt m * (Real.sqrt e)^3

def admissible (s : Set Space) : Set ℝ := {C | 0 ≤ C ∧
  ∀ u : Space → ℝ, ContDiff ℝ ⊤ u → HasCompactSupport u →
    (∫ x in s, (u x)^4) ≤ C * den (∫ x in s, (u x)^2) (∫ x in s, ‖fderiv ℝ u x‖^2)}

def half : Set Space := {x | 0 < x 0}
def cap (n : ℕ) : Set Space := {x | 0 < 2*x 0 + (1/((n:ℝ)+1))*‖x‖^2}

theorem main : ∃ c : ℝ, IsLeast (admissible Set.univ) c ∧
    IsLeast (admissible exterior) (2*c) := by
  sorry

end OMA.S_mo_117478
