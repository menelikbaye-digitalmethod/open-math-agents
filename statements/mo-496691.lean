import Mathlib
/-! # Exceptional isometries between modular curves
https://mathoverflow.net/questions/496691 -/
namespace OMA.S_mo_496691
abbrev M := Matrix (Fin 2) (Fin 2) ℝ
abbrev Z := Matrix (Fin 2) (Fin 2) ℤ
def realMat (A : Z) : M := A.map (Int.castRingHom ℝ)
def integralSL : Set M := {B | ∃ A : Z, A.det = 1 ∧ realMat A = B}
/-- Full inverse image of the projective principal congruence group. -/
def Gamma (p : ℕ) : Set M := {B | ∃ A : Z, A.det = 1 ∧ realMat A = B ∧
  ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ i j, (p : ℤ) ∣ A i j - s * (1 : Z) i j}
def conjSet (C : M) (S : Set M) := (fun A => C * A * C.adjugate) '' S
theorem main : ∀ p : ℕ, 2 ≤ p → ∃ C : M, C.det = 1 ∧ conjSet C (Gamma p) ⊆ integralSL ∧
  ∀ D ∈ integralSL, conjSet D (Gamma p) ≠ conjSet C (Gamma p) := by sorry
end OMA.S_mo_496691
