import Mathlib
/-! # Representation-finiteness vs. τ-tilting-finiteness
https://mathoverflow.net/questions/281646 -/
namespace OMA.S_mo_281646
/-- Matrix models of all finite modules over ℚ[x,y]/(x,y)², in a chosen basis. -/
structure Rep where
  n : ℕ
  X : Matrix (Fin n) (Fin n) ℚ
  Y : Matrix (Fin n) (Fin n) ℚ
  xx : X * X = 0
  xy : X * Y = 0
  yx : Y * X = 0
  yy : Y * Y = 0

def Hom (A B : Rep) (T : Matrix (Fin B.n) (Fin A.n) ℚ) : Prop :=
  T * A.X = B.X * T ∧ T * A.Y = B.Y * T

def Iso (A B : Rep) : Prop := ∃ T S, Hom A B T ∧ Hom B A S ∧ S * T = 1 ∧ T * S = 1

def Brick (A : Rep) : Prop := 0 < A.n ∧ ∀ T, Hom A A T → T ≠ 0 → IsUnit T

def Indec (A : Rep) : Prop := 0 < A.n ∧ ∀ T, Hom A A T → T * T = T → T = 0 ∨ T = 1

def FinTypes (P : Rep → Prop) : Prop := ∃ L : Finset Rep, ∀ A, P A → ∃ B ∈ L, Iso A B

/-- By the brick criterion finite brick type is τ-tilting finiteness. -/
theorem main : FinTypes Brick → FinTypes Indec := by sorry
end OMA.S_mo_281646
