import Mathlib

/-! # Homotopy unites of a differential graded algebra
https://mathoverflow.net/questions/143878

External grading: degree n is a copy of the specified additive subgroup. Products and the unit use the ambient ring. Any unital DGA admits such a presentation using its direct sum ring. -/
namespace OMA.S_mo_143878

structure DGA where
  R : Type
  [ring : Ring R]
  G : ℤ → AddSubgroup R
  oneG : (1 : R) ∈ G 0
  mulG : ∀ {i j} {x y}, x ∈ G i → y ∈ G j → x*y ∈ G (i+j)
  d : ℤ → R →+ R
  dG : ∀ {i x}, x ∈ G i → d i x ∈ G (i+1)
  dd : ∀ {i x}, x ∈ G i → d (i+1) (d i x) = 0
  leib : ∀ {i j x y}, x ∈ G i → y ∈ G j → d (i+j) (x*y) = d i x*y + (if Even i then x*d j y else -(x*d j y))
instance (A : DGA) : Ring A.R := A.ring

structure Mor (A B : DGA) where
  f : ℤ → A.R →+ B.R
  graded : ∀ {i x}, x ∈ A.G i → f i x ∈ B.G i
  one : f 0 1 = 1
  mul : ∀ {i j x y}, x ∈ A.G i → y ∈ A.G j → f (i+j) (x*y) = f i x * f j y
  chain : ∀ {i x}, x ∈ A.G i → f (i+1) (A.d i x) = B.d i (f i x)

def Boundary (A : DGA) (i : ℤ) (x : A.R) := ∃ t ∈ A.G (i-1), A.d (i-1) t = x

def Quasi {A B : DGA} (F : Mor A B) := ∀ i : ℤ,
  (∀ x ∈ A.G i, A.d i x = 0 → Boundary B i (F.f i x) → Boundary A i x) ∧
  (∀ y ∈ B.G i, B.d i y = 0 → ∃ x ∈ A.G i, A.d i x = 0 ∧ Boundary B i (y-F.f i x))

def Strict (B : DGA) (b : B.R) := ∃ x ∈ B.G 0, x*b = 1 ∧ b*x = 1

def HomInv (B : DGA) (b : B.R) := ∃ x ∈ B.G 0, Boundary B 0 (x*b-1) ∧ Boundary B 0 (b*x-1)

theorem main : ∀ A : DGA, ∃ (B : DGA) (F : Mor A B), Quasi F ∧ ∀ b ∈ B.G 0, Strict B b ↔ HomInv B b := by sorry
end OMA.S_mo_143878
