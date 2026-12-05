import OMAReductions.R_OeisA160324_conjecture4_R1
import Mathlib

/-! Sun's signed universality theorem supplies a point on the completed
quadratic form. After dilation by seven a signed point can be moved into
the natural polygonal quadrant. This gives all inputs congruent to 8 modulo
49 and leaves the corresponding primitive cases. -/
namespace OMA.R_OeisA160324_conjecture4_R1_H1_R1

/-- Sun's 2015 signed representation theorem. -/
def H1 : Prop := ∀ n : ℕ, ∃ x y z : ℤ,
  24*x^2+(6*y-1)^2+3*(4*z-1)^2=24*(n:ℤ)+4

/-- A signed representation acquires nonnegative indices after dilation. -/
def H2 : Prop := ∀ x y z : ℤ, ∃ X Y Z : ℕ,
  24*(X:ℤ)^2+(6*(Y:ℤ)-1)^2+3*(4*(Z:ℤ)-1)^2 =
    49*(24*x^2+(6*y-1)^2+3*(4*z-1)^2)

/-- The natural quadrant for the remaining residue classes. -/
def H3 : Prop := ∀ n : ℕ, n%49≠8 → ∃ (x : ℕ) (u v : ℤ),
  -1≤u ∧ u%6=5 ∧ -1≤v ∧ v%4=3 ∧ 24*(n:ℤ)+4=24*(x:ℤ)^2+u^2+3*v^2

theorem main : H1 → H2 → H3 → OMA.R_OeisA160324_conjecture4_R1.H1 := by
  intro signed dilation remaining n
  by_cases h : n%49=8
  · obtain ⟨x,y,z,e⟩ := signed (n/49)
    obtain ⟨X,Y,Z,scaled⟩ := dilation x y z
    have q : n=49*(n/49)+8 := by omega
    have qz : (n:ℤ)=49*((n/49:ℕ):ℤ)+8 := by exact_mod_cast q
    exact ⟨X,6*(Y:ℤ)-1,4*(Z:ℤ)-1,by omega,by omega,by omega,by omega,by omega⟩
  · exact remaining n h

end OMA.R_OeisA160324_conjecture4_R1_H1_R1
