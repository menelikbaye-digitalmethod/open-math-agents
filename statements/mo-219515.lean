import Mathlib

/-! # Ascertain properties of a new kind of rectilinear-convex set
https://mathoverflow.net/questions/219515 -/
namespace OMA.S_mo_219515
open Set
abbrev Plane := ℝ × ℝ

def RectConvex (S : Set Plane) : Prop :=
  (∀ x y a b : ℝ, (a,y) ∈ S → (b,y) ∈ S → a ≤ x → x ≤ b → (x,y) ∈ S) ∧
  (∀ x y a b : ℝ, (x,a) ∈ S → (x,b) ∈ S → a ≤ y → y ≤ b → (x,y) ∈ S)

def CRBase (P S : Set Plane) : Prop :=
  P ⊆ S ∧ IsConnected S ∧ RectConvex S

def CR (P S : Set Plane) : Prop :=
  CRBase P S ∧ ∀ T : Set Plane, CRBase P T → T ⊆ S → S = T

def IsUCR (P U : Set Plane) : Prop := ∀ x, x ∈ U ↔ ∃ S, CR P S ∧ x ∈ S

theorem main : (∀ P : Set Plane, ∃! U, IsUCR P U) ∧
    ¬ Countable {S : Set Plane // CR {(0,0), (1,1)} S} := by sorry
end OMA.S_mo_219515
