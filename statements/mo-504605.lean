import Mathlib

/-!
Title: How to deform the geometric realization of a precubical set as directed space to put a point in the middle of a cube?
Source: https://mathoverflow.stackexchange.com/questions/504605

We test the asserted boundary-relative deformation on the representable
precubical 2-cube (one square with its ordinary faces). On this single
cube the standard directed paths are continuous coordinatewise
nondecreasing paths.
-/
namespace OMA.S_mo_504605

noncomputable section

abbrev I := ↥(Set.Icc (0 : ℝ) 1)
abbrev Square := I × I

def endpoint0 : I := ⟨0, by norm_num⟩
def endpoint1 : I := ⟨1, by norm_num⟩
def midpoint : I := ⟨1 / 2, by norm_num⟩

def center : Square := (midpoint, midpoint)

def boundary (z : Square) : Prop :=
  z.1.val = 0 ∨ z.1.val = 1 ∨ z.2.val = 0 ∨ z.2.val = 1

def interior (z : Square) : Prop :=
  0 < z.1.val ∧ z.1.val < 1 ∧ 0 < z.2.val ∧ z.2.val < 1

def Directed (γ : I → Square) : Prop := Continuous γ ∧ Monotone γ

def Reaches (a b : Square) : Prop :=
  ∃ γ : I → Square, Directed γ ∧ γ endpoint0 = a ∧ γ endpoint1 = b

theorem main :
    (∀ a b : Square, Reaches a b ↔ a ≤ b) ∧
    ∃ p : Square, interior p ∧ p ≠ center ∧
      ¬ ∃ f : Square ≃ₜ Square,
        (∀ γ : I → Square, Directed γ → Directed (f ∘ γ)) ∧
        (∀ γ : I → Square, Directed γ → Directed (f.symm ∘ γ)) ∧
        (∀ z : Square, boundary z → f z = z) ∧ f p = center := by
  sorry

end
end OMA.S_mo_504605
