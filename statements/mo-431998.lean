import Mathlib
/-! # Differential invariants and Lie symmetries
https://mathoverflow.net/questions/431998

Consider translations of the independent variable on graphs u(x). The first-order
differential invariant is the slope p = u_x. `Sym` describes invertible smooth
point transformations preserving p under first prolongation: the image tangent
of (1,p) is a nonzero multiple of (1,p). -/
namespace OMA.S_mo_431998
abbrev P := ℝ × ℝ
def Sym (F : P → P) : Prop :=
  ContDiff ℝ ⊤ F ∧ (∃ G : P → P, ContDiff ℝ ⊤ G ∧ Function.LeftInverse G F ∧ Function.RightInverse G F) ∧
  ∀ (z : P) (p : ℝ), ∃ a : ℝ, a ≠ 0 ∧ HasDerivAt (fun t : ℝ => F (z + t • ((1,p) : P))) (a • ((1,p) : P)) 0

def shift (b : ℝ) (z : P) : P := (z.1+b,z.2)

theorem main : (∀ b, Sym (shift b)) ∧ ¬ ∃ φ : ℝ → P → P,
  (∀ b, Sym (φ b)) ∧ (∀ a b, φ (a+b) = φ a ∘ φ b) ∧ (∀ F, Sym F → ∃ b, φ b = F) := by sorry
end OMA.S_mo_431998
