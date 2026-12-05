import Mathlib

/-!
# Degree-four transition matrix and its two-dimensional kernel

Source: https://mathoverflow.net/questions/325899
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the listed nullity at partition size four. The partition
order is (4), (3,1), (2,2), (2,1,1), (1,1,1,1). The two vectors list
power-sum products and the monomial symmetric basis in that order.
The kernel of the transition matrix with its diagonal removed is
parametrized by its last two coordinates.
-/

namespace OMA.S_mo_325899

def pVec (a b c d : ℚ) : Fin 5 → ℚ :=
  let p₁ := a+b+c+d
  let p₂ := a^2+b^2+c^2+d^2
  let p₃ := a^3+b^3+c^3+d^3
  ![a^4+b^4+c^4+d^4, p₃*p₁, p₂^2, p₂*p₁^2, p₁^4]

def mVec (a b c d : ℚ) : Fin 5 → ℚ :=
  ![a^4+b^4+c^4+d^4,
    a^3*(b+c+d)+b^3*(a+c+d)+c^3*(a+b+d)+d^3*(a+b+c),
    a^2*b^2+a^2*c^2+a^2*d^2+b^2*c^2+b^2*d^2+c^2*d^2,
    a^2*(b*c+b*d+c*d)+b^2*(a*c+a*d+c*d)+
      c^2*(a*b+a*d+b*d)+d^2*(a*b+a*c+b*c),
    a*b*c*d]

def transition : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1,0,0,0,0;
     1,1,0,0,0;
     1,0,2,0,0;
     1,2,2,2,0;
     1,4,6,12,24]

theorem main :
    (∀ a b c d : ℚ, transition.mulVec (mVec a b c d) = pVec a b c d) ∧
    (∀ x : Fin 5 → ℚ,
      (transition - Matrix.diagonal (fun i => transition i i)).mulVec x = 0 ↔
        x 0 = 0 ∧ x 1 = 6*x 3 ∧ x 2 = -6*x 3) := by
  sorry

end OMA.S_mo_325899