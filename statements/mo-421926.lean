import Mathlib

/-!
# A coefficient of a quadratic-form theta series
For the positive definite integral quadratic form Q(x,y)=x²+y², the
coefficient R_Q(5) is 8. The finite count below is complete because every
integer solution has both coordinates between -2 and 2.

Source: https://mathoverflow.net/questions/421926
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_421926

def reps : Finset (ℤ × ℤ) :=
  ((Finset.univ.image (fun i : Fin 5 => (i.val : ℤ) - 2)).product
    (Finset.univ.image (fun i : Fin 5 => (i.val : ℤ) - 2))).filter
    (fun z => z.1^2+z.2^2=5)

theorem main : reps.card = 8 ∧ ∀ x y : ℤ, x^2+y^2=5 →
    -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2 := by sorry

end OMA.S_mo_421926