import Mathlib

/-!
# Two conic sections joined by rays on an algebraic cone

As a concrete case of the question, take u = 2t, v = 1-t², w = 1+t².
For t > 0, (u,v,w)/(1+t²) lies in the plane z=1 and
(u,v,w)/(1+t)² lies in the nonparallel plane x+z=1. Every point on the
line between these two conic-section points lies on the algebraic cone
x²+y²=z². This establishes the algebraic ruled-surface construction for
this example, not the general existence or developability question.

Source: https://mathoverflow.net/questions/381382
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_381382

theorem main : ∀ t s : ℝ, 0 < t →
    let u := 2*t; let v := 1-t^2; let w := 1+t^2
    let a := 1/(1+t^2); let b := 1/(1+t)^2
    w*a = 1 ∧ (u+w)*b = 1 ∧
    ((1-s)*(u*a)+s*(u*b))^2 + ((1-s)*(v*a)+s*(v*b))^2 =
      ((1-s)*(w*a)+s*(w*b))^2 := by sorry

end OMA.S_mo_381382