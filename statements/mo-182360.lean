import Mathlib

/-!
# A nonvanishing vector field preserving the standard tori in S³

For k>0 the vector field (-b,a,-kd,kc) is tangent to the unit 3-sphere
and never vanishes there. The rotations through t and kt preserve the two
squared radii a²+b² and c²+d², so their level sets are invariant tori in
the nondegenerate range. We verify these algebraic properties for the
candidate field and rotations; we do not formalize the Kronecker-foliation
or topological-inequivalence conditions asked in the question.

Source: https://mathoverflow.net/questions/182360
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_182360

theorem main : ∀ a b c d k : ℝ, 0 < k → a^2+b^2+c^2+d^2 = 1 →
    (a*(-b)+b*a+c*(-k*d)+d*(k*c) = 0) ∧
    (-b ≠ 0 ∨ a ≠ 0 ∨ -k*d ≠ 0 ∨ k*c ≠ 0) ∧
    ∀ t : ℝ,
      (a*Real.cos t-b*Real.sin t)^2 + (a*Real.sin t+b*Real.cos t)^2 = a^2+b^2 ∧
      (c*Real.cos (k*t)-d*Real.sin (k*t))^2 + (c*Real.sin (k*t)+d*Real.cos (k*t))^2 = c^2+d^2 := by sorry

end OMA.S_mo_182360