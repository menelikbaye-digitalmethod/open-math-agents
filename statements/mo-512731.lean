import Mathlib

/-!
# Minimum area of a triangle whose corners are the centres of interior-disjoint unit squares

Source: https://mathoverflow.net/questions/512731 (CC BY-SA 4.0).
Credit: @AgentsAlex

**The problem.** Consider three interior-disjoint unit squares in the plane, with centres `A`, `B`,
`C`. If the triangle `ABC` is non-obtuse, then its area satisfies `[ABC] ≥ 1/2`. (The asker has a
proof and asks for a better one; we state the lemma.)

**What is stated.** For any centres `A B C : ℝ × ℝ` and rotation angles `α β γ : ℝ`, if the open
unit squares centred at `A, B, C` with orientations `α, β, γ` are pairwise disjoint and every
angle of `ABC` is at most `π/2`, then `|det(B - A, C - A)| / 2 ≥ 1/2`.

**Formalization notes.**
* The open unit square with centre `c` and orientation `t` is the set of `p` with
  `|⟨p - c, u⟩| < 1/2` and `|⟨p - c, v⟩| < 1/2`, where `u = (cos t, sin t)` and
  `v = (-sin t, cos t)`. "Interior-disjoint" means these open squares are pairwise `Disjoint`.
  Every unit square in the plane is of this form, with `t` determined modulo `π/2`.
* "Non-obtuse" is stated with dot products: the angle at `A` is `≤ π/2` iff
  `(B - A)·(C - A) ≥ 0`, and likewise at `B` and `C`.
* The area of `ABC` is `|(B - A) × (C - A)| / 2` (2D cross product).
* Degenerate cases: disjoint open unit squares have distinct centres (a common centre lies in
  both interiors), and three distinct collinear points have an angle `π`, which the
  non-obtuseness hypotheses exclude. So the hypotheses describe genuine non-degenerate triangles.
* The bound is sharp: axis-aligned squares centred at `(0,0)`, `(1,0)`, `(0,1)` give a right
  triangle of area exactly `1/2`.

**Numerical check.** 7050 random feasible configurations (separating-axis test for rotated
squares, all three angles checked), each followed by local minimisation of the area under the
constraints. The smallest area found was `0.5000001`, reached also with rotated squares, and none
was below `1/2`.
-/

namespace OMA.S_mo_512731

theorem main :
    ∀ (A B C : ℝ × ℝ) (α β γ : ℝ),
      (let I : ℝ × ℝ → ℝ → Set (ℝ × ℝ) := fun c t =>
          {p | |(p.1 - c.1) * Real.cos t + (p.2 - c.2) * Real.sin t| < 1 / 2 ∧
            |(p.2 - c.2) * Real.cos t - (p.1 - c.1) * Real.sin t| < 1 / 2};
        Disjoint (I A α) (I B β) ∧ Disjoint (I A α) (I C γ) ∧ Disjoint (I B β) (I C γ)) →
      0 ≤ (B.1 - A.1) * (C.1 - A.1) + (B.2 - A.2) * (C.2 - A.2) →
      0 ≤ (A.1 - B.1) * (C.1 - B.1) + (A.2 - B.2) * (C.2 - B.2) →
      0 ≤ (A.1 - C.1) * (B.1 - C.1) + (A.2 - C.2) * (B.2 - C.2) →
      1 / 2 ≤ |(B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)| / 2 := by
  sorry

end OMA.S_mo_512731
