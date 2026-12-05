import Mathlib

/-!
# Quickly checking an inequality on a convex region

Source: https://mathoverflow.net/questions/163062
Credit: @marcusbuffett
-/

namespace OMA.S_mo_163062

def edgePoint (p q : ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  ((1 - u) * p.1 + u * q.1, (1 - u) * p.2 + u * q.2)

def squaredLength (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2

def linearTerm (b x : ℝ × ℝ) : ℝ := b.1 * x.1 + b.2 * x.2

def quadraticTerm (q₁₁ q₁₂ q₂₂ : ℝ) (x : ℝ × ℝ) : ℝ :=
  q₁₁ * x.1 ^ 2 + 2 * q₁₂ * x.1 * x.2 + q₂₂ * x.2 ^ 2

/-- A polygon containing the origin is represented by the fan of triangles from
the origin to its boundary edges. On each edge the test uses only the single
edge parameter; the minimum on the segment from the origin to that point is
handled analytically. In the test, s is the nonnegative square root of a
quadratic in the edge parameter, so each edge gives a fixed-degree
semialgebraic check. -/
theorem main :
    ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (p q : ι → ℝ × ℝ)
      (a : ℝ) (b : ℝ × ℝ) (q₁₁ q₁₂ q₂₂ : ℝ),
      let Q := quadraticTerm q₁₁ q₁₂ q₂₂
      (∀ v, 0 ≤ Q v) →
      let C : Set (ℝ × ℝ) := {x | ∃ (i : ι) (u t : ℝ), u ∈ Set.Icc (0 : ℝ) 1 ∧
        t ∈ Set.Icc (0 : ℝ) 1 ∧ x = t • edgePoint (p i) (q i) u}
      (∀ x ∈ C, 0 ≤ a + linearTerm b x + Q x - Real.sqrt (squaredLength x)) ↔
      (0 ≤ a ∧ ∀ i u, u ∈ Set.Icc (0 : ℝ) 1 →
        let v := edgePoint (p i) (q i) u
        let s := Real.sqrt (squaredLength v)
        let d := s - linearTerm b v
        d ≤ a + Q v ∧ (0 < d → d < 2 * Q v → d ^ 2 ≤ 4 * Q v * a)) := by
  sorry

end OMA.S_mo_163062
