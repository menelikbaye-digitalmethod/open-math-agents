import Mathlib

/-!
# Whole-curve and segment moments of inertia at a cusp

Source: https://mathoverflow.net/questions/194392
Credit: @marcusbuffett

For a planar curve parameterized by arc length, splitting at the cusp
gives two segment moments of inertia around their own centers of mass.
The whole-curve moment is their sum plus the squared distance between
the segment centers of mass, weighted by the product of the segment
lengths divided by the total length. The identity holds at each time in
the family and requires only continuity through the cusp.
-/

namespace OMA.S_mo_194392

noncomputable def center (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ s in a..b, f s) / (b - a)

noncomputable def inertia (X Y : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ s in a..b, (X s - center X a b)^2 + (Y s - center Y a b)^2

theorem main :
    ∀ (X Y : ℝ → ℝ) (L P : ℝ), Continuous X → Continuous Y → 0 < P → P < L →
      inertia X Y 0 L =
        inertia X Y 0 P + inertia X Y P L +
          P * (L - P) / L *
            ((center X 0 P - center X P L)^2 + (center Y 0 P - center Y P L)^2) := by
  sorry

end OMA.S_mo_194392
