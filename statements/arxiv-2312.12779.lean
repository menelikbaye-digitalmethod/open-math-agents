import Mathlib

/-!
# Parabolic incidences on a rectangular integer grid

Alex Iosevich and Ruixiang Zhang, *A distinction between the paraboloid and
the sphere in weighted restriction*, Section 1.3.1, the Valtr grid bound.
https://arxiv.org/abs/2312.12779

Translate the N by N² grid to start at the origin, which preserves the
incidences. Count the ordered pairs of grid points for which the second
point lies on the translate of the parabola by the first. The incidence
count is of order N⁴, with explicit absolute constants.
-/

namespace OMA.S_arxiv_2312_12779

noncomputable def grid (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico 0 (N : ℤ)) ×ˢ (Finset.Ico 0 ((N ^ 2 : ℕ) : ℤ))

noncomputable def incidences (N : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  ((grid N) ×ˢ (grid N)).filter fun p => p.2.2 - p.1.2 = (p.2.1 - p.1.1) ^ 2

theorem main : ∀ (N : ℕ), N ^ 4 ≤ 8 * (incidences N).card ∧
    (incidences N).card ≤ N ^ 4 := by
  sorry

end OMA.S_arxiv_2312_12779
