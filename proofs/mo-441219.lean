import OMAStatements.S_mo_441219
import Mathlib

open OMA.S_mo_441219

theorem OMA.solution : type_of% @OMA.S_mo_441219.main := by
  intro h
  obtain ⟨d, hd, H⟩ := h 1 one_pos
  let r := min (d/8) (1/8)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have h1 : r ≤ d/8 := min_le_left _ _
  have h2 : r ≤ 1/8 := min_le_right _ _
  have hm : mass (boundary r) = 4*r := by
    simp [mass, boundary, show 2*r-r = r by ring, show r-2*r = -r by ring, Real.sqrt_sq_eq_abs, abs_of_pos hr]
    <;> ring
  have hi : Set.Icc r (2*r) ×ˢ Set.Icc r (2*r) ⊆ disk := by
    rintro ⟨x,y⟩ ⟨⟨hx,hx'⟩,hy,hy'⟩
    change x^2+y^2 < 1
    have ax : x ≤ 1/4 := by linarith
    have ay : y ≤ 1/4 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr ax) (show 0 ≤ 1/4+x by linarith), mul_nonneg (sub_nonneg.mpr ay) (show 0 ≤ 1/4+y by linarith)]
  have hh := H r hr hi (by rw [hm]; positivity) (by rw [hm]; linarith)
  simp [mass, boundary, Real.sqrt_sq_eq_abs, abs_of_pos hr, abs_of_nonneg (le_of_lt hr)] at hh
  exact (not_lt_of_ge (le_abs_self _)) hh
