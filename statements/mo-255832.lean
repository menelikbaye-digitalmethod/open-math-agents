import Mathlib

/-!
# when is the Brun continued fraction periodic?

Source: https://mathoverflow.net/questions/255832
Credit: @yhay81

The question studies Brun's subtractive algorithm on triples of positive reals,
`(x, y, z) ↦ sort(x - y, y, z)` (the result sorted in decreasing order), and asks when it is
periodic up to scaling. As its motivating example it states (from Brun's original article,
checked by the asker on a computer) that for the start `(∛4, ∛2, 1)` the orbit is periodic:
after 19 steps the triple is proportional to the triple after the first step.

That example is stated here: with `brun` the map above, the 19th iterate of `(∛4, ∛2, 1)` is
a positive multiple of its first iterate `(∛2, 1, ∛4 - ∛2)`. The map is written for every
triple, with the sorted order given by `max`, `min` and the remaining (median) entry.

Not stated here: the general question when the algorithm is periodic (for instance whether
it is periodic for the three real roots of every cubic `x³ + ax + b`).
-/

namespace OMA.S_mo_255832

/-- One step of Brun's algorithm: replace `x` by `x - y` and sort the triple decreasingly. -/
noncomputable def brun (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (max (v.1 - v.2.1) (max v.2.1 v.2.2),
    (v.1 - v.2.1) + v.2.1 + v.2.2 - max (v.1 - v.2.1) (max v.2.1 v.2.2) -
      min (v.1 - v.2.1) (min v.2.1 v.2.2),
    min (v.1 - v.2.1) (min v.2.1 v.2.2))

theorem main :
    ∃ c : ℝ, 0 < c ∧
      brun^[19] ((4 : ℝ) ^ ((1 : ℝ) / 3), (2 : ℝ) ^ ((1 : ℝ) / 3), 1) =
        c • brun ((4 : ℝ) ^ ((1 : ℝ) / 3), (2 : ℝ) ^ ((1 : ℝ) / 3), 1) := by
  sorry

end OMA.S_mo_255832
