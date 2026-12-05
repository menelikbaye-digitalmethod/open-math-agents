import Mathlib
/-! # SPSS: changes to the X sum of squares on recoding Y
https://mathoverflow.net/questions/22532

In the full factorial between-subjects cell-means model, the Type III
one-df X hypothesis contrasts the two X means averaged equally over Y.
Its hypothesis SS is the squared contrast divided by its design variance
factor (sum of squared cell coefficients divided by cell counts).
Use subject averages for the between analysis, and a unit within-time
contrast for a component of the X by time analysis. -/
namespace OMA.S_mo_22532
abbrev Data := Fin 2 → Fin 3 → Fin 2 → Fin 6 → ℝ
noncomputable def cells (d : Data) (w : Fin 6 → ℝ) (x : Fin 2) (y : Fin 3) : ℝ :=
  (∑ s, ∑ t, w t * d x y s t) / 2
noncomputable def xSS {k : ℕ} (u : Fin 2 → Fin k → ℝ) (n : Fin k → ℝ) : ℝ :=
  (∑ j, (u 1 j - u 0 j)) ^ 2 / (∑ j, 2 / n j)
noncomputable def pooled (u : Fin 2 → Fin 3 → ℝ) (x : Fin 2) (j : Fin 2) : ℝ :=
  if j = 0 then (u x 0 + u x 1) / 2 else u x 2
noncomputable def change (d : Data) (w : Fin 6 → ℝ) : ℝ :=
  xSS (cells d w) (fun _ => 2) - xSS (pooled (cells d w)) (fun j => if j = 0 then 4 else 2)
noncomputable def avg (_ : Fin 6) : ℝ := 1/6
noncomputable def contrast (t : Fin 6) : ℝ := if t = 0 then 1 / Real.sqrt 2 else if t = 1 then -(1 / Real.sqrt 2) else 0

theorem main : ∀ B : ℝ, ∃ d : Data, B < change d avg ∧ B < change d contrast := by sorry
end OMA.S_mo_22532
