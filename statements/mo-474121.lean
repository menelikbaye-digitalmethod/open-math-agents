import Mathlib

/-! Source: https://mathoverflow.net/questions/474121 -/

open Set

namespace OMA.S_mo_474121

/-- Level one after coordinatewise scaling of a path with the given displacement. -/
noncomputable def levelOne {d : ℕ}
    (displacement a : Fin d → ℝ) (i : Fin d) : ℝ :=
  a i * displacement i

/-- Level two of a piecewise linear path, after coordinatewise scaling.
An individual segment contributes half its tensor square. -/
noncomputable def levelTwo {m d : ℕ}
    (increments : Fin m → Fin d → ℝ) (a : Fin d → ℝ) (i j : Fin d) : ℝ :=
  a i * a j * (∑ k, ((increments k i * increments k j) / 2 +
    ∑ l ∈ Finset.univ.filter (fun l : Fin m => k < l), increments k i * increments l j))

noncomputable def oneNormSq {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  ∑ i, (v i) ^ 2

noncomputable def twoNormSq {d : ℕ} (v : Fin d → Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, (v i j) ^ 2

/-- Both norms of the first level are convex in the scaling variable.
Already a planar rectangular path makes both norms at level two nonconvex. -/
theorem main :
    (∀ (d : ℕ) (p : Fin d → ℝ),
      ConvexOn ℝ univ (fun a => ∑ i, |levelOne p a i|) ∧
      ConvexOn ℝ univ (fun a => Real.sqrt (oneNormSq (levelOne p a)))) ∧
    (∃ p : Fin 4 → Fin 2 → ℝ,
      ¬ ConvexOn ℝ univ (fun a => ∑ i, ∑ j, |levelTwo p a i j|) ∧
      ¬ ConvexOn ℝ univ (fun a => Real.sqrt (twoNormSq (levelTwo p a)))) := by sorry

end OMA.S_mo_474121
