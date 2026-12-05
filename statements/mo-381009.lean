import Mathlib

namespace OMA.S_mo_381009

open MeasureTheory ProbabilityTheory

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Sphere (d : ℕ) := Metric.sphere (0 : Space d) 1

noncomputable def inputs (d : ℕ) [NeZero d] : ProbabilityMeasure (Sphere d) := by
  letI : Nonempty (Sphere d) := ⟨⟨EuclideanSpace.single (0 : Fin d) (1 : ℝ), by simp [Metric.mem_sphere]⟩⟩
  exact FiniteMeasure.normalize (⟨(volume : Measure (Space d)).toSphere, inferInstance⟩ : FiniteMeasure (Sphere d))

def sign {n : ℕ} (s : Fin n → Bool) (i : Fin n) : ℝ := if s i then 1 else -1

noncomputable def design {n k d : ℕ} (x : Fin n → Sphere d) (w : Fin k → Space d)
    (i : Fin n) (j : Fin k) : ℝ :=
  max 0 ((innerSL ℝ (x i).val) (w j)) / Real.sqrt d

noncomputable def energy {n k : ℕ} (Z : Fin n → Fin k → ℝ) (s : Fin n → Bool) : ℝ :=
  ∑ j, (∑ i, sign s i * Z i j) ^ 2

noncomputable def tail {n k : ℕ} (Z : Fin n → Fin k → ℝ) (t : ℝ) : ℝ :=
  (∑ s : Fin n → Bool, if t ≤ energy Z s then (1 : ℝ) else 0) / 2 ^ n

theorem main : ∀ (d n k : ℕ) [NeZero d] [NeZero n] [NeZero k] (t : ℝ), 0 < t →
    (∫ x, ∫ w, tail (design (n := n) (k := k) (d := d) x w) t
      ∂Measure.pi (fun _ => stdGaussian (Space d))
      ∂Measure.pi (fun _ => ((inputs d : ProbabilityMeasure _) : Measure _))) ≤
      (n : ℝ) * k / (d * t) ∧
    ∀ (x : Fin n → Sphere d) (w : Fin k → Space d) (s : Fin n → Bool) (v : Fin k → ℝ),
      (∀ i, ∑ j, design x w i j * v j = sign s i) →
      energy (design x w) s < t → (n : ℝ) ^ 2 ≤ t * ∑ j, v j ^ 2 := by sorry

end OMA.S_mo_381009
