import Mathlib

namespace OMA.S_mo_59075

/-- In the uncountable product `[0,1]^ℝ`, the singleton consisting of the
zero function is closed in the product topology but is not measurable in
the product (coordinate-generated) sigma algebra. This gives a concrete
Borel-versus-cylindrical distinction requested in MathOverflow 59075.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    let z : ℝ → Set.Icc (0 : ℝ) 1 := fun _ => ⟨0, by norm_num⟩
    IsClosed ({z} : Set (ℝ → Set.Icc (0 : ℝ) 1)) ∧
    ¬ MeasurableSet ({z} : Set (ℝ → Set.Icc (0 : ℝ) 1)) := by
  sorry

end OMA.S_mo_59075