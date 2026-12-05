import OMAStatements.S_mo_483283
import Mathlib
open MeasureTheory Set Filter
local instance : MeasurableSpace (OnePoint ℕ) := borel _
local instance : BorelSpace (OnePoint ℕ) := ⟨rfl⟩
theorem OMA.solution : type_of% @OMA.S_mo_483283.main := by
  intro μ hfin hpos hreg
  let V : ℕ → Set (OnePoint ℕ) := fun n => {(n : OnePoint ℕ)}
  let U : Set (OnePoint ℕ) := ⋃ n, V n
  let s : ℕ → OnePoint ℕ → ℂ := fun n _ =>
    ((n + 1 : ℝ) / Real.sqrt (μ (V n)).toReal : ℝ)
  have hv : ∀ n, IsOpen (V n) := by
    intro n
    simpa only [image_singleton] using
      OnePoint.isOpenEmbedding_coe.isOpenMap {n} (isOpen_discrete _)
  refine ⟨U, V, s, isOpen_iUnion hv, hv, rfl, ?_, ?_, ?_⟩
  · intro n
    exact memLp_const _
  · intro n m
    by_cases h : n = m
    · subst m; rfl
    · have : V n ∩ V m = ∅ := by
        ext x
        simp only [V, mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
        intro hx hy
        exact h (OnePoint.coe_injective (hx.symm.trans hy))
      simp only [this, Measure.restrict_empty, ae_zero]
      exact Filter.eventually_bot
  · rintro ⟨g, hg, hglue⟩
    have hi : Integrable (fun x => ‖g x‖^2) (μ.restrict U) := by
      simpa using hg.integrable_norm_rpow (by norm_num) (by norm_num)
    have hb : ∀ n : ℕ, (n + 1 : ℝ)^2 ≤ ∫ x, ‖g x‖^2 ∂(μ.restrict U) := by
      intro n
      have hsub : V n ⊆ U := subset_iUnion V n
      have heq := hglue n
      have hposn : 0 < (μ (V n)).toReal := by
        apply ENNReal.toReal_pos _ (measure_ne_top _ _)
        exact ne_of_gt ((hv n).measure_pos μ (singleton_nonempty _))
      have hval : (∫ x, ‖g x‖^2 ∂(μ.restrict (V n))) = (n + 1 : ℝ)^2 := by
        calc
          _ = ∫ x, ‖s n x‖^2 ∂(μ.restrict (V n)) := integral_congr_ae (by
            filter_upwards [heq] with x hx
            rw [hx])
          _ = _ := by
            simp only [s, Complex.norm_real, Real.norm_eq_abs, sq_abs, integral_const,
              Measure.restrict_apply_univ, smul_eq_mul, Measure.real]
            rw [div_pow, Real.sq_sqrt hposn.le]
            field_simp
      rw [← hval]
      exact integral_mono_measure (Measure.restrict_mono hsub le_rfl)
        (by filter_upwards [] with x; exact sq_nonneg _) hi
    obtain ⟨n, hn⟩ := exists_nat_gt (∫ x, ‖g x‖^2 ∂(μ.restrict U))
    have := hb n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [sq_nonneg (n : ℝ)]
