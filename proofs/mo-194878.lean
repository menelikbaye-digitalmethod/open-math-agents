import OMAStatements.S_mo_194878
import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

private def test : BoundedContinuousFunction ℤ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun z => if z = 0 then 0 else 1,
    continuous_of_discreteTopology⟩ 1 (by
      intro x y
      change dist (if x = 0 then (0 : ℝ) else 1) (if y = 0 then 0 else 1) ≤ 1
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
        simp [hx, hy, Real.dist_eq])

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194878.main) := by
  intro h
  let j (n : ℕ) : ℤ := (n : ℤ) + 1
  let β (n : ℕ) (l x : ℤ) : ℝ≥0 := if l = j n then 1 else 0
  have hj (n : ℕ) : j n ≠ 0 := by dsimp [j]; omega
  have hbound (n : ℕ) (l x : ℤ) : β n l x ≤ 1 := by
    dsimp [β]
    split_ifs <;> norm_num
  have hb (l x : ℤ) : Tendsto (fun n => β n l x) atTop (𝓝 0) := by
    apply Tendsto.congr' (f₁ := fun _ : ℕ => (0 : ℝ≥0)) _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop l.natAbs] with n hn
    have hne : l ≠ j n := by
      intro he
      have he' : (l.natAbs : ℤ) ≤ n := by exact_mod_cast hn
      have hh : l ≤ (l.natAbs : ℤ) := Int.le_natAbs
      dsimp [j] at he
      omega
    simp [β, hne]
  have ht := h β j hj (by intros; rfl) hbound hb test
  have hz (n : ℕ) : (∫ y, test y ∂((poissonMeasure 1).map
      (fun k : ℕ => j n * (k : ℤ)))) = ∫ k : ℕ, (if k = 0 then 0 else 1 : ℝ) ∂poissonMeasure 1 := by
    rw [integral_map (Measurable.aemeasurable (measurable_of_countable _)) test.continuous.measurable.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [] with k
    simp [test, mul_eq_zero, hj]
  simp only [hz] at ht
  have hh := tendsto_nhds_unique ht (tendsto_const_nhds (x := ∫ k : ℕ, (if k = 0 then 0 else 1 : ℝ) ∂poissonMeasure 1))
  have hi : 0 < ∫ k : ℕ, (if k = 0 then 0 else 1 : ℝ) ∂poissonMeasure 1 := by
    rw [show (fun k : ℕ => (if k = 0 then 0 else 1 : ℝ)) = ({0}ᶜ : Set ℕ).indicator (fun _ => (1 : ℝ)) by
      ext k; by_cases hk : k = 0 <;> simp [hk]]
    rw [integral_indicator_const (1 : ℝ) (MeasurableSet.singleton 0).compl, smul_eq_mul, mul_one]
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    apply ne_of_gt
    calc
      0 < poissonMeasure 1 {1} := by
        rw [poissonMeasure_singleton]
        positivity
      _ ≤ poissonMeasure 1 ({0}ᶜ) := measure_mono (by simp)
  exact (ne_of_lt hi) (by simpa [test] using hh)
