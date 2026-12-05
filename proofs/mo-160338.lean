import OMAStatements.S_mo_160338
import Mathlib

open MeasureTheory Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160338.main) := fun h => by
  set f : ℕ → ENNReal := fun n => 1 + (n : ENNReal)⁻¹ with hf
  set μ : Measure ℕ := Measure.count.withDensity f with hμ
  have hsing : ∀ n : ℕ, μ {n} = f n := by
    intro n
    rw [hμ, withDensity_apply _ (measurableSet_singleton n), lintegral_singleton,
      Measure.count_singleton, mul_one]
  have hgt : ∀ n : ℕ, 1 < f n := fun n =>
    ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))
  have hS := h ℕ μ
  have hnot : (1 : ENNReal) ∉ {x : ENNReal | ∃ A : Set ℕ, MeasurableSet A ∧ μ A = x} := by
    rintro ⟨A, -, hA⟩
    rcases A.eq_empty_or_nonempty with h0 | ⟨n, hn⟩
    · rw [h0, measure_empty] at hA
      exact zero_ne_one hA
    · have h1 : μ {n} ≤ μ A := measure_mono (Set.singleton_subset_iff.mpr hn)
      rw [hsing, hA] at h1
      exact absurd h1 (not_le.mpr (hgt n))
  have hlim : Tendsto f atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ENNReal))).add ENNReal.tendsto_inv_nat_nhds_zero
    simpa [hf] using this
  have hmem : (1 : ENNReal) ∈ closure {x : ENNReal | ∃ A : Set ℕ, MeasurableSet A ∧ μ A = x} :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun n =>
      ⟨{n}, measurableSet_singleton n, hsing n⟩)
  rw [hS.closure_eq] at hmem
  exact hnot hmem
