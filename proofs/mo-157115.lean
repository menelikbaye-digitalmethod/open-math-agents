import OMAStatements.S_mo_157115
import Mathlib
open Filter Asymptotics
open OMA.S_mo_157115
open scoped BigOperators

private theorem series_expansion (a : ℕ → ℝ) (N : ℕ) :
    (fun z => reconstruct a z - ∑ k ∈ Finset.range (N + 1), a k * (z⁻¹)^k)
      =o[atTop] (fun z => (z⁻¹)^N) := by
  let T (k : ℕ) : ℝ := max ((k : ℝ) + 1) (2^k * |a k|)
  let w (z : ℝ) (k : ℕ) : ℝ := max 0 (min 1 (z - T k))
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [eventually_ge_atTop (max (N + 1 : ℝ) (max 1 (max ((|a (N+1)| + 2) / c)
    (∑ k ∈ Finset.range (N+1), (T k + 1)))))] with z hz
  have hzN : (N + 1 : ℝ) ≤ z := (le_max_left _ _).trans hz
  have hz1 : 1 ≤ z := (le_max_left _ _).trans ((le_max_right _ _).trans hz)
  have hzC : (|a (N+1)| + 2) / c ≤ z :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hz))
  have hzS : (∑ k ∈ Finset.range (N+1), (T k + 1)) ≤ z :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hz))
  have hz0 : 0 < z := by linarith
  have hu0 : 0 ≤ z⁻¹ := inv_nonneg.mpr hz0.le
  have hu1 : z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz1
  have hfloor : N + 1 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa using hzN)
  have hsub : Finset.range (N+1) ⊆ Finset.range (⌊z⌋₊+1) := Finset.range_mono (by omega)
  have hw0 (k : ℕ) : 0 ≤ w z k := le_max_left _ _
  have hw1 (k : ℕ) : w z k ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hwnd (k : ℕ) (hk : k ∈ Finset.range (N+1)) : w z k = 1 := by
    have hT : T k + 1 ≤ z := (Finset.single_le_sum (fun j _ => show 0 ≤ T j + 1 from by
      dsimp [T]
      positivity) hk).trans hzS
    dsimp [w]
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  let s := Finset.range (⌊z⌋₊+1) \ Finset.range (N+1)
  let b (k : ℕ) := w z k * a k * (z⁻¹)^k
  have hs : reconstruct a z - (∑ k ∈ Finset.range (N+1), a k * (z⁻¹)^k) = ∑ k ∈ s, b k := by
    have h := Finset.sum_sdiff (f := b) hsub
    have h' : (∑ k ∈ Finset.range (N+1), b k) = ∑ k ∈ Finset.range (N+1), a k * (z⁻¹)^k := by
      apply Finset.sum_congr rfl
      intro k hk
      simp [b, hwnd k hk]
    rw [h'] at h
    change (∑ k ∈ Finset.range (⌊z⌋₊+1), b k) - _ = _
    linarith
  have geom : (∑ k ∈ Finset.range (⌊z⌋₊+1), (1/2 : ℝ)^k) ≤ 2 := by
    have h := geom_sum_mul (1/2 : ℝ) (⌊z⌋₊+1)
    have hh : 0 ≤ (1/2 : ℝ)^(⌊z⌋₊+1) := by positivity
    linarith
  have hbnd (k : ℕ) (hk : k ∈ s) : |b k| ≤
      ((if k = N+1 then |a (N+1)| else 0) + (1/2 : ℝ)^k) * (z⁻¹)^(N+1) := by
    have hkn : N+1 ≤ k := by
      have hh := (Finset.mem_sdiff.mp hk).2
      simp only [Finset.mem_range, not_lt] at hh
      exact hh
    simp only [b, abs_mul, abs_of_nonneg (hw0 k), abs_of_nonneg (pow_nonneg hu0 _)]
    by_cases he : k = N+1
    · subst k
      simp only [if_pos rfl]
      gcongr
      calc
        w z (N+1) * |a (N+1)| ≤ 1 * |a (N+1)| := by gcongr; exact hw1 _
        _ ≤ |a (N+1)| + (1/2 : ℝ)^(N+1) := by
          rw [one_mul]
          exact le_add_of_nonneg_right (by positivity)
    · simp only [if_neg he, zero_add]
      by_cases ht : z ≤ T k
      · have ww : w z k = 0 := by
          exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr ht))
        rw [ww, zero_mul, zero_mul]
        positivity
      · have ht' : 2^k * |a k| ≤ z := (le_max_right _ _).trans (le_of_not_ge ht)
        have ha : |a k| * z⁻¹ ≤ (1/2 : ℝ)^k := by
          rw [div_pow, one_pow, ← div_eq_mul_inv]
          exact (div_le_div_iff₀ hz0 (by positivity)).2 (by simpa [mul_comm] using ht')
        obtain ⟨j, rfl⟩ : ∃ j, k = (N+1) + 1 + j := ⟨k - ((N+1)+1), by omega⟩
        rw [pow_add z⁻¹ ((N+1)+1), pow_succ z⁻¹ (N+1)]
        calc
          _ = (w z _ * (|a _| * z⁻¹) * (z⁻¹)^j) * (z⁻¹)^(N+1) := by ring
          _ ≤ (1 * (1/2 : ℝ)^((N+1)+1+j) * 1) * (z⁻¹)^(N+1) := by
            gcongr
            · exact hw1 _
            · exact pow_le_one₀ hu0 hu1
          _ = _ := by ring
  have hsum : (∑ k ∈ s, ((if k = N+1 then |a (N+1)| else 0) + (1/2 : ℝ)^k)) ≤ |a (N+1)| + 2 := by
    rw [Finset.sum_add_distrib]
    apply add_le_add
    · by_cases h : N+1 ∈ s <;> simp [Finset.sum_ite_eq', h, abs_nonneg]
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) (fun _ _ _ => by positivity)).trans geom
  change ‖reconstruct a z - _‖ ≤ c * ‖(z⁻¹)^N‖
  rw [hs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu0 _)]
  calc
    _ ≤ ∑ k ∈ s, |b k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ s, ((if k = N+1 then |a (N+1)| else 0) + (1/2 : ℝ)^k) * (z⁻¹)^(N+1) := Finset.sum_le_sum hbnd
    _ ≤ (|a (N+1)| + 2) * (z⁻¹)^(N+1) := by
      rw [← Finset.sum_mul]
      gcongr
    _ ≤ c * (z⁻¹)^N := by
      have h := (div_le_iff₀ hc).1 hzC
      have hh : (|a (N+1)| + 2) * z⁻¹ ≤ c := by
        rw [← div_eq_mul_inv]
        apply (div_le_iff₀ hz0).2
        simpa [mul_comm] using h
      rw [pow_succ]
      calc
        _ = ((|a (N+1)| + 2) * z⁻¹) * (z⁻¹)^N := by ring
        _ ≤ _ := by gcongr

theorem OMA.solution : type_of% @OMA.S_mo_157115.main := by
  refine ⟨series_expansion, fun N => ?_⟩
  apply (series_expansion coefficient N).congr_left
  intro z
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  unfold coefficient
  rw [← inv_pow]
  simp [inv_neg]
  ring
