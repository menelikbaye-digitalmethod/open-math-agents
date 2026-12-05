import OMAStatements.S_mo_173003
import Mathlib
open MeasureTheory Filter
private lemma alt (m n : ℕ) (h : m ≤ n) : (∑ k ∈ Finset.range (n+1), (-1:ℝ)^k * m.choose k) = if m = 0 then 1 else 0 := by
  induction n, h using Nat.le_induction with
  | base =>
    have e := add_pow (-1:ℝ) 1 m
    simp only [one_pow, mul_one, neg_add_cancel] at e
    rw [← e]
    split_ifs with hm
    · simp [hm]
    · exact zero_pow hm
  | succ n hn ih => rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : m < n+1)]; simpa using ih
private lemma gap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (N : Ω → ℕ) (hm : Measurable N) (hb : ∀ w, N w ≤ n) : μ.real {w | N w = 0} = ∑ k ∈ Finset.range (n+1), (-1:ℝ)^k * ∫ w, ((N w).choose k : ℝ) ∂μ := by
  classical
  have hi (k : ℕ) : Integrable (fun w => ((N w).choose k : ℝ)) μ := by
    apply Integrable.of_bound (C := (2:ℝ)^n)
    · exact ((measurable_of_countable (f := fun m : ℕ => (m.choose k : ℝ))).comp hm).aestronglyMeasurable
    · filter_upwards with w
      simp only [Real.norm_eq_abs, Nat.abs_cast]
      exact_mod_cast (Nat.choose_le_two_pow (N w) k).trans (Nat.pow_le_pow_right (by decide) (hb w))
  change μ.real (N ⁻¹' ({0} : Set ℕ)) = _
  rw [← integral_indicator_one (hm (measurableSet_singleton 0))]
  calc
    _ = ∫ w, ∑ k ∈ Finset.range (n+1), (-1:ℝ)^k * ((N w).choose k : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards with w
      simp [alt _ _ (hb w), Set.indicator_apply]
    _ = _ := by rw [integral_finsetSum _ (fun k _ => (hi k).const_mul _)]; simp [integral_const_mul]
theorem OMA.solution : type_of% @OMA.S_mo_173003.main := by
  intro Ω Ξ iΩ iΞ μ ν iμ iν N R hN hR bN bR p B hB hlim hbound hp
  refine ⟨fun n => gap μ n (N n) (hN n) (bN n), ?_⟩
  let f : ℕ → ℕ → ℝ := fun n k => (-1:ℝ)^k * ((∫ w, ((N n w).choose k : ℝ) ∂μ) - (∫ w, ((R n w).choose k : ℝ) ∂ν))
  have hf : Tendsto (fun n => ∑' k, f n k) atTop (nhds (∑' k : ℕ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence hB
    · intro k
      simpa [f] using (hlim k).const_mul ((-1:ℝ)^k)
    · exact Filter.Eventually.of_forall (fun n k => by simpa [f, Real.norm_eq_abs, abs_mul, abs_neg_one_pow] using hbound n k)
  have he (n : ℕ) : (∑' k, f n k) = μ.real {w | N n w = 0} - ν.real {w | R n w = 0} := by
    rw [gap μ n (N n) (hN n) (bN n), gap ν n (R n) (hR n) (bR n), ← Finset.sum_sub_distrib]
    calc
      _ = ∑ k ∈ Finset.range (n+1), f n k := by
        apply tsum_eq_sum
        intro k hk
        have hn : n < k := by simp only [Finset.mem_range] at hk; omega
        have hzN : (fun w => ((N n w).choose k : ℝ)) = fun _ => 0 := by funext w; simp [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (bN n w) hn)]
        have hzR : (fun w => ((R n w).choose k : ℝ)) = fun _ => 0 := by funext w; simp [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (bR n w) hn)]
        simp [f, hzN, hzR]
      _ = _ := by apply Finset.sum_congr rfl; intro k hk; dsimp [f]; ring
  have hh := hf.add hp
  simpa only [he, tsum_zero, zero_add, sub_add_cancel] using hh
