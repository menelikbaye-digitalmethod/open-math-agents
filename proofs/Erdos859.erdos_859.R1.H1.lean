import OMAReductions.R_Erdos859_erdos_859_R1
import Mathlib

namespace OMA.Aux_Erdos859_erdos_859_R1_H1

open Filter Asymptotics

/-- The partial density of the divisor sum set is the counting ratio on `Finset.range N`. -/
lemma pd_eq (t N : ℕ) :
    (Erdos859.DivisorSumSet t).partialDensity Set.univ N =
      (((Finset.range N).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card : ℝ) /
        (N : ℝ) := by
  unfold Set.partialDensity
  have h1 : (Erdos859.DivisorSumSet t ∩ Set.univ) ∩ Set.Iio N =
      ↑((Finset.range N).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)) := by
    ext x
    simp only [Erdos859.DivisorSumSet, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_univ,
      and_true, Set.mem_Iio, Finset.coe_filter, Finset.mem_range]
    tauto
  have h2 : (Set.univ ∩ Set.Iio N : Set ℕ) = ↑(Finset.range N) := by
    ext x; simp
  rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]

lemma ratio_bound (A B N₁ N₂ m : ℕ) (h1 : 0 < N₁) (h2 : 0 < N₂) (hm : 0 < m)
    (ha : ((A * N₂ : ℤ)) * m - ((B * N₁ : ℤ)) * m ≤ (N₁ * N₂ : ℤ))
    (hb : ((B * N₁ : ℤ)) * m - ((A * N₂ : ℤ)) * m ≤ (N₁ * N₂ : ℤ)) :
    |(A : ℝ) / N₁ - (B : ℝ) / N₂| ≤ 1 / m := by
  have ha' : (A : ℝ) * N₂ * m - B * N₁ * m ≤ N₁ * N₂ := by exact_mod_cast ha
  have hb' : (B : ℝ) * N₁ * m - A * N₂ * m ≤ N₁ * N₂ := by exact_mod_cast hb
  have h1' : (0 : ℝ) < N₁ := by exact_mod_cast h1
  have h2' : (0 : ℝ) < N₂ := by exact_mod_cast h2
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : (A : ℝ) / N₁ - (B : ℝ) / N₂ = ((A : ℝ) * N₂ - B * N₁) / (N₁ * N₂) := by
    field_simp
  have habs : |(A : ℝ) * N₂ - B * N₁| * m ≤ N₁ * N₂ := by
    rcases abs_cases ((A : ℝ) * N₂ - B * N₁) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < N₁ * N₂),
    div_le_div_iff₀ (by positivity) hm']
  linarith

end OMA.Aux_Erdos859_erdos_859_R1_H1

open Filter Asymptotics OMA.Aux_Erdos859_erdos_859_R1_H1 in
theorem OMA.solution : OMA.R_Erdos859_erdos_859_R1.H1 := by
  rintro ⟨c₁, hc₁, c₂, hc₂, hC, hT⟩
  have hcauchy : ∀ t : ℕ, 1 ≤ t → CauchySeq (fun N : ℕ =>
      (((Finset.range N).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card : ℝ) /
        (N : ℝ)) := by
    intro t ht
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hmpos : 0 < (m : ℝ) := lt_trans (by positivity) hm
    have hm1 : 0 < m := by exact_mod_cast hmpos
    obtain ⟨N₀, hN₀⟩ := hC t ht m hm1
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN1 : 0 < N := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1)) hN
    obtain ⟨ha, hb⟩ := hN₀ N (max N₀ 1) hN0 (le_max_left _ _)
    have hbd := ratio_bound _ _ N (max N₀ 1) m hN1
      (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1)) hm1 ha hb
    have hlt : 1 / (m : ℝ) < ε := by
      rw [div_lt_iff₀ hmpos]
      have := (div_lt_iff₀ hε).mp hm
      linarith
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hbd hlt
  have hlim : ∀ t : ℕ, 1 ≤ t → ∃ L : ℝ, Tendsto (fun N : ℕ =>
      (((Finset.range N).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card : ℝ) /
        (N : ℝ)) atTop (nhds L) :=
    fun t ht => cauchySeq_tendsto_of_complete (hcauchy t ht)
  choose! d hd using hlim
  refine ⟨c₁, hc₁, c₂, hc₂, d, ?_, ?_⟩
  · intro t ht
    show Tendsto (fun b : ℕ => (Erdos859.DivisorSumSet t).partialDensity Set.univ b) atTop
      (nhds (d t))
    simp only [pd_eq]
    exact hd t ht
  · rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
    have hmpos : 0 < (m : ℝ) := lt_trans (by positivity) hm
    have hm1 : 0 < m := by exact_mod_cast hmpos
    obtain ⟨T₀, hT₀⟩ := hT m hm1
    filter_upwards [eventually_ge_atTop (max T₀ 1)] with t ht
    obtain ⟨N₀, hN₀⟩ := hT₀ t (le_of_max_le_left ht)
    have ht1 : 1 ≤ t := le_of_max_le_right ht
    have hle : |d t - c₁ / Real.log t ^ c₂| ≤ (1 / (m : ℝ)) * (c₁ / Real.log t ^ c₂) :=
      le_of_tendsto ((hd t ht1).sub_const _).abs (eventually_atTop.mpr ⟨N₀, hN₀⟩)
    have hmc : 1 / (m : ℝ) ≤ c := (one_div_le hmpos hc).mpr hm.le
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    calc |d t - c₁ / Real.log t ^ c₂| ≤ (1 / (m : ℝ)) * (c₁ / Real.log t ^ c₂) := hle
      _ ≤ (1 / (m : ℝ)) * |c₁ / Real.log t ^ c₂| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ c * |c₁ / Real.log t ^ c₂| := mul_le_mul_of_nonneg_right hmc (abs_nonneg _)
