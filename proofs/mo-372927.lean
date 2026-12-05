import OMAStatements.S_mo_372927
import Mathlib
open MeasureTheory OMA.S_mo_372927

namespace OMA.P
noncomputable def nu : Measure ℕ := Measure.sum (fun n => ENNReal.ofReal ((4:ℝ)^n) • Measure.dirac n)
noncomputable def ff (n : ℕ) : ℝ := (1/8:ℝ)^n

lemma nu_apply (S : Set ℕ) : nu S = ∑' n, ENNReal.ofReal ((4:ℝ)^n) * S.indicator 1 n := by
  unfold nu
  rw [Measure.sum_apply _ (MeasurableSet.of_discrete)]
  congr 1; ext n
  simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete)]

lemma nu_single (n : ℕ) : nu {n} = ENNReal.ofReal ((4:ℝ)^n) := by
  rw [nu_apply, tsum_eq_single n]
  · simp
  · intro m hm; simp [hm]

lemma nu_le (S : Set ℕ) (n : ℕ) (h : n ∈ S) : ENNReal.ofReal ((4:ℝ)^n) ≤ nu S := by
  rw [← nu_single]; exact measure_mono (by simpa using h)

lemma nu_pair (m : ℕ) : nu {m, 2*m} ≠ ⊤ := by
  have : ({m, 2*m} : Set ℕ) = {m} ∪ {2*m} := by ext; simp; tauto
  rw [this]
  refine ne_top_of_le_ne_top ?_ (measure_union_le _ _)
  rw [nu_single, nu_single]; simp

lemma ff_int : Integrable ff nu := by
  refine ⟨(Measurable.of_discrete).aestronglyMeasurable, ?_⟩
  have hs : Summable (fun n : ℕ => (1/2:ℝ)^n) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have this : ∀ n : ℕ, ENNReal.ofReal ((4:ℝ)^n) * ‖ff n‖ₑ = ENNReal.ofReal ((1/2:ℝ)^n) := by
    intro n
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold ff
    rw [Real.norm_of_nonneg (by positivity), ← mul_pow]; norm_num
  have key : ∫⁻ a, ‖ff a‖ₑ ∂nu = ∑' n : ℕ, ENNReal.ofReal ((1/2:ℝ)^n) := by
    unfold nu
    rw [lintegral_sum_measure]
    congr 1; ext n
    rw [lintegral_smul_measure, lintegral_dirac]
    exact this n
  unfold HasFiniteIntegral
  rw [key, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
  exact ENNReal.ofReal_lt_top
end OMA.P

open OMA.P in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372927.main) := by
  intro h
  obtain ⟨s, hs⟩ := (h ℕ nu ff (Measurable.of_discrete) (fun n => by unfold ff; positivity)).1 ff_int
  obtain ⟨𝒜, hΩ, hall⟩ := hs (Set.Ioo (s-1) (s+1)) (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨hc, hne, hdisj, hfin⟩ := hΩ
  set c := (nu (⋃₀ 𝒜)).toReal with hcdef
  have hlt : ∀ n ∈ ⋃₀ 𝒜, n < ⌈c⌉₊ + 1 := by
    intro n hn
    have h1 := nu_le _ n hn
    have h2 := ENNReal.toReal_mono hfin.2 h1
    rw [ENNReal.toReal_ofReal (by positivity)] at h2
    have h3 : n < 4^n := Nat.lt_pow_self (by norm_num)
    have h4 : (n:ℝ) < c := by
      have : (n:ℝ) < (4:ℝ)^n := by exact_mod_cast h3
      linarith
    have := Nat.le_ceil c
    have h5 : n < ⌈c⌉₊ := by exact_mod_cast lt_of_lt_of_le h4 this
    omega
  set m := max (⌈c⌉₊ + 1) (⌈s⌉₊ + 2) with hm
  have hmc : ⌈c⌉₊ + 1 ≤ m := le_max_left _ _
  have hms : ⌈s⌉₊ + 2 ≤ m := le_max_right _ _
  set B : Set ℕ := {m, 2*m} with hB
  have hBfin : nu B ≠ ⊤ := nu_pair m
  have hΩ' : Omega nu (insert B 𝒜) := by
    refine ⟨hc.insert _, ?_, ?_, ?_⟩
    · intro C hC
      rcases hC with rfl | hC
      · exact ⟨⟨MeasurableSet.of_discrete, hBfin⟩, ⟨m, by simp [hB]⟩⟩
      · exact hne C hC
    · refine Set.PairwiseDisjoint.insert hdisj ?_
      intro j hj _
      rw [Set.disjoint_left]
      intro x hx hxj
      have := hlt x ⟨j, hj, hxj⟩
      have hx' : x = m ∨ x = 2*m := by simpa [hB] using hx
      omega
    · refine ⟨MeasurableSet.of_discrete, ?_⟩
      rw [Set.sUnion_insert]
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hBfin, hfin.2⟩) (measure_union_le _ _)
  have href : Refines 𝒜 (insert B 𝒜) := by
    intro A hA
    exact ⟨{A}, by simp [Set.singleton_subset_iff, hA], by simp⟩
  classical
  let b : ↥(insert B 𝒜) → ℕ := fun C =>
    if C.1 = B then m else if hC : C.1 ∈ 𝒜 then (hne C.1 hC).2.some else m
  have hb : ∀ C : ↥(insert B 𝒜), b C ∈ (C : Set ℕ) := by
    intro C
    by_cases h1 : C.1 = B
    · simp only [b, if_pos h1]; rw [h1]; simp [hB]
    · have hC : C.1 ∈ 𝒜 := by
        rcases C.2 with h2 | h2
        · exact absurd h2 h1
        · exact h2
      simp only [b, if_neg h1, dif_pos hC]
      exact (hne C.1 hC).2.some_mem
  obtain ⟨t, htU, hts⟩ := hall _ hΩ' href b hb
  have hnn : ∀ C ∉ ({⟨B, Set.mem_insert _ _⟩} : Finset ↥(insert B 𝒜)),
      0 ≤ ff (b C) * (nu (C : Set ℕ)).toReal := fun C _ => by
    unfold ff; positivity
  have hle := sum_le_hasSum _ hnn hts
  simp only [Finset.sum_singleton] at hle
  have hbB : b ⟨B, Set.mem_insert _ _⟩ = m := by simp [b]
  rw [hbB] at hle
  have h2 : ENNReal.ofReal ((4:ℝ)^(2*m)) ≤ nu B := nu_le _ _ (by simp [hB])
  have h3 := ENNReal.toReal_mono hBfin h2
  rw [ENNReal.toReal_ofReal (by positivity)] at h3
  have h4 : ff m * (nu B).toReal ≥ ff m * (4:ℝ)^(2*m) :=
    mul_le_mul_of_nonneg_left h3 (by unfold ff; positivity)
  have h5 : ff m * (4:ℝ)^(2*m) = 2^m := by
    unfold ff
    rw [pow_mul, one_div, inv_pow, show ((4:ℝ)^2) = 16 by norm_num]
    rw [show (16:ℝ) = 8 * 2 by norm_num, mul_pow]
    field_simp
  have h6 : (m:ℝ) < 2^m := by exact_mod_cast Nat.lt_two_pow_self
  have h7 : (⌈s⌉₊:ℝ) + 2 ≤ m := by exact_mod_cast hms
  have h8 := Nat.le_ceil s
  have := htU.2
  linarith
