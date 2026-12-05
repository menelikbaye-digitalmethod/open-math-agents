import OMAStatements.S_mo_227770
import Mathlib

/-! Disproof: mu N puts mass 1/N on each of 0, 2, ..., 2N-2, and nu N splits each of these
atoms into two halves at the neighbouring odd integers. The integrals of (x - K)^+ differ by
at most 1/(2N) for every K, but every coupling has |X - Y| at least 1 almost surely. -/

namespace OMA.P_mo_227770

open MeasureTheory

/-- Mass `1/N` at each of the points `0, 2, ..., 2N - 2`. -/
noncomputable def mu (N : ℕ) : Measure ℝ :=
  (N : ENNReal)⁻¹ • ∑ k ∈ Finset.range N, Measure.dirac (2 * (k : ℝ))

/-- Each atom of `mu N` split into two halves at distance one to the left and to the right. -/
noncomputable def nu (N : ℕ) : Measure ℝ :=
  (N : ENNReal)⁻¹ • ∑ k ∈ Finset.range N,
    ((2 : ENNReal)⁻¹ • Measure.dirac (2 * (k : ℝ) - 1) +
      (2 : ENNReal)⁻¹ • Measure.dirac (2 * (k : ℝ) + 1))

lemma integral_mu (N : ℕ) (g : ℝ → ℝ) :
    ∫ x, g x ∂(mu N) = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g (2 * (k : ℝ)) := by
  rw [mu, integral_smul_measure,
    integral_finsetSum_measure (fun k _ => integrable_dirac (by simp))]
  simp [integral_dirac]

lemma integral_nu (N : ℕ) (g : ℝ → ℝ) :
    ∫ x, g x ∂(nu N) = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      (2⁻¹ * g (2 * (k : ℝ) - 1) + 2⁻¹ * g (2 * (k : ℝ) + 1)) := by
  rw [nu, integral_smul_measure, integral_finsetSum_measure]
  · congr 1
    · simp
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [integral_add_measure, integral_smul_measure, integral_smul_measure]
      · simp [integral_dirac]
      · exact (integrable_dirac (by simp)).smul_measure (by simp)
      · exact (integrable_dirac (by simp)).smul_measure (by simp)
  · intro k _
    exact ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))

lemma integrable_mu (N : ℕ) (hN : N ≠ 0) (g : ℝ → ℝ) : Integrable g (mu N) := by
  refine Integrable.smul_measure ?_ (by simp [hN])
  exact (integrable_finsetSum_measure).2 (fun k _ => integrable_dirac (by simp))

lemma integrable_nu (N : ℕ) (hN : N ≠ 0) (g : ℝ → ℝ) : Integrable g (nu N) := by
  refine Integrable.smul_measure ?_ (by simp [hN])
  refine (integrable_finsetSum_measure).2 (fun k _ => ?_)
  exact ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))

lemma prob_mu (N : ℕ) (hN : N ≠ 0) : IsProbabilityMeasure (mu N) := by
  constructor
  simp [mu]
  exact ENNReal.inv_mul_cancel (by simp [hN]) (by simp)

lemma prob_nu (N : ℕ) (hN : N ≠ 0) : IsProbabilityMeasure (nu N) := by
  constructor
  simp [nu, ENNReal.inv_two_add_inv_two]
  exact ENNReal.inv_mul_cancel (by simp [hN]) (by simp)

/-- The tent function: the difference of the two call prices of one atom. -/
noncomputable def tent (K : ℝ) (k : ℕ) : ℝ :=
  2⁻¹ * max (2 * (k : ℝ) - 1 - K) 0 + 2⁻¹ * max (2 * (k : ℝ) + 1 - K) 0
    - max (2 * (k : ℝ) - K) 0

lemma tent_nonneg (K : ℝ) (k : ℕ) : 0 ≤ tent K k := by
  unfold tent
  simp only [max_def]
  split_ifs <;> linarith

lemma tent_le (K : ℝ) (k : ℕ) : tent K k ≤ 2⁻¹ := by
  unfold tent
  simp only [max_def]
  split_ifs <;> linarith

lemma tent_left (K : ℝ) (k : ℕ) (h : K ≤ 2 * (k : ℝ) - 1) : tent K k = 0 := by
  unfold tent
  simp only [max_def]
  split_ifs <;> linarith

lemma tent_right (K : ℝ) (k : ℕ) (h : 2 * (k : ℝ) + 1 ≤ K) : tent K k = 0 := by
  unfold tent
  simp only [max_def]
  split_ifs <;> linarith

lemma tent_sum (K : ℝ) (N : ℕ) :
    0 ≤ ∑ k ∈ Finset.range N, tent K k ∧ ∑ k ∈ Finset.range N, tent K k ≤ 2⁻¹ ∧
      (2 * (N : ℝ) - 1 ≤ K → ∑ k ∈ Finset.range N, tent K k = 0) := by
  induction N with
  | zero => simp
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    rw [Finset.sum_range_succ]
    rcases le_or_gt (2 * (n : ℝ) - 1) K with hK | hK
    · rw [h2 hK, zero_add]
      refine ⟨tent_nonneg K n, tent_le K n, fun h => tent_right K n ?_⟩
      push_cast at h
      linarith
    · rw [tent_left K n hK.le, add_zero]
      refine ⟨h0, h1, fun h => ?_⟩
      push_cast at h
      linarith

lemma call_diff (N : ℕ) (K : ℝ) :
    |(∫ x, max (x - K) 0 ∂(mu N)) - ∫ x, max (x - K) 0 ∂(nu N)| ≤ (N : ℝ)⁻¹ * 2⁻¹ := by
  rw [abs_sub_comm, integral_nu, integral_mu, ← mul_sub, ← Finset.sum_sub_distrib]
  change |(N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, tent K k)| ≤ _
  rw [abs_mul, abs_of_nonneg (tent_sum K N).1, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (tent_sum K N).2.1 (by positivity)

/-- The even integers. -/
def Ev : Set ℝ := Set.range (fun k : ℤ => 2 * (k : ℝ))

/-- The odd integers. -/
def Od : Set ℝ := Set.range (fun k : ℤ => 2 * (k : ℝ) + 1)

lemma mu_Ev (N : ℕ) : mu N Evᶜ = 0 := by
  have hm : MeasurableSet Evᶜ := (Set.countable_range _).measurableSet.compl
  simp only [mu, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_zero, smul_zero]
  intro k _
  rw [Measure.dirac_apply' _ hm, Set.indicator_of_notMem]
  simp only [Set.mem_compl_iff, not_not]
  exact ⟨k, by push_cast; ring⟩

lemma nu_Od (N : ℕ) : nu N Odᶜ = 0 := by
  have hm : MeasurableSet Odᶜ := (Set.countable_range _).measurableSet.compl
  simp only [nu, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.add_apply]
  rw [Finset.sum_eq_zero, smul_zero]
  intro k _
  rw [Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm, Set.indicator_of_notMem,
    Set.indicator_of_notMem]
  · simp
  · simp only [Set.mem_compl_iff, not_not]
    exact ⟨k, by push_cast; ring⟩
  · simp only [Set.mem_compl_iff, not_not]
    exact ⟨(k : ℤ) - 1, by push_cast; ring⟩

lemma coupling_ge (N : ℕ) (γ : Measure (ℝ × ℝ))
    (hγ : OMA.S_mo_227770.IsCoupling (mu N) (nu N) γ) :
    1 ≤ ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂γ := by
  obtain ⟨hp, h1, h2⟩ := hγ
  have mE : MeasurableSet Evᶜ := (Set.countable_range _).measurableSet.compl
  have mO : MeasurableSet Odᶜ := (Set.countable_range _).measurableSet.compl
  have aE : ∀ᵐ p ∂γ, p.1 ∈ Ev := by
    rw [ae_iff]
    exact (Measure.map_apply (μ := γ) measurable_fst mE).symm.trans (h1 ▸ mu_Ev N)
  have aO : ∀ᵐ p ∂γ, p.2 ∈ Od := by
    rw [ae_iff]
    exact (Measure.map_apply (μ := γ) measurable_snd mO).symm.trans (h2 ▸ nu_Od N)
  calc (1 : ENNReal) = ∫⁻ _, 1 ∂γ := by simp
    _ ≤ ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂γ := by
      refine lintegral_mono_ae ?_
      filter_upwards [aE, aO] with p ⟨k,hk⟩ ⟨j,hj⟩
      rw [← hk, ← hj]
      have e : 2 * (k : ℝ) - (2 * (j : ℝ) + 1) = ((2 * k - 2 * j - 1 : ℤ) : ℝ) := by
        push_cast
        ring
      rw [e, ← Int.cast_abs]
      have : (1 : ℤ) ≤ |2 * k - 2 * j - 1| := Int.one_le_abs (by omega)
      exact ENNReal.one_le_ofReal.2 (by exact_mod_cast this)

end OMA.P_mo_227770

open MeasureTheory OMA.P_mo_227770 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227770.main) := by
  rintro ⟨f, hf, hf0, H⟩
  have h1 : ∀ᶠ x in nhds (0 : NNReal), f x < 1 :=
    (hf.tendsto 0).eventually_lt_const (by simp [hf0])
  have h2 : ∀ᶠ x in nhdsWithin (0 : NNReal) (Set.Ioi 0), f x < 1 ∧ 0 < x :=
    (h1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨ε, hfε, hε⟩ := h2.exists
  set N : ℕ := ⌈(ε : ℝ)⁻¹⌉₊ + 1 with hNdef
  have hN : N ≠ 0 := by omega
  have hε' : (0 : ℝ) < ε := hε
  have hNε : (ε : ℝ)⁻¹ < N := by
    rw [hNdef]
    push_cast
    linarith [Nat.le_ceil ((ε : ℝ)⁻¹)]
  have hsmall : (N : ℝ)⁻¹ * 2⁻¹ < ε := by
    have inv : (N : ℝ)⁻¹ < ε := (inv_lt_comm₀ (by positivity) hε').2 hNε
    linarith [show 0 ≤ (N:ℝ)⁻¹ by positivity]
  have := prob_mu N hN
  have := prob_nu N hN
  have hC : OMA.S_mo_227770.CallClose (ε : ℝ) (mu N) (nu N) := fun K =>
    ⟨integrable_mu N hN _, integrable_nu N hN _, (call_diff N K).trans_lt hsmall⟩
  obtain ⟨γ, hγ, hlt⟩ := H ε hε (mu N) (nu N) inferInstance inferInstance hC
  have hge := coupling_ge N γ hγ
  have : (f ε : ENNReal) < 1 := by exact_mod_cast hfε
  exact absurd (hge.trans_lt (hlt.trans this)) (lt_irrefl _)
