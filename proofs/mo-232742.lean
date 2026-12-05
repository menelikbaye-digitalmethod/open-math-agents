import OMAStatements.S_mo_232742

open scoped BigOperators
open MeasureTheory ProbabilityTheory Set

namespace CovarianceCounterexample

open OMA.S_mo_232742

instance normalProbability : IsProbabilityMeasure normal :=
  inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))

instance vectorNormalProbability (n : ℕ) : IsProbabilityMeasure (vectorNormal n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => normal)))

instance samplesProbability (n m : ℕ) (weights : Measure (Fin m → ℝ))
    [IsProbabilityMeasure weights] : IsProbabilityMeasure (samples n m weights) :=
  inferInstanceAs (IsProbabilityMeasure ((Measure.pi (fun _ : Fin m => vectorNormal n)).prod weights))

lemma normal_Ioi_pos (b : ℝ) : 0 < normal.real (Ioi b) := by
  apply ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro hz
  have hv : volume (Ioi b) = 0 :=
    gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero hz
  rw [Real.volume_Ioi] at hv
  exact ENNReal.top_ne_zero hv

noncomputable def p : ℝ := normal.real (Ioi 1)

lemma p_pos : 0 < p := normal_Ioi_pos 1

noncomputable def count {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i, ((Ioi (1 : ℝ)).indicator (fun _ => (1 : ℝ))) (v i)

def normSq {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i, v i ^ 2

def goodVector (n : ℕ) : Set (Fin n → ℝ) := {v | p * (n : ℝ) / 2 ≤ normSq v}

lemma goodVector_measurable (n : ℕ) : MeasurableSet (goodVector n) := by
  unfold goodVector
  apply measurableSet_le measurable_const
  unfold normSq
  fun_prop

lemma count_le_size {n : ℕ} (v : Fin n → ℝ) : count v ≤ (n : ℝ) := by
  unfold count
  calc
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      by_cases hi : v i ∈ Ioi (1 : ℝ) <;> simp [hi]
    _ = _ := by simp

lemma count_le_normSq {n : ℕ} (v : Fin n → ℝ) : count v ≤ normSq v := by
  unfold count normSq
  exact Finset.sum_le_sum fun i _ => by
    by_cases hi : v i ∈ Ioi (1 : ℝ)
    · rw [indicator_of_mem hi]
      exact one_le_pow₀ (le_of_lt hi)
    · rw [indicator_of_notMem hi]
      positivity

lemma indicator_integrable {n : ℕ} (i : Fin n) :
    Integrable (fun v : Fin n → ℝ => (Ioi (1 : ℝ)).indicator (fun _ => (1 : ℝ)) (v i))
      (vectorNormal n) :=
  (integrable_const (1 : ℝ)).indicator (measurable_pi_apply i measurableSet_Ioi)

lemma integral_count (n : ℕ) : (∫ v, count v ∂vectorNormal n) = (n : ℝ) * p := by
  unfold count
  rw [integral_finsetSum _ (fun i _ => indicator_integrable i)]
  have hterm (i : Fin n) :
      (∫ v : Fin n → ℝ, (Ioi (1 : ℝ)).indicator (fun _ => (1 : ℝ)) (v i) ∂vectorNormal n) = p := by
    have hev : MeasurePreserving (Function.eval i : (Fin n → ℝ) → ℝ) (vectorNormal n) normal :=
      measurePreserving_eval (fun _ : Fin n => normal) i
    change (∫ v : Fin n → ℝ, ((Function.eval i ⁻¹' Ioi (1 : ℝ)).indicator
      (1 : (Fin n → ℝ) → ℝ)) v ∂vectorNormal n) = p
    have hset : MeasurableSet ((Function.eval i : (Fin n → ℝ) → ℝ) ⁻¹' Ioi (1 : ℝ)) :=
      hev.measurable measurableSet_Ioi
    rw [integral_indicator_one (μ := vectorNormal n) hset]
    unfold p Measure.real
    rw [← Measure.map_apply hev.measurable measurableSet_Ioi, hev.map_eq]
  simp [hterm]

lemma vector_probability (n : ℕ) (hn : 0 < n) : p / 2 ≤ (vectorNormal n).real (goodVector n) := by
  have hM := goodVector_measurable n
  have hmono (v : Fin n → ℝ) :
      count v ≤ p * (n : ℝ) / 2 + (goodVector n).indicator (fun _ => (n : ℝ)) v := by
    by_cases hv : v ∈ goodVector n
    · rw [indicator_of_mem hv]
      linarith [count_le_size v, mul_nonneg p_pos.le (Nat.cast_nonneg (α := ℝ) n)]
    · rw [indicator_of_notMem hv, add_zero]
      exact (count_le_normSq v).trans (le_of_not_ge hv)
  have hci : Integrable count (vectorNormal n) :=
    integrable_finsetSum _ (fun i _ => indicator_integrable i)
  have hconstant : Integrable (fun _ : Fin n → ℝ => p * (n : ℝ) / 2) (vectorNormal n) :=
    integrable_const _
  have hind : Integrable ((goodVector n).indicator (fun _ => (n : ℝ))) (vectorNormal n) :=
    (integrable_const _).indicator hM
  have hi := integral_mono hci (hconstant.add hind) hmono
  simp only [Pi.add_apply, integral_count, integral_add hconstant hind, integral_const,
    probReal_univ, integral_indicator_const _ hM, smul_eq_mul] at hi
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (mul_le_mul_iff_right₀ hnR).mp
  linarith

lemma upper_measurable (n m : ℕ) (δ : ℝ) : MeasurableSet (upperEvent n m δ) := by
  have he : upperEvent n m δ = ⋂ v : Fin n → ℝ,
      {s : Sample n m | (∑ k, s.2 k ^ 2 * (∑ i, s.1 k i * v i) ^ 2) ≤
        (m : ℝ) * (1 + δ) * ∑ i, v i ^ 2} := by
    ext s
    simp [upperEvent]
  rw [he]
  exact (isClosed_iInter (fun _ => isClosed_le (by fun_prop) continuous_const)).measurableSet

noncomputable def cutoff (K : ℕ) : ℝ := 4 * (K : ℝ) / p + 1

lemma rank_one_failure {n K : ℕ} (hn : 0 < n)
    (s : Sample n (K * n)) (j : Fin (K * n))
    (ha : s.1 j ∈ goodVector n) (hb : s.2 j ∈ Ioi (cutoff K)) :
    s ∉ upperEvent n (K * n) (1 / 2) := by
  intro hu
  let v := s.1 j
  let a := normSq v
  let b := s.2 j
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha' : p * (n : ℝ) / 2 ≤ a := ha
  have hapos : 0 < a := (div_pos (mul_pos p_pos hnR) (by norm_num)).trans_le ha'
  have hb' : 4 * (K : ℝ) / p + 1 < b := hb
  have hcut : 0 ≤ 4 * (K : ℝ) / p := div_nonneg (by positivity) p_pos.le
  have hb1 : 1 < b := by linarith
  have hbsq : 4 * (K : ℝ) < b ^ 2 * p := by
    have h : 4 * (K : ℝ) < b * p := (div_lt_iff₀ p_pos).mp (by linarith)
    have hs : b ≤ b ^ 2 := by nlinarith [mul_nonneg (zero_le_one.trans hb1.le) (sub_nonneg.mpr hb1.le)]
    exact h.trans_le (mul_le_mul_of_nonneg_right hs p_pos.le)
  have hbig : (K * n : ℝ) * 2 < b ^ 2 * a := by
    calc
      _ < b ^ 2 * (p * (n : ℝ) / 2) := by
        have hh := mul_lt_mul_of_pos_right hbsq hnR
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left ha' (sq_nonneg b)
  have hterm : b ^ 2 * a ^ 2 ≤ (∑ k : Fin (K * n), s.2 k ^ 2 * (∑ i, s.1 k i * v i) ^ 2) := by
    have hv : (∑ i, s.1 j i * v i) = a := by
      unfold a normSq
      apply Finset.sum_congr rfl
      intro i _
      change v i * v i = (v i) ^ 2
      ring
    rw [← hv]
    apply Finset.single_le_sum (f := fun k : Fin (K * n) =>
      s.2 k ^ 2 * (∑ i, s.1 k i * v i) ^ 2)
    · intro k _
      positivity
    · exact Finset.mem_univ j
  have hu' := hu v
  have hsum : (∑ i, v i ^ 2) = a := rfl
  have hu₂ : (∑ k : Fin (K * n), s.2 k ^ 2 * (∑ i, s.1 k i * v i) ^ 2) ≤
      (K * n : ℝ) * 2 * a := by
    calc
      _ ≤ (K * n : ℝ) * (1 + 1 / 2) * a := by simpa only [hsum, Nat.cast_mul] using hu'
      _ ≤ _ := by gcongr; norm_num
  have hlarge := mul_lt_mul_of_pos_right hbig hapos
  nlinarith

noncomputable def rowLowerBound (K : ℕ) : ℝ :=
  p / 2 * normal.real (Ioi (cutoff K))

lemma rowLowerBound_pos (K : ℕ) : 0 < rowLowerBound K :=
  mul_pos (div_pos p_pos (by norm_num)) (normal_Ioi_pos _)

lemma failure_probability (n K : ℕ) (hn : 0 < n) (hK : 0 < K)
    (weights : Measure (Fin (K * n) → ℝ)) [IsProbabilityMeasure weights]
    (hweights : ∀ k, weights.map (Function.eval k) = normal) :
    rowLowerBound K ≤
      (samples n (K * n) weights).real (upperEvent n (K * n) (1 / 2))ᶜ := by
  let j : Fin (K * n) := ⟨0, Nat.mul_pos hK hn⟩
  let V : Set (Fin (K * n) → Fin n → ℝ) := Function.eval j ⁻¹' goodVector n
  let W : Set (Fin (K * n) → ℝ) := Function.eval j ⁻¹' Ioi (cutoff K)
  have hA : V ×ˢ W ⊆ (upperEvent n (K * n) (1 / 2))ᶜ := fun s hs =>
    rank_one_failure hn s j hs.1 hs.2
  have hV :
      Measure.pi (fun _ : Fin (K * n) => vectorNormal n) V = vectorNormal n (goodVector n) := by
    have he := measurePreserving_eval (fun _ : Fin (K * n) => vectorNormal n) j
    calc
      _ = (Measure.pi (fun _ : Fin (K * n) => vectorNormal n)).map
          (Function.eval j) (goodVector n) :=
        (Measure.map_apply he.measurable (goodVector_measurable n)).symm
      _ = _ := by rw [he.map_eq]
  have hW : weights W = normal (Ioi (cutoff K)) := by
    rw [← hweights j, Measure.map_apply (measurable_pi_apply j) measurableSet_Ioi]
  have hprod :
      (samples n (K * n) weights).real (V ×ˢ W) =
        (vectorNormal n).real (goodVector n) * normal.real (Ioi (cutoff K)) := by
    simp only [samples, Measure.real, Measure.prod_prod, hV, hW, ENNReal.toReal_mul]
  exact ((mul_le_mul_of_nonneg_right (vector_probability n hn) ENNReal.toReal_nonneg).trans_eq
    hprod.symm).trans (measureReal_mono hA)

end CovarianceCounterexample

open OMA.S_mo_232742 CovarianceCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232742.main) := by
  intro H
  obtain ⟨C, _, h⟩ := H (1 / 2) (by norm_num)
  let K : ℕ := ⌈C⌉₊ + 1
  have hK : 0 < K := Nat.succ_pos _
  have hCK : C ≤ (K : ℝ) := by
    unfold K
    push_cast
    linarith [Nat.le_ceil C]
  let ε := rowLowerBound K / 2
  have hε : 0 < ε := div_pos (rowLowerBound_pos K) (by norm_num)
  obtain ⟨N, hN⟩ := h ε hε
  let n := N + 1
  have hn : 0 < n := Nat.succ_pos _
  let weights : Measure (Fin (K * n) → ℝ) := Measure.pi (fun _ => normal)
  have hwp : IsProbabilityMeasure weights :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin (K * n) => normal)))
  have hw (k : Fin (K * n)) : weights.map (Function.eval k) = normal :=
    (measurePreserving_eval (fun _ : Fin (K * n) => normal) k).map_eq
  have hge : C * (n : ℝ) ≤ ((K * n : ℕ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right hCK (Nat.cast_nonneg n)
  have hh := hN n (K * n) hn (Nat.le_succ _) (Nat.mul_pos hK hn) hge weights hwp hw
  have hf := failure_probability n K hn hK weights hw
  rw [measureReal_compl (upper_measurable n (K * n) (1 / 2)), probReal_univ] at hf
  dsimp only [ε] at hh
  linarith [rowLowerBound_pos K]
