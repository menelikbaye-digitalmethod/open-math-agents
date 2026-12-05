import OMAStatements.S_mo_290425

open Filter Set MeasureTheory TopologicalSpace
open scoped ENNReal Topology Uniformity
open OMA.S_mo_290425

namespace HaarNull290425

abbrev CantorMaps := C(ℕ → Bool, X)

theorem mapBaire : BaireSpace CantorMaps := by
  let coordU (n : ℕ) : UniformSpace (ZMod (2 ^ n)) := ⊥
  have (n : ℕ) : DiscreteUniformity (ZMod (2 ^ n)) := ⟨rfl⟩
  have (n : ℕ) : (𝓤 (ZMod (2 ^ n))).IsCountablyGenerated := by
    change (𝓤[(⊥ : UniformSpace (ZMod (2 ^ n)))]).IsCountablyGenerated
    rw [bot_uniformity]
    infer_instance
  have : CompleteSpace CantorMaps := inferInstance
  have : (𝓤 CantorMaps).IsCountablyGenerated := inferInstance
  have : IsCompletelyPseudoMetrizableSpace CantorMaps := inferInstance
  infer_instance

def zeroAt (n : ℕ) : Set CantorMaps := {f | ∀ t, f t n = 0}

theorem isOpen_zeroAt (n : ℕ) : IsOpen (zeroAt n) := by
  have ho : IsOpen {x : X | x n = 0} :=
    (isOpen_discrete ({0} : Set (ZMod (2 ^ n)))).preimage
      (continuous_apply n : Continuous (fun x : X => x n))
  convert
    (ContinuousMap.isOpen_setOfPred_mapsTo (K := univ) isCompact_univ ho :
      IsOpen {f : CantorMaps | MapsTo f univ {x : X | x n = 0}}) using 1
  ext f
  exact ⟨fun h t _ => h t, fun h t => h (mem_univ t)⟩

def eraseCoordinate (f : CantorMaps) (n : ℕ) : CantorMaps :=
  ContinuousMap.pi fun i =>
    if i = n then ContinuousMap.const _ 0 else
      (⟨fun x : X => x i, continuous_apply i⟩ : C(X, ZMod (2 ^ i))).comp f

theorem eraseCoordinate_tendsto (f : CantorMaps) :
    Tendsto (eraseCoordinate f) atTop (𝓝 f) := by
  let coordU (n : ℕ) : UniformSpace (ZMod (2 ^ n)) := ⊥
  rw [ContinuousMap.tendsto_iff_tendstoUniformly, tendstoUniformly_iff_tendsto, Pi.uniformity]
  refine tendsto_iInf.mpr fun i => tendsto_comap_iff.mpr ?_
  change Tendsto (fun q : ℕ × (ℕ → Bool) => (f q.2 i, eraseCoordinate f q.1 q.2 i))
    (atTop ×ˢ ⊤) (𝓤[(⊥ : UniformSpace (ZMod (2 ^ i)))])
  rw [bot_uniformity, tendsto_principal]
  have he : ∀ᶠ q : ℕ × (ℕ → Bool) in atTop ×ˢ ⊤, i < q.1 :=
    tendsto_fst.eventually (eventually_gt_atTop i)
  filter_upwards [he] with q hq
  change f q.2 i = eraseCoordinate f q.1 q.2 i
  simp [eraseCoordinate, hq.ne]

theorem dense_zeroAfter (N : ℕ) : Dense (⋃ n ≥ N, zeroAt n) := by
  intro f
  apply mem_closure_of_tendsto (eraseCoordinate_tendsto f)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hn, by
    intro t
    simp [eraseCoordinate]⟩⟩


theorem cantorProbability : IsProbabilityMeasure cantorMeasure := by
  unfold cantorMeasure
  infer_instance

theorem exists_small_fiber (f : CantorMaps) (n : ℕ) :
    ∃ a : ZMod (2 ^ n), cantorMeasure {t | f t n = a} ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
  classical
  have := cantorProbability
  have : NeZero (2 ^ n : ℕ) := ⟨by positivity⟩
  let mass (a : ZMod (2 ^ n)) := cantorMeasure {t | f t n = a}
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ mass Finset.univ_nonempty
  have hsum : ∑ i : ZMod (2 ^ n), mass i = 1 := by
    change (∑ i : ZMod (2 ^ n), cantorMeasure ((fun t => f t n) ⁻¹' {i})) = 1
    rw [sum_measure_preimage_singleton]
    · simp
    · intro i _
      exact ((isClosed_singleton : IsClosed ({i} : Set (ZMod (2 ^ n)))).preimage
        ((continuous_apply n).comp f.continuous)).measurableSet
  have hmul : (2 : ℝ≥0∞) ^ n * mass a ≤ 1 := by
    calc
      (2 : ℝ≥0∞) ^ n * mass a = ∑ _i : ZMod (2 ^ n), mass a := by
        simp [Finset.sum_const, ZMod.card, nsmul_eq_mul]
      _ ≤ ∑ i : ZMod (2 ^ n), mass i := Finset.sum_le_sum fun _ hi => ha _ hi
      _ = 1 := hsum
  refine ⟨a, ?_⟩
  have h := mul_le_mul_of_nonneg_left hmul (zero_le (a := ((2 : ℝ≥0∞) ^ n)⁻¹))
  rw [ENNReal.inv_mul_cancel_left (by positivity) (by finiteness), mul_one, ENNReal.inv_pow] at h
  exact h

theorem exists_full_translate (f : CantorMaps) (hf : ∀ N : ℕ, ∃ n ≥ N, ∀ t, f t n = 0) :
    ∃ x : X, cantorMeasure (f ⁻¹' ((fun a => a + x) '' B)) = 1 := by
  classical
  have := cantorProbability
  have hcoord (n : ℕ) : ∃ x : ZMod (2 ^ n),
      (0 < n → (∀ t, f t n = 0) → x = 0) ∧
        cantorMeasure {t | f t n = x + 1} ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    by_cases hn : 0 < n ∧ ∀ t, f t n = 0
    · have : Nontrivial (ZMod (2 ^ n)) := ZMod.nontrivial_iff.mpr
        (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hn.1.ne').ne'
      refine ⟨0, by simp, ?_⟩
      simp [hn.2, zero_ne_one]
    · obtain ⟨a, ha⟩ := exists_small_fiber f n
      exact ⟨a - 1, fun hp hz => (hn ⟨hp, hz⟩).elim, by simpa using ha⟩
  choose x hxzero hxmass using hcoord
  let bad (n : ℕ) : Set (ℕ → Bool) := {t | f t n = x n + 1}
  have hfinite : (∑' n, cantorMeasure (bad n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hxmass)
    simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using ENNReal.ofNat_ne_top
  have hae : ∀ᵐ t ∂cantorMeasure, ∀ᶠ n in atTop, t ∉ bad n := ae_eventually_notMem hfinite
  refine ⟨x, ?_⟩
  have hfull : ∀ᵐ t ∂cantorMeasure, t ∈ f ⁻¹' ((fun a => a + x) '' B) := by
    filter_upwards [hae] with t ht
    obtain ⟨m, hm⟩ := eventually_atTop.mp ht
    refine ⟨f t - x, ⟨?_, ?_⟩, sub_add_cancel _ _⟩
    · refine ⟨f t - x - one, ⟨m, fun n hn => ?_⟩, sub_add_cancel _ _⟩
      have hne : f t n ≠ x n + 1 := hm n hn
      simpa only [Pi.sub_apply, one, sub_sub] using sub_ne_zero.mpr hne
    · rintro ⟨N, hN⟩
      obtain ⟨n, hn, hz⟩ := hf (N + 1)
      exact hN n (by omega) (by simp [hz t, hxzero n (by omega) hz])
  exact measure_congr (eventuallyEq_univ.mpr hfull) |>.trans measure_univ

end HaarNull290425

open HaarNull290425

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290425.main) := by
  intro h
  change {f : CantorMaps | ∀ x : X, cantorMeasure (f ⁻¹' ((fun a => a + x) '' B)) = 0}
    ∈ residual CantorMaps at h
  have hzero : (⋂ N : ℕ, ⋃ n ≥ N, zeroAt n) ∈ residual CantorMaps := by
    apply countable_iInter_mem.mpr
    intro N
    exact residual_of_dense_open (isOpen_iUnion fun n => isOpen_iUnion fun _ => isOpen_zeroAt n)
      (dense_zeroAfter N)
  have := mapBaire
  obtain ⟨f, hf, hz⟩ := (dense_of_mem_residual (inter_mem h hzero)).nonempty
  obtain ⟨x, hx⟩ := exists_full_translate f fun N => by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (mem_iInter.mp hz N)
    obtain ⟨hN, hz⟩ := mem_iUnion.mp hn
    exact ⟨n, hN, hz⟩
  have he := hx.symm.trans (hf x)
  exact one_ne_zero he
