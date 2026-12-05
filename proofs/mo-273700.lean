import OMAStatements.S_mo_273700

open OMA.S_mo_273700 MeasureTheory Set
open scoped BigOperators ENNReal

private theorem supporting_multiplier (M : Set (ℝ × ℝ)) (ε : ℝ) (hM : Convex ℝ M)
    (hstrict : ∃ z ∈ M, z.1 < ε)
    (hlin : ∃ a b : ℝ, 0 ≤ b ∧ ∀ z ∈ M, z.2 ≤ a + b * z.1) :
    ∃ V : ℝ, IsLUB (feasibleProfit M ε) V ∧ IsLeast (dualUpper M ε) V := by
  obtain ⟨p,hp,hpc⟩ := hstrict
  obtain ⟨a,b,hb,hlin⟩ := hlin
  let T := feasibleProfit M ε
  have hTn : T.Nonempty := ⟨p.2, p,hp,hpc.le,rfl⟩
  have hTb : BddAbove T := by
    refine ⟨a+b*ε, ?_⟩
    rintro r ⟨z,hz,hzc,rfl⟩
    exact (hlin z hz).trans (add_le_add_right (mul_le_mul_of_nonneg_left hzc hb) a)
  let V := sSup T
  have hVU : IsLUB T V := isLUB_csSup hTn hTb
  have hval (z : ℝ × ℝ) (hz : z ∈ M) (hzc : z.1 ≤ ε) : z.2 ≤ V :=
    hVU.1 ⟨z,hz,hzc,rfl⟩
  have hslope (u v : ℝ × ℝ) (hu : u ∈ M) (hv : v ∈ M) (huc : u.1 < ε)
      (hvc : ε < v.1) : (v.2-V)/(v.1-ε) ≤ (V-u.2)/(ε-u.1) := by
    let d := v.1-u.1
    have hd : 0 < d := sub_pos.mpr (huc.trans hvc)
    let α := (v.1-ε)/d
    let β := (ε-u.1)/d
    have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hvc.le) hd.le
    have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr huc.le) hd.le
    have hab : α+β=1 := by
      change (v.1-ε)/d+(ε-u.1)/d=1
      rw [← add_div, show v.1-ε+(ε-u.1)=d by dsimp [d]; ring, div_self hd.ne']
    let z := α • u + β • v
    have hz : z ∈ M := hM hu hv hα hβ hab
    have hzc : z.1 = ε := by
      change (v.1-ε)/d*u.1+(ε-u.1)/d*v.1=ε
      field_simp [hd.ne']
      dsimp [d]
      ring
    have h := mul_le_mul_of_nonneg_right (hval z hz hzc.le) hd.le
    have he : z.2 * d = (v.1-ε)*u.2+(ε-u.1)*v.2 := by
      change ((v.1-ε)/d*u.2+(ε-u.1)/d*v.2)*d=_
      field_simp [hd.ne']
    rw [he] at h
    apply (div_le_div_iff₀ (sub_pos.mpr hvc) (sub_pos.mpr huc)).mpr
    dsimp [d] at h
    nlinarith only [h]
  let S : Set ℝ := insert 0 {l | ∃ z ∈ M, ε < z.1 ∧ l = (z.2-V)/(z.1-ε)}
  have hSn : S.Nonempty := ⟨0, mem_insert _ _⟩
  have hSupper (u : ℝ × ℝ) (hu : u ∈ M) (huc : u.1 < ε) :
      ∀ l ∈ S, l ≤ (V-u.2)/(ε-u.1) := by
    intro l hl
    rcases hl with h | ⟨v,hv,hvc,rfl⟩
    · have h' : l = 0 := h
      rw [h']
      exact div_nonneg (sub_nonneg.mpr (hval u hu huc.le)) (sub_nonneg.mpr huc.le)
    · exact hslope u v hu hv huc hvc
  have hSb : BddAbove S := ⟨(V-p.2)/(ε-p.1), hSupper p hp hpc⟩
  let multiplier := sSup S
  have hmultiplier : 0 ≤ multiplier := le_csSup hSb (mem_insert _ _)
  have hmaj (z : ℝ × ℝ) (hz : z ∈ M) : z.2 + multiplier * (ε-z.1) ≤ V := by
    rcases lt_trichotomy z.1 ε with hlt | he | hgt
    · have hle : multiplier ≤ (V-z.2)/(ε-z.1) := csSup_le hSn (hSupper z hz hlt)
      have := (le_div_iff₀ (sub_pos.mpr hlt)).mp hle
      linarith
    · simpa only [he, sub_self, mul_zero, add_zero] using hval z hz he.le
    · have hle : (z.2-V)/(z.1-ε) ≤ multiplier := le_csSup hSb (Or.inr ⟨z,hz,hgt,rfl⟩)
      have := (div_le_iff₀ (sub_pos.mpr hgt)).mp hle
      linarith
  refine ⟨V,hVU, ⟨⟨multiplier,hmultiplier,hmaj⟩, ?_⟩⟩
  rintro d ⟨m,hm,hd⟩
  apply hVU.2
  rintro r ⟨z,hz,hzc,rfl⟩
  exact (le_add_of_nonneg_right (mul_nonneg hm (sub_nonneg.mpr hzc))).trans (hd z hz)

section

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]

private theorem mixed_integral (f : X → ℝ) (μ ν : Measure X) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hμ : Integrable f μ) (hν : Integrable f ν) :
    Integrable f (ENNReal.ofReal a • μ + ENNReal.ofReal b • ν) ∧
    (∫ x, f x ∂(ENNReal.ofReal a • μ + ENNReal.ofReal b • ν)) =
      a * (∫ x, f x ∂μ) + b * (∫ x, f x ∂ν) := by
  have h₁ := hμ.smul_measure (c := ENNReal.ofReal a) ENNReal.ofReal_ne_top
  have h₂ := hν.smul_measure (c := ENNReal.ofReal b) ENNReal.ofReal_ne_top
  refine ⟨h₁.add_measure h₂, ?_⟩
  rw [integral_add_measure h₁ h₂, integral_smul_measure, integral_smul_measure]
  simp [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul]

private theorem convex_moments (cost : ι → X → ℝ) (profit : X → ℝ) :
    Convex ℝ (momentRegion cost profit) := by
  rintro _ ⟨μ,hμ,hμc,hμp,rfl⟩ _ ⟨ν,hν,hνc,hνp,rfl⟩ a b ha hb hab
  let τ (i : ι) := ENNReal.ofReal a • μ i + ENNReal.ofReal b • ν i
  have hτ (i : ι) : IsProbabilityMeasure (τ i) := by
    let _ := hμ i
    let _ := hν i
    refine ⟨?_⟩
    simp [τ, ← ENNReal.ofReal_add ha hb, hab]
  have hmean (f : ι → X → ℝ) (hμf : ∀ i, Integrable (f i) (μ i))
      (hνf : ∀ i, Integrable (f i) (ν i)) :
      meanMoment f τ = a * meanMoment f μ + b * meanMoment f ν := by
    unfold meanMoment
    simp_rw [τ, fun i => (mixed_integral (f i) (μ i) (ν i) a b ha hb (hμf i) (hνf i)).2,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  refine ⟨τ,hτ,fun i => (mixed_integral (cost i) (μ i) (ν i) a b ha hb (hμc i) (hνc i)).1,
    fun i => (mixed_integral profit (μ i) (ν i) a b ha hb (hμp i) (hνp i)).1, ?_⟩
  ext
  · exact (hmean cost hμc hνc).symm
  · exact (hmean (fun _ => profit) hμp hνp).symm

private theorem measure_duality [Nonempty ι] [MeasurableSingletonClass X]
    (cost : ι → X → ℝ) (profit : X → ℝ) (center : ι → X) (ε : ℝ) (a : ι → ℝ) (b : ℝ)
    (hε : 0 < ε) (hc : ∀ i, cost i (center i) = 0) (hb : 0 ≤ b)
    (hlin : ∀ i x, profit x ≤ a i + b * cost i x) :
    ∃ V : ℝ, IsLUB (feasibleProfit (momentRegion cost profit) ε) V ∧
      IsLeast (dualUpper (momentRegion cost profit) ε) V := by
  refine supporting_multiplier _ _ (convex_moments cost profit) ?_ ?_
  · let μ (i : ι) := Measure.dirac (center i)
    refine ⟨(meanMoment cost μ, meanMoment (fun _ => profit) μ), ⟨μ,?_,?_,?_,rfl⟩, ?_⟩
    · intro i
      infer_instance
    · intro i
      exact integrable_dirac (a := center i) (f := cost i) (by simp)
    · intro i
      exact integrable_dirac (a := center i) (f := profit) (by simp)
    · simpa [meanMoment, μ, hc] using hε
  · refine ⟨(∑ i, a i) / Fintype.card ι,b,hb,?_⟩
    rintro z ⟨μ,hμ,hμc,hμp,rfl⟩
    have hi (i : ι) : (∫ x, profit x ∂μ i) ≤ a i + b * (∫ x, cost i x ∂μ i) := by
      let _ := hμ i
      have hh := integral_mono (hμp i) ((integrable_const (a i)).add ((hμc i).const_mul b)) (hlin i)
      simpa [integral_add (integrable_const (a i)) ((hμc i).const_mul b), integral_const_mul] using hh
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    change meanMoment (fun _ => profit) μ ≤ _ + b * meanMoment cost μ
    unfold meanMoment
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)

end

theorem OMA.solution : type_of% @OMA.S_mo_273700.main := by
  constructor
  · exact supporting_multiplier
  · intro ι X _ _ _ _
    exact measure_duality
