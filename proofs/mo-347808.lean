import OMAStatements.S_mo_347808

open MeasureTheory OMA.S_mo_347808
open scoped ENNReal

/-- A continuous function on a compact space is integrable for a finite measure. -/
theorem OMA.intC347808 {α : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (F : α → ℝ) (hF : Continuous F) :
    Integrable F μ :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

/-- The integral for an even mixture of two probability measures. -/
theorem OMA.mix347808 {α : Type*} [MeasurableSpace α] (a b : Measure α) (F : α → ℝ)
    (ha : Integrable F a) (hb : Integrable F b) :
    ∫ x, F x ∂((2⁻¹ : ℝ≥0∞) • a + (2⁻¹ : ℝ≥0∞) • b) = ((∫ x, F x ∂a) + ∫ x, F x ∂b) / 2 := by
  rw [integral_add_measure (ha.smul_measure (by simp)) (hb.smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure]
  simp
  ring

/-- The uniform law on the segment `{0} × [0, 1]`. -/
noncomputable def OMA.lam347808 : Measure (unitInterval × unitInterval) :=
  Measure.map (fun t : ℝ => ((0 : unitInterval), Set.projIcc (0 : ℝ) 1 zero_le_one t))
    (volume.restrict (Set.Icc (0 : ℝ) 1))

noncomputable def OMA.mu347808 : Measure (unitInterval × unitInterval) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : unitInterval), (1 : unitInterval))
    + (2⁻¹ : ℝ≥0∞) • OMA.lam347808

noncomputable def OMA.nu347808 : Measure (unitInterval × unitInterval) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac ((0 : unitInterval), (0 : unitInterval))
    + (2⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : unitInterval), (0 : unitInterval))

theorem OMA.phiMeas347808 :
    Measurable (fun t : ℝ => ((0 : unitInterval), Set.projIcc (0 : ℝ) 1 zero_le_one t)) :=
  (continuous_const.prodMk continuous_projIcc).measurable

theorem OMA.lamProb347808 : IsProbabilityMeasure OMA.lam347808 := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  exact Measure.isProbabilityMeasure_map OMA.phiMeas347808.aemeasurable

theorem OMA.muProb347808 : IsProbabilityMeasure OMA.mu347808 := by
  have := OMA.lamProb347808
  refine ⟨?_⟩
  simp [OMA.mu347808, ENNReal.inv_two_add_inv_two]

theorem OMA.nuProb347808 : IsProbabilityMeasure OMA.nu347808 := by
  refine ⟨?_⟩
  simp [OMA.nu347808, ENNReal.inv_two_add_inv_two]

theorem OMA.intLam347808 (F : unitInterval × unitInterval → ℝ) (hF : Continuous F) :
    ∫ p, F p ∂OMA.lam347808
      = ∫ t in Set.Icc (0 : ℝ) 1, F ((0 : unitInterval), Set.projIcc (0 : ℝ) 1 zero_le_one t) :=
  integral_map OMA.phiMeas347808.aemeasurable hF.aestronglyMeasurable

theorem OMA.intMu347808 (F : unitInterval × unitInterval → ℝ) (hF : Continuous F) :
    ∫ p, F p ∂OMA.mu347808 = (F (1, 1)
      + ∫ t in Set.Icc (0 : ℝ) 1, F ((0 : unitInterval), Set.projIcc (0 : ℝ) 1 zero_le_one t)) / 2 := by
  have := OMA.lamProb347808
  rw [OMA.mu347808, OMA.mix347808 _ _ F (OMA.intC347808 _ F hF) (OMA.intC347808 _ F hF),
    integral_dirac, OMA.intLam347808 F hF]

theorem OMA.intNu347808 (F : unitInterval × unitInterval → ℝ) (hF : Continuous F) :
    ∫ p, F p ∂OMA.nu347808 = (F (0, 0) + F (1, 0)) / 2 := by
  rw [OMA.nu347808, OMA.mix347808 _ _ F (OMA.intC347808 _ F hF) (OMA.intC347808 _ F hF),
    integral_dirac, integral_dirac]

/-- The value of a triple for the two measures above. -/
theorem OMA.pay347808 (f g h : C(unitInterval × unitInterval, ℝ)) :
    payoff OMA.mu347808 OMA.nu347808 f g h
      = (f (1, 1) + ∫ t in Set.Icc (0 : ℝ) 1, f (0, Set.projIcc (0 : ℝ) 1 zero_le_one t)) / 2
        + (g (0, 0) + g (1, 0)) / 2
        + ((h (1, 0) + h (1, 1)) / 2 + ∫ t in Set.Icc (0 : ℝ) 1,
            (h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 0)
              + h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 1)) / 2) / 2 := by
  have := OMA.muProb347808
  have := OMA.nuProb347808
  have hprod : ∫ z : (unitInterval × unitInterval) × (unitInterval × unitInterval),
      h (z.1.2, z.2.1) ∂(OMA.mu347808.prod OMA.nu347808)
      = ∫ p, (h (p.2, 0) + h (p.2, 1)) / 2 ∂OMA.mu347808 := by
    rw [integral_prod _ (OMA.intC347808 _ _ (by fun_prop))]
    exact integral_congr_ae (ae_of_all _ fun p =>
      OMA.intNu347808 (fun q => h (p.2, q.1)) (by fun_prop))
  unfold payoff
  rw [hprod, OMA.intMu347808 f f.continuous, OMA.intNu347808 g g.continuous,
    OMA.intMu347808 (fun p => (h (p.2, 0) + h (p.2, 1)) / 2) (by fun_prop)]

/-- The cost `|x_1 - x_3|`. -/
def OMA.cc347808 : C((unitInterval × unitInterval) × (unitInterval × unitInterval), ℝ) :=
  ⟨fun z => |(z.1.1 : ℝ) - (z.2.1 : ℝ)|, by fun_prop⟩

def OMA.ff347808 (m : ℕ) : C(unitInterval × unitInterval, ℝ) :=
  ⟨fun p => -|(p.1 : ℝ) - (p.2 : ℝ) ^ m|, by fun_prop⟩

def OMA.hh347808 (m : ℕ) : C(unitInterval × unitInterval, ℝ) :=
  ⟨fun p => |(p.1 : ℝ) ^ m - (p.2 : ℝ)|, by fun_prop⟩

theorem OMA.feas347808 (m : ℕ) :
    feasible OMA.cc347808 (OMA.ff347808 m) 0 (OMA.hh347808 m) := by
  intro p q
  show -|(p.1 : ℝ) - (p.2 : ℝ) ^ m| + 0 + |(p.2 : ℝ) ^ m - (q.1 : ℝ)| ≤ |(p.1 : ℝ) - (q.1 : ℝ)|
  have h1 := abs_sub_le ((p.2 : ℝ) ^ m) (p.1 : ℝ) (q.1 : ℝ)
  have h2 := abs_sub_comm (p.1 : ℝ) ((p.2 : ℝ) ^ m)
  linarith

theorem OMA.payVal347808 (m : ℕ) :
    payoff OMA.mu347808 OMA.nu347808 (OMA.ff347808 m) 0 (OMA.hh347808 m)
      = 1 / 2 - (1 / ((m : ℝ) + 1)) / 2 := by
  rw [OMA.pay347808]
  have e1 : ∫ t in Set.Icc (0 : ℝ) 1,
      OMA.ff347808 m (0, Set.projIcc (0 : ℝ) 1 zero_le_one t) = -(1 / ((m : ℝ) + 1)) := by
    have h1 : ∫ t in Set.Icc (0 : ℝ) 1, OMA.ff347808 m (0, Set.projIcc (0 : ℝ) 1 zero_le_one t)
        = ∫ t in Set.Icc (0 : ℝ) 1, -t ^ m := by
      refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
      show -|((0 : unitInterval) : ℝ) - ((Set.projIcc (0 : ℝ) 1 zero_le_one t : unitInterval) : ℝ) ^ m|
        = -t ^ m
      rw [Set.projIcc_of_mem zero_le_one ht]
      have h0 : (0 : ℝ) ≤ t ^ m := pow_nonneg ht.1 m
      simp [abs_of_nonneg h0]
    rw [h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp [integral_pow]
  have e2 : ∫ t in Set.Icc (0 : ℝ) 1,
      (OMA.hh347808 m (Set.projIcc (0 : ℝ) 1 zero_le_one t, 0)
        + OMA.hh347808 m (Set.projIcc (0 : ℝ) 1 zero_le_one t, 1)) / 2 = 1 / 2 := by
    have h1 : ∫ t in Set.Icc (0 : ℝ) 1,
        (OMA.hh347808 m (Set.projIcc (0 : ℝ) 1 zero_le_one t, 0)
          + OMA.hh347808 m (Set.projIcc (0 : ℝ) 1 zero_le_one t, 1)) / 2
        = ∫ t in Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
      show (|((Set.projIcc (0 : ℝ) 1 zero_le_one t : unitInterval) : ℝ) ^ m
          - ((0 : unitInterval) : ℝ)|
        + |((Set.projIcc (0 : ℝ) 1 zero_le_one t : unitInterval) : ℝ) ^ m
          - ((1 : unitInterval) : ℝ)|) / 2 = 1 / 2
      rw [Set.projIcc_of_mem zero_le_one ht]
      have h0 : (0 : ℝ) ≤ t ^ m := pow_nonneg ht.1 m
      have h1 : t ^ m ≤ 1 := pow_le_one₀ ht.1 ht.2
      have h2 : |t ^ m - 1| = 1 - t ^ m := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      show (|t ^ m - ((0 : unitInterval) : ℝ)| + |t ^ m - ((1 : unitInterval) : ℝ)|) / 2 = 1 / 2
      have z0 : ((0 : unitInterval) : ℝ) = 0 := rfl
      have z1 : ((1 : unitInterval) : ℝ) = 1 := rfl
      rw [z0, z1, sub_zero, abs_of_nonneg h0, h2]
      ring
    rw [h1]
    simp
  have e3 : OMA.ff347808 m (1, 1) = 0 := by
    show -|((1 : unitInterval) : ℝ) - ((1 : unitInterval) : ℝ) ^ m| = 0
    simp
  have e4 : OMA.hh347808 m (1, 0) = 1 := by
    show |((1 : unitInterval) : ℝ) ^ m - ((0 : unitInterval) : ℝ)| = 1
    simp
  have e5 : OMA.hh347808 m (1, 1) = 0 := by
    show |((1 : unitInterval) : ℝ) ^ m - ((1 : unitInterval) : ℝ)| = 0
    simp
  rw [e1, e2, e3, e4, e5]
  simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_347808.main := by
  intro hall
  have hmu := OMA.muProb347808
  have hnu := OMA.nuProb347808
  obtain ⟨f, g, h, hfeas, hmax⟩ :=
    hall unitInterval isCompact_Icc OMA.cc347808 OMA.mu347808 OMA.nu347808
  have z0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  have z1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  have c1 : f (0, 1) + g (0, 0) + h (1, 0) ≤ 0 := by
    have h1 : f (0, 1) + g (0, 0) + h (1, 0)
        ≤ |((0 : unitInterval) : ℝ) - ((0 : unitInterval) : ℝ)| := hfeas (0, 1) (0, 0)
    simpa using h1
  have c3 : f (1, 1) + g (0, 0) + h (1, 0) ≤ 1 := by
    have h1 : f (1, 1) + g (0, 0) + h (1, 0)
        ≤ |((1 : unitInterval) : ℝ) - ((0 : unitInterval) : ℝ)| := hfeas (1, 1) (0, 0)
    simpa [z0, z1] using h1
  have c4 : f (1, 1) + g (1, 0) + h (1, 1) ≤ 0 := by
    have h1 : f (1, 1) + g (1, 0) + h (1, 1)
        ≤ |((1 : unitInterval) : ℝ) - ((1 : unitInterval) : ℝ)| := hfeas (1, 1) (1, 0)
    simpa using h1
  have ha : Continuous (fun t : ℝ => f (0, Set.projIcc (0 : ℝ) 1 zero_le_one t)) :=
    f.continuous.comp (continuous_const.prodMk continuous_projIcc)
  have hb : Continuous (fun t : ℝ => (h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 0)
      + h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 1)) / 2) :=
    ((h.continuous.comp (continuous_projIcc.prodMk continuous_const)).add
      (h.continuous.comp (continuous_projIcc.prodMk continuous_const))).div_const 2
  have hpt : ∀ t : ℝ, 0 ≤ 1 / 2 - (g (0, 0) + g (1, 0)) / 2
      - f (0, Set.projIcc (0 : ℝ) 1 zero_le_one t)
      - (h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 0)
        + h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 1)) / 2 := by
    intro t
    have h1 : f (0, Set.projIcc (0 : ℝ) 1 zero_le_one t) + g (0, 0)
        + h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 0)
        ≤ |((0 : unitInterval) : ℝ) - ((0 : unitInterval) : ℝ)| := hfeas (0, _) (0, 0)
    have h2 : f (0, Set.projIcc (0 : ℝ) 1 zero_le_one t) + g (1, 0)
        + h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 1)
        ≤ |((0 : unitInterval) : ℝ) - ((1 : unitInterval) : ℝ)| := hfeas (0, _) (1, 0)
    rw [sub_self, abs_zero] at h1
    rw [z0, z1, zero_sub, abs_neg, abs_one] at h2
    linarith
  have iA := ha.integrableOn_Icc (a := (0 : ℝ)) (b := 1) (μ := volume)
  have iB := hb.integrableOn_Icc (a := (0 : ℝ)) (b := 1) (μ := volume)
  have iC := (continuous_const (y := 1 / 2 - (g (0, 0) + g (1, 0)) / 2)).integrableOn_Icc
    (a := (0 : ℝ)) (b := 1) (μ := volume)
  have iCA : IntegrableOn (fun t : ℝ => 1 / 2 - (g (0, 0) + g (1, 0)) / 2
      - f (0, Set.projIcc (0 : ℝ) 1 zero_le_one t)) (Set.Icc 0 1) volume := iC.sub iA
  have iJ : IntegrableOn (fun t : ℝ => 1 / 2 - (g (0, 0) + g (1, 0)) / 2
      - f (0, Set.projIcc (0 : ℝ) 1 zero_le_one t)
      - (h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 0)
        + h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 1)) / 2) (Set.Icc 0 1) volume := iCA.sub iB
  have hJ : ∫ t in Set.Icc (0 : ℝ) 1, (1 / 2 - (g (0, 0) + g (1, 0)) / 2
      - f (0, Set.projIcc (0 : ℝ) 1 zero_le_one t)
      - (h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 0)
        + h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 1)) / 2)
      = 1 / 2 - (g (0, 0) + g (1, 0)) / 2
        - (∫ t in Set.Icc (0 : ℝ) 1, f (0, Set.projIcc (0 : ℝ) 1 zero_le_one t))
        - ∫ t in Set.Icc (0 : ℝ) 1, (h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 0)
            + h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 1)) / 2 := by
    rw [integral_sub iCA iB, integral_sub iC iA]
    simp
  have hJ0 : 0 ≤ ∫ t in Set.Icc (0 : ℝ) 1, (1 / 2 - (g (0, 0) + g (1, 0)) / 2
      - f (0, Set.projIcc (0 : ℝ) 1 zero_le_one t)
      - (h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 0)
        + h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 1)) / 2) :=
    setIntegral_nonneg measurableSet_Icc (fun t _ => hpt t)
  have hP := OMA.pay347808 f g h
  have hbound : ∀ m : ℕ, (∫ t in Set.Icc (0 : ℝ) 1, (1 / 2 - (g (0, 0) + g (1, 0)) / 2
      - f (0, Set.projIcc (0 : ℝ) 1 zero_le_one t)
      - (h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 0)
        + h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 1)) / 2))
      + (1 / 2 - f (1, 1) - (g (0, 0) + g (1, 0)) / 2 - (h (1, 0) + h (1, 1)) / 2)
      ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    have h1 := hmax (OMA.ff347808 m) 0 (OMA.hh347808 m) (OMA.feas347808 m)
    rw [OMA.payVal347808 m, hP] at h1
    rw [hJ]
    linarith
  have hzero : (∫ t in Set.Icc (0 : ℝ) 1, (1 / 2 - (g (0, 0) + g (1, 0)) / 2
      - f (0, Set.projIcc (0 : ℝ) 1 zero_le_one t)
      - (h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 0)
        + h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 1)) / 2)) = 0
      ∧ 1 / 2 - f (1, 1) - (g (0, 0) + g (1, 0)) / 2 - (h (1, 0) + h (1, 1)) / 2 = 0 := by
    by_contra hne
    have hpos : 0 < (∫ t in Set.Icc (0 : ℝ) 1, (1 / 2 - (g (0, 0) + g (1, 0)) / 2
        - f (0, Set.projIcc (0 : ℝ) 1 zero_le_one t)
        - (h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 0)
          + h (Set.projIcc (0 : ℝ) 1 zero_le_one t, 1)) / 2))
        + (1 / 2 - f (1, 1) - (g (0, 0) + g (1, 0)) / 2 - (h (1, 0) + h (1, 1)) / 2) := by
      by_contra hle
      apply hne
      constructor <;> linarith
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    linarith [hbound m]
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun t _ => hpt t)) iJ).mp hzero.1
  have hEq := Measure.eqOn_Icc_of_ae_eq volume (zero_ne_one' ℝ) hae
    ((continuous_const.sub ha).sub hb).continuousOn continuousOn_const
  have hat1 := hEq (Set.right_mem_Icc.mpr zero_le_one)
  have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := Set.projIcc_right _
  simp only [hp1, Pi.zero_apply] at hat1
  linarith [hzero.2]
