import OMAStatements.S_mo_71945
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory

namespace OMA.P_mo_71945

open OMA.S_mo_71945

private def toR (m : ℤ × ℤ) : ℝ × ℝ := ((m.1 : ℝ), (m.2 : ℝ))

private def disk (r : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < r ^ 2}

private lemma measurableSet_disk (r : ℝ) : MeasurableSet (disk r) :=
  isOpen_lt (by fun_prop) continuous_const |>.measurableSet

private lemma measurableSet_unitSquare : MeasurableSet unitSquare :=
  measurableSet_Ico.prod measurableSet_Ico

private lemma volume_unitSquare : volume unitSquare = 1 := by
  rw [unitSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one, mul_one]

private lemma isProbabilityMeasure_unitSquare :
    IsProbabilityMeasure (volume.restrict unitSquare) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitSquare]⟩

private lemma mem_disk_iff (r : ℝ) (p : ℝ × ℝ) (m : ℤ × ℤ) :
    ((m.1 : ℝ) - p.1) ^ 2 + ((m.2 : ℝ) - p.2) ^ 2 < r ^ 2 ↔ p - toR m ∈ disk r := by
  simp only [disk, toR, Set.mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub]
  constructor <;> intro h <;> linarith

private lemma lattice_ball_finite (r : ℝ) (p : ℝ × ℝ) :
    {m : ℤ × ℤ | p - toR m ∈ disk r}.Finite := by
  let a : ℝ := Nat.ceil |r| + 1
  have ha : |r| < a := by
    have := Nat.le_ceil |r|
    linarith
  let box : Finset (ℤ × ℤ) :=
    Finset.Icc (Int.floor (p.1 - a)) (Int.ceil (p.1 + a)) ×ˢ
      Finset.Icc (Int.floor (p.2 - a)) (Int.ceil (p.2 + a))
  have hsub : {m : ℤ × ℤ | p - toR m ∈ disk r} ⊆ (box : Set (ℤ × ℤ)) := by
    intro m hm
    simp only [disk, toR, Set.mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub] at hm
    have h1sq : (p.1 - m.1) ^ 2 < r ^ 2 := by linarith [sq_nonneg (p.2 - m.2)]
    have h2sq : (p.2 - m.2) ^ 2 < r ^ 2 := by linarith [sq_nonneg (p.1 - m.1)]
    have h1 : |p.1 - m.1| < |r| := sq_lt_sq.mp h1sq
    have h2 : |p.2 - m.2| < |r| := sq_lt_sq.mp h2sq
    rw [abs_lt] at h1 h2
    simp only [box, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact Int.floor_le_iff.mpr (by linarith)
    · exact Int.le_ceil_iff.mpr (by linarith)
    · exact Int.floor_le_iff.mpr (by linarith)
    · exact Int.le_ceil_iff.mpr (by linarith)
  exact box.finite_toSet.subset hsub

private lemma latticeCount_bound (r : ℝ) (hr : 0 < r) (p : ℝ × ℝ) :
    (latticeCount r p : ℝ) ≤ ((2 * Nat.ceil r + 3 : ℕ) : ℝ) ^ 2 := by
  let N : ℕ := Nat.ceil r
  have hN : r ≤ N := Nat.le_ceil r
  let S₁ : Finset ℤ := Finset.Icc (Int.floor p.1 - N - 1) (Int.floor p.1 + N + 1)
  let S₂ : Finset ℤ := Finset.Icc (Int.floor p.2 - N - 1) (Int.floor p.2 + N + 1)
  have hsub : {m : ℤ × ℤ | ((m.1 : ℝ) - p.1) ^ 2 + ((m.2 : ℝ) - p.2) ^ 2 < r ^ 2} ⊆
      (S₁ ×ˢ S₂ : Finset (ℤ × ℤ)) := by
    intro m hm
    simp only [Set.mem_ofPred_eq] at hm
    have h1 : |(m.1 : ℝ) - p.1| < r := by
      have : ((m.1 : ℝ) - p.1) ^ 2 < r ^ 2 := by linarith [sq_nonneg ((m.2 : ℝ) - p.2)]
      simpa [abs_of_pos hr] using sq_lt_sq.mp this
    have h2 : |(m.2 : ℝ) - p.2| < r := by
      have : ((m.2 : ℝ) - p.2) ^ 2 < r ^ 2 := by linarith [sq_nonneg ((m.1 : ℝ) - p.1)]
      simpa [abs_of_pos hr] using sq_lt_sq.mp this
    rw [abs_lt] at h1 h2
    have hp1l : (Int.floor p.1 : ℝ) ≤ p.1 := Int.floor_le p.1
    have hp1u : p.1 < Int.floor p.1 + 1 := Int.lt_floor_add_one p.1
    have hp2l : (Int.floor p.2 : ℝ) ≤ p.2 := Int.floor_le p.2
    have hp2u : p.2 < Int.floor p.2 + 1 := Int.lt_floor_add_one p.2
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, S₁, S₂]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact Int.le_of_lt (Int.cast_lt (R := ℝ).mp (by simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]; linarith))
    · exact Int.le_of_lt (Int.cast_lt (R := ℝ).mp (by simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]; linarith))
    · exact Int.le_of_lt (Int.cast_lt (R := ℝ).mp (by simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]; linarith))
    · exact Int.le_of_lt (Int.cast_lt (R := ℝ).mp (by simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]; linarith))
  have hcard : latticeCount r p ≤ (S₁ ×ˢ S₂).card := by
    rw [latticeCount, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (S₁ ×ˢ S₂).finite_toSet
  have hS₁ : S₁.card ≤ 2 * N + 3 := by
    rw [Int.card_Icc]; omega
  have hS₂ : S₂.card ≤ 2 * N + 3 := by
    rw [Int.card_Icc]; omega
  have hprod : (S₁ ×ˢ S₂).card ≤ (2 * N + 3) ^ 2 := by
    rw [Finset.card_product, sq]
    exact Nat.mul_le_mul hS₁ hS₂
  exact_mod_cast hcard.trans hprod

private lemma latticeCount_eq_tsum (r : ℝ) (p : ℝ × ℝ) :
    (latticeCount r p : ENNReal) =
      ∑' m : ℤ × ℤ, (disk r).indicator (fun _ => (1 : ENNReal)) (p - toR m) := by
  have hset : {m : ℤ × ℤ | ((m.1 : ℝ) - p.1) ^ 2 + ((m.2 : ℝ) - p.2) ^ 2 < r ^ 2} =
      {m : ℤ × ℤ | p - toR m ∈ disk r} := by
    ext m; exact mem_disk_iff r p m
  rw [latticeCount, hset]
  have hfin := lattice_ball_finite r p
  obtain ⟨s, hs⟩ := hfin.exists_finset_coe
  rw [← hs, Set.ncard_coe_finset, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  symm
  rw [tsum_eq_sum (s := s)]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have : p - toR m ∈ disk r := by
      have hm' : m ∈ (s : Set (ℤ × ℤ)) := hm
      rwa [hs] at hm'
    simp [this]
  · intro m hm
    have : p - toR m ∉ disk r := by
      have hm' : m ∉ (s : Set (ℤ × ℤ)) := hm
      rwa [hs] at hm'
    simp [this]

private lemma measurable_latticeCount (r : ℝ) :
    Measurable (fun p => (latticeCount r p : ℝ)) := by
  have h1 : Measurable (fun p => (latticeCount r p : ENNReal)) := by
    have hfun : (fun p => (latticeCount r p : ENNReal)) =
        fun p => ∑' m : ℤ × ℤ, (disk r).indicator (fun _ => (1 : ENNReal)) (p - toR m) :=
      funext (latticeCount_eq_tsum r)
    rw [hfun]
    refine Measurable.tsum fun m => ?_
    exact (measurable_const.indicator (measurableSet_disk r)).comp (measurable_id.sub measurable_const)
  have h2 : (fun p => (latticeCount r p : ℝ)) = fun p => ((latticeCount r p : ENNReal)).toReal := by
    ext p; simp
  rw [h2]
  exact h1.ennreal_toReal

private lemma lintegral_tiling {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    (∑' m : ℤ × ℤ, ∫⁻ p in unitSquare, S.indicator (fun _ => (1 : ENNReal)) (p - toR m)) =
      volume S := by
  let T : ℤ × ℤ → Set (ℝ × ℝ) := fun m => (fun q => q + toR m) ⁻¹' unitSquare
  have hT_meas : ∀ m, MeasurableSet (T m) := fun m =>
    measurableSet_unitSquare.preimage (continuous_id.add continuous_const).measurable
  have hT_disj : Pairwise (fun m m' => Disjoint (T m) (T m')) := by
    intro m m' hmm'
    rw [Set.disjoint_left]
    intro q hq1 hq2
    simp only [T, toR, unitSquare, Set.mem_preimage, Set.mem_prod, Set.mem_Ico,
      Prod.fst_add, Prod.snd_add] at hq1 hq2
    have h1 : m.1 = m'.1 := by
      have : |(m.1 - m'.1 : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      by_contra hne
      have hge : (1 : ℝ) ≤ |(m.1 - m'.1 : ℤ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
      push_cast at hge
      linarith
    have h2 : m.2 = m'.2 := by
      have : |(m.2 - m'.2 : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      by_contra hne
      have hge : (1 : ℝ) ≤ |(m.2 - m'.2 : ℤ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
      push_cast at hge
      linarith
    exact hmm' (Prod.ext h1 h2)
  have hT_univ : (⋃ m : ℤ × ℤ, T m) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro q
    refine Set.mem_iUnion.mpr ⟨(-Int.floor q.1, -Int.floor q.2), ?_⟩
    simp only [T, toR, unitSquare, Set.mem_preimage, Set.mem_prod, Set.mem_Ico,
      Prod.fst_add, Prod.snd_add, Int.cast_neg]
    exact ⟨⟨by linarith [Int.lt_floor_add_one q.1, Int.floor_le q.1],
      by linarith [Int.lt_floor_add_one q.1, Int.floor_le q.1]⟩,
      ⟨by linarith [Int.lt_floor_add_one q.2, Int.floor_le q.2],
      by linarith [Int.lt_floor_add_one q.2, Int.floor_le q.2]⟩⟩
  have hterm : ∀ m : ℤ × ℤ,
      ∫⁻ p in unitSquare, S.indicator (fun _ => (1 : ENNReal)) (p - toR m) =
        volume (S ∩ T m) := by
    intro m
    have hmp : MeasurePreserving (fun p : ℝ × ℝ => p - toR m) volume volume :=
      measurePreserving_sub_right volume (toR m)
    have hcomp : ∫⁻ p in unitSquare, S.indicator (fun _ => (1 : ENNReal)) (p - toR m) =
        volume (unitSquare ∩ (fun p => p - toR m) ⁻¹' S) := by
      have hm_pre : MeasurableSet ((fun q : ℝ × ℝ => q - toR m) ⁻¹' S) :=
        hS.preimage (measurable_sub_const (toR m))
      change ∫⁻ p in unitSquare, ((fun q => q - toR m) ⁻¹' S).indicator (fun _ => (1 : ENNReal)) p =
        volume (unitSquare ∩ (fun p => p - toR m) ⁻¹' S)
      rw [setLIntegral_indicator hm_pre, lintegral_one,
        Measure.restrict_apply_univ, Set.inter_comm]
    rw [hcomp]
    have hpre : (fun p : ℝ × ℝ => p - toR m) ⁻¹' (S ∩ T m) =
        unitSquare ∩ (fun p => p - toR m) ⁻¹' S := by
      ext p
      simp [T, Set.mem_inter_iff, and_comm]
    rw [← hpre, hmp.measure_preimage (hS.inter (hT_meas m)).nullMeasurableSet]
  simp_rw [hterm]
  rw [← measure_iUnion (fun m n h => (hT_disj h).mono Set.inter_subset_right Set.inter_subset_right)
    (fun m => hS.inter (hT_meas m)), ← Set.inter_iUnion, hT_univ, Set.inter_univ]

private lemma volume_disk (r : ℝ) (hr : 0 < r) :
    volume (disk r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  let e : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.finTwoArrow.symm).trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hpre : e ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r = disk r := by
    ext p
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, disk, Set.mem_ofPred_eq,
      e, MeasurableEquiv.coe_trans, Function.comp_apply]
    have hnorm : ‖(MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) (MeasurableEquiv.finTwoArrow.symm p)‖ ^ 2 =
        p.1 ^ 2 + p.2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    rw [← hnorm]
    constructor
    · intro h; exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    · intro h; exact lt_of_pow_lt_pow_left₀ 2 hr.le h
  rw [← hpre, he.measure_preimage measurableSet_ball.nullMeasurableSet,
    EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  norm_num [Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0), Real.Gamma_one, Real.sq_sqrt Real.pi_pos.le]
  rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (pow_nonneg hr.le 2), mul_comm]

private lemma rot_volume_preserving (v : ℝ × ℝ) (hv : v ≠ 0) :
    let d := √(v.1 ^ 2 + v.2 ^ 2)
    MeasurePreserving
      (fun p : ℝ × ℝ => (v.1 / d * p.1 - v.2 / d * p.2, v.2 / d * p.1 + v.1 / d * p.2))
      volume volume := by
  intro d
  have hne : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (Prod.ext h.1 h.2)
  have hsq_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    rcases hne with h | h <;> positivity
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hsq_pos
  let u : ℂ := ⟨v.1 / d, v.2 / d⟩
  have hu2 : ‖u‖ ^ 2 = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]
    have hd2 : d ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt (by positivity)
    change (v.1 / d) ^ 2 + (v.2 / d) ^ 2 = 1
    field_simp [hd_pos.ne']
    linarith [hd2]
  have hu : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
  have hu_ne : u ≠ 0 := by intro h; simp [h] at hu
  let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z => u * z
      invFun := fun z => u⁻¹ * z
      map_add' := fun _ _ => mul_add _ _ _
      map_smul' := fun r z => by simp only [RingHom.id_apply, Complex.real_smul]; ring
      left_inv := fun z => by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul]
      right_inv := fun z => by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
      norm_map' := fun z => by simp [hu] }
  have hmpC : MeasurePreserving rot volume volume := rot.measurePreserving
  have hmp : MeasurePreserving
      (fun p : ℝ × ℝ => Complex.measurableEquivRealProd (rot (Complex.measurableEquivRealProd.symm p)))
      volume volume :=
    (Complex.volume_preserving_equiv_real_prod.comp hmpC).comp
      Complex.volume_preserving_equiv_real_prod.symm
  convert hmp using 1
  ext p
  · simp [rot, u, Complex.measurableEquivRealProd]
  · simp [rot, u, Complex.measurableEquivRealProd]; ring

private lemma integral_sqrt_sub_sq {a r : ℝ} (ha : 0 ≤ a) (har : a ≤ r) (hr : 0 < r) :
    ∫ x in a..r, √(r ^ 2 - x ^ 2) =
      (r ^ 2 / 2) * Real.arccos (a / r) - (a / 2) * √(r ^ 2 - a ^ 2) := by
  let f : ℝ → ℝ := fun u => (u * √(1 - u ^ 2) - Real.arccos u) / 2
  have hcont : ContinuousOn f (Set.Icc (a / r) 1) := by fun_prop
  have hderiv : ∀ u ∈ Set.Ioo (a / r) 1, HasDerivAt f (√(1 - u ^ 2)) u := by
    intro u hu
    have hu0 : 0 < u := lt_of_le_of_lt (div_nonneg ha hr.le) hu.1
    have hu1 : u < 1 := hu.2
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
    have hd_sq : HasDerivAt (fun x => √(1 - x ^ 2)) ((-2 * u) / (2 * √(1 - u ^ 2))) u := by
      have hinner : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * u) u := by
        simpa using (hasDerivAt_const u 1).fun_sub ((hasDerivAt_id u).fun_pow 2)
      exact hinner.sqrt h1u2.ne'
    have hd1 : HasDerivAt (fun x => x * √(1 - x ^ 2))
        (1 * √(1 - u ^ 2) + u * ((-2 * u) / (2 * √(1 - u ^ 2)))) u :=
      (hasDerivAt_id u).fun_mul hd_sq
    have hd2 : HasDerivAt Real.arccos (-(1 / √(1 - u ^ 2))) u :=
      Real.hasDerivAt_arccos (by linarith) hu1.ne
    have hcomb := (hd1.fun_sub hd2).div_const 2
    refine hcomb.congr_deriv ?_
    have hsq : √(1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u2.le
    have hne : √(1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1u2).ne'
    have hne2 : 2 * √(1 - u ^ 2) ≠ 0 := by positivity
    rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
    field_simp [hne, hne2]
    nlinarith [hsq]
  have hint : IntervalIntegrable (fun u => √(1 - u ^ 2)) volume (a / r) 1 :=
    (by fun_prop : Continuous (fun u => √(1 - u ^ 2))).intervalIntegrable _ _
  have hI : ∫ u in (a / r)..1, √(1 - u ^ 2) = f 1 - f (a / r) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ((div_le_one hr).mpr har) hcont hderiv hint
  have hsub : ∫ x in a..r, √(r ^ 2 - x ^ 2) = r ^ 2 * ∫ u in (a / r)..1, √(1 - u ^ 2) := by
    have hmul := intervalIntegral.integral_comp_mul_left (fun x => √(r ^ 2 - x ^ 2)) hr.ne'
      (a := a / r) (b := 1)
    have hleft : (fun u => √(r ^ 2 - (r * u) ^ 2)) = fun u => r * √(1 - u ^ 2) := by
      ext u
      have : r ^ 2 - (r * u) ^ 2 = r ^ 2 * (1 - u ^ 2) := by ring
      rw [this, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    rw [hleft, intervalIntegral.integral_const_mul, mul_div_cancel₀ a hr.ne', mul_one,
      smul_eq_mul] at hmul
    calc ∫ x in a..r, √(r ^ 2 - x ^ 2)
        = r * (r⁻¹ * ∫ x in a..r, √(r ^ 2 - x ^ 2)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
      _ = r * (r * ∫ x in (a / r)..1, √(1 - x ^ 2)) := by rw [← hmul]
      _ = r ^ 2 * ∫ u in (a / r)..1, √(1 - u ^ 2) := by ring
  rw [hsub, hI]
  simp only [f, Real.arccos_one]
  have h1 : (1 : ℝ) * √(1 - 1 ^ 2) - 0 = 0 := by norm_num
  rw [h1, zero_div, zero_sub]
  have hsq : √(1 - (a / r) ^ 2) = √(r ^ 2 - a ^ 2) / r := by
    have : 1 - (a / r) ^ 2 = (r ^ 2 - a ^ 2) / r ^ 2 := by field_simp [hr.ne']
    rw [this, Real.sqrt_div (by nlinarith), Real.sqrt_sq hr.le]
  rw [hsq]
  field_simp [hr.ne']
  ring

private lemma volume_disk_inter (r : ℝ) (hr : 0 < r) (v : ℝ × ℝ) :
    (volume (disk r ∩ (fun p => p - v) ⁻¹' disk r)).toReal =
      lensArea r √(v.1 ^ 2 + v.2 ^ 2) := by
  let d := √(v.1 ^ 2 + v.2 ^ 2)
  change (volume (disk r ∩ (fun p => p - v) ⁻¹' disk r)).toReal = lensArea r d
  by_cases hd0 : d = 0
  · have hv0 : v = 0 := by
      have hsq : v.1 ^ 2 + v.2 ^ 2 = 0 := by
        have := congrArg (· ^ 2) hd0
        rwa [Real.sq_sqrt (by positivity), zero_pow two_ne_zero] at this
      have hv1 : v.1 ^ 2 = 0 := by linarith [sq_nonneg v.1, sq_nonneg v.2]
      have hv2 : v.2 ^ 2 = 0 := by linarith [sq_nonneg v.1, sq_nonneg v.2]
      exact Prod.ext (sq_eq_zero_iff.mp hv1) (sq_eq_zero_iff.mp hv2)
    rw [hv0, hd0]
    simp only [sub_zero]
    have hself : disk r ∩ (fun p : ℝ × ℝ => p) ⁻¹' disk r = disk r := Set.inter_self _
    rw [hself, volume_disk r hr, ENNReal.toReal_ofReal (by positivity)]
    simp only [lensArea, if_pos (by positivity : (0 : ℝ) < 2 * r), zero_div, Real.arccos_zero,
      zero_mul, sub_zero]
    ring
  have hd_pos : 0 < d := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hd0)
  have hv0 : v ≠ 0 := by
    intro h; simp [d, h] at hd0
  by_cases hdr : 2 * r ≤ d
  · have hemp : disk r ∩ (fun p => p - v) ⁻¹' disk r = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [Set.mem_inter_iff, Set.mem_preimage, disk, Set.mem_ofPred_eq,
        Prod.fst_sub, Prod.snd_sub] at hp
      have h1 : √(p.1 ^ 2 + p.2 ^ 2) < r := by
        rw [Real.sqrt_lt' hr]; exact hp.1
      have h2 : √((p.1 - v.1) ^ 2 + (p.2 - v.2) ^ 2) < r := by
        rw [Real.sqrt_lt' hr]; exact hp.2
      have htri : d ≤ √(p.1 ^ 2 + p.2 ^ 2) + √((p.1 - v.1) ^ 2 + (p.2 - v.2) ^ 2) := by
        have hdot : -(p.1 * (p.1 - v.1) + p.2 * (p.2 - v.2)) ≤
            √(p.1 ^ 2 + p.2 ^ 2) * √((p.1 - v.1) ^ 2 + (p.2 - v.2) ^ 2) := by
          rw [← Real.sqrt_mul (by positivity)]
          refine Real.le_sqrt_of_sq_le ?_
          nlinarith [sq_nonneg (p.1 * (p.2 - v.2) - p.2 * (p.1 - v.1))]
        have hid : v.1 ^ 2 + v.2 ^ 2 =
            p.1 ^ 2 + p.2 ^ 2 + ((p.1 - v.1) ^ 2 + (p.2 - v.2) ^ 2) -
              2 * (p.1 * (p.1 - v.1) + p.2 * (p.2 - v.2)) := by ring
        have hsq : d ^ 2 ≤ (√(p.1 ^ 2 + p.2 ^ 2) + √((p.1 - v.1) ^ 2 + (p.2 - v.2) ^ 2)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), hid, add_sq, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity)]
          linarith
        exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
      linarith
    rw [hemp, measure_empty, ENNReal.toReal_zero, lensArea, if_neg (not_lt.mpr hdr)]
  push Not at hdr
  have hrot := rot_volume_preserving v hv0
  let R : ℝ × ℝ → ℝ × ℝ := fun p =>
    (v.1 / d * p.1 - v.2 / d * p.2, v.2 / d * p.1 + v.1 / d * p.2)
  let Sd : Set (ℝ × ℝ) := disk r ∩ (fun p => p - (d, 0)) ⁻¹' disk r
  have hSd_meas : MeasurableSet Sd :=
    (measurableSet_disk r).inter ((measurableSet_disk r).preimage (measurable_id.sub measurable_const))
  have hpre : R ⁻¹' (disk r ∩ (fun p => p - v) ⁻¹' disk r) = Sd := by
    have hd2 : d ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt (by positivity)
    ext p
    simp only [Set.mem_preimage, Set.mem_inter_iff, disk, Set.mem_ofPred_eq, Sd, R,
      Prod.fst_sub, Prod.snd_sub, sub_zero]
    have he1 : (v.1 / d * p.1 - v.2 / d * p.2) ^ 2 + (v.2 / d * p.1 + v.1 / d * p.2) ^ 2 =
        p.1 ^ 2 + p.2 ^ 2 := by
      field_simp [hd_pos.ne']
      nlinarith [hd2]
    have he2 : (v.1 / d * p.1 - v.2 / d * p.2 - v.1) ^ 2 +
        (v.2 / d * p.1 + v.1 / d * p.2 - v.2) ^ 2 = (p.1 - d) ^ 2 + p.2 ^ 2 := by
      field_simp [hd_pos.ne']
      nlinarith [hd2]
    rw [he1, he2]
  have hvol_rot : volume (disk r ∩ (fun p => p - v) ⁻¹' disk r) = volume Sd := by
    rw [← hpre]
    exact (hrot.measure_preimage
      (((measurableSet_disk r).inter
        ((measurableSet_disk r).preimage (measurable_id.sub measurable_const))).nullMeasurableSet)).symm
  rw [hvol_rot]
  have hprod : volume Sd = ∫⁻ x : ℝ, volume {y : ℝ | (x, y) ∈ Sd} := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hSd_meas]
    rfl
  have hslice : ∀ x : ℝ, volume {y : ℝ | (x, y) ∈ Sd} =
      if x ∈ Set.Ioo (d - r) (d / 2) then ENNReal.ofReal (2 * √(r ^ 2 - (x - d) ^ 2))
      else if x ∈ Set.Ico (d / 2) r then ENNReal.ofReal (2 * √(r ^ 2 - x ^ 2))
      else 0 := by
    intro x
    have hset : {y : ℝ | (x, y) ∈ Sd} =
        if x < d / 2 then {y : ℝ | y ^ 2 < r ^ 2 - (x - d) ^ 2}
        else {y : ℝ | y ^ 2 < r ^ 2 - x ^ 2} := by
      ext y
      simp only [Sd, Set.mem_inter_iff, Set.mem_preimage, disk, Set.mem_ofPred_eq,
        Prod.fst_sub, Prod.snd_sub, sub_zero]
      split_ifs with hx
      · constructor
        · intro h; simp only [Set.mem_ofPred_eq]; linarith [h.2]
        · intro h
          simp only [Set.mem_ofPred_eq] at h
          have hxle : x ^ 2 ≤ (x - d) ^ 2 := by nlinarith
          exact ⟨by linarith, by linarith⟩
      · constructor
        · intro h; simp only [Set.mem_ofPred_eq]; linarith [h.1]
        · intro h
          simp only [Set.mem_ofPred_eq] at h
          have hxle : (x - d) ^ 2 ≤ x ^ 2 := by nlinarith [not_lt.mp hx]
          exact ⟨by linarith, by linarith⟩
    rw [hset]
    have hball1 : ∀ c : ℝ, volume {y : ℝ | y ^ 2 < c} =
        if 0 < c then ENNReal.ofReal (2 * √c) else 0 := by
      intro c
      split_ifs with hc
      · have hIoo : {y : ℝ | y ^ 2 < c} = Set.Ioo (-√c) √c := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
          have hsqrt : |√c| = √c := abs_of_nonneg (Real.sqrt_nonneg c)
          rw [← abs_lt, ← hsqrt, ← sq_lt_sq, Real.sq_sqrt hc.le]
        rw [hIoo, Real.volume_Ioo]
        congr 1; ring
      · have hemp : {y : ℝ | y ^ 2 < c} = ∅ := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          linarith [sq_nonneg y, not_lt.mp hc]
        rw [hemp, measure_empty]
    by_cases hx1 : x < d / 2
    · rw [if_pos hx1, hball1]
      have hx3 : x ∉ Set.Ico (d / 2) r := fun h => absurd h.1 (not_le.mpr hx1)
      rw [if_neg hx3]
      by_cases hx2 : x ∈ Set.Ioo (d - r) (d / 2)
      · rw [if_pos hx2, if_pos (by nlinarith [hx2.1, hx2.2, hdr])]
      · rw [if_neg hx2, if_neg (by
          simp only [Set.mem_Ioo, not_and_or, not_lt] at hx2
          rcases hx2 with h | h
          · nlinarith
          · exact absurd hx1 (not_lt.mpr h))]
    · rw [if_neg hx1, hball1]
      have hx2 : x ∉ Set.Ioo (d - r) (d / 2) := fun h => hx1 h.2
      rw [if_neg hx2]
      by_cases hx3 : x ∈ Set.Ico (d / 2) r
      · rw [if_pos hx3, if_pos (by nlinarith [hx3.1, hx3.2, hd_pos])]
      · rw [if_neg hx3, if_neg (by
          simp only [Set.mem_Ico, not_and_or, not_lt, not_le] at hx3
          rcases hx3 with h | h
          · exact absurd h (not_lt.mpr (not_lt.mp hx1))
          · nlinarith [not_lt.mp hx1])]
  rw [hprod]
  simp_rw [hslice]
  have hs1 : ∫⁻ x : ℝ, (if x ∈ Set.Ioo (d - r) (d / 2) then ENNReal.ofReal (2 * √(r ^ 2 - (x - d) ^ 2))
      else if x ∈ Set.Ico (d / 2) r then ENNReal.ofReal (2 * √(r ^ 2 - x ^ 2)) else 0) =
      (∫⁻ x in Set.Ioo (d - r) (d / 2), ENNReal.ofReal (2 * √(r ^ 2 - (x - d) ^ 2))) +
      (∫⁻ x in Set.Ico (d / 2) r, ENNReal.ofReal (2 * √(r ^ 2 - x ^ 2))) := by
    have hsplit : ∀ x : ℝ, (if x ∈ Set.Ioo (d - r) (d / 2) then ENNReal.ofReal (2 * √(r ^ 2 - (x - d) ^ 2))
        else if x ∈ Set.Ico (d / 2) r then ENNReal.ofReal (2 * √(r ^ 2 - x ^ 2)) else 0) =
        (Set.Ioo (d - r) (d / 2)).indicator (fun x => ENNReal.ofReal (2 * √(r ^ 2 - (x - d) ^ 2))) x +
        (Set.Ico (d / 2) r).indicator (fun x => ENNReal.ofReal (2 * √(r ^ 2 - x ^ 2))) x := by
      intro x
      simp only [Set.indicator_apply]
      by_cases h1 : x ∈ Set.Ioo (d - r) (d / 2)
      · have h2 : x ∉ Set.Ico (d / 2) r := fun h => absurd h1.2 (not_lt.mpr h.1)
        simp [h1, h2]
      · by_cases h2 : x ∈ Set.Ico (d / 2) r <;> simp [h1, h2]
    have hm_ind : Measurable ((Set.Ioo (d - r) (d / 2)).indicator
        (fun x => ENNReal.ofReal (2 * √(r ^ 2 - (x - d) ^ 2)))) :=
      (ENNReal.continuous_ofReal.measurable.comp
        (by fun_prop : Continuous (fun x => 2 * √(r ^ 2 - (x - d) ^ 2))).measurable).indicator measurableSet_Ioo
    simp_rw [hsplit]
    rw [lintegral_add_left hm_ind,
      lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ico]
  rw [hs1]
  have hsym : ∫⁻ x in Set.Ioo (d - r) (d / 2), ENNReal.ofReal (2 * √(r ^ 2 - (x - d) ^ 2)) =
      ∫⁻ x in Set.Ico (d / 2) r, ENNReal.ofReal (2 * √(r ^ 2 - x ^ 2)) := by
    have hmp : MeasurePreserving (fun x : ℝ => d - x) volume volume :=
      Measure.measurePreserving_sub_left volume d
    have hm_ind : Measurable ((Set.Ioo (d - r) (d / 2)).indicator
        (fun x => ENNReal.ofReal (2 * √(r ^ 2 - (x - d) ^ 2)))) :=
      (ENNReal.continuous_ofReal.measurable.comp
        (by fun_prop : Continuous (fun x => 2 * √(r ^ 2 - (x - d) ^ 2))).measurable).indicator measurableSet_Ioo
    rw [← lintegral_indicator measurableSet_Ioo]
    rw [← hmp.lintegral_comp hm_ind]
    have hcongr : (fun a => (Set.Ioo (d - r) (d / 2)).indicator
        (fun x => ENNReal.ofReal (2 * √(r ^ 2 - (x - d) ^ 2))) (d - a)) =
        (Set.Ioo (d / 2) r).indicator (fun a => ENNReal.ofReal (2 * √(r ^ 2 - a ^ 2))) := by
      ext a
      simp only [Set.indicator_apply]
      have ha : d - a ∈ Set.Ioo (d - r) (d / 2) ↔ a ∈ Set.Ioo (d / 2) r := by
        simp only [Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
      by_cases h1 : d - a ∈ Set.Ioo (d - r) (d / 2)
      · have h2 : a ∈ Set.Ioo (d / 2) r := ha.mp h1
        simp only [if_pos h1, if_pos h2]
        congr 2; ring
      · have h2 : a ∉ Set.Ioo (d / 2) r := fun h => h1 (ha.mpr h)
        simp only [if_neg h1, if_neg h2]
    rw [hcongr, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_congr_set Ioo_ae_eq_Ico]
  rw [hsym, ← two_mul, Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have hIoc : ∫⁻ x in Set.Ioc (d / 2) r, ENNReal.ofReal (2 * √(r ^ 2 - x ^ 2)) =
      ENNReal.ofReal (∫ x in (d / 2)..r, 2 * √(r ^ 2 - x ^ 2)) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    symm
    refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun x => by positivity)
    exact ((by fun_prop : Continuous (fun x : ℝ => 2 * √(r ^ 2 - x ^ 2))).continuousOn).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [hIoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.toReal_ofReal (by
      have hpos : 0 ≤ ∫ x in (d / 2)..r, 2 * √(r ^ 2 - x ^ 2) :=
        intervalIntegral.integral_nonneg (by linarith : d / 2 ≤ r)
          (fun x _ => by positivity : ∀ x ∈ Set.Icc (d / 2) r, 0 ≤ 2 * √(r ^ 2 - x ^ 2))
      positivity)]
  rw [intervalIntegral.integral_const_mul, integral_sqrt_sub_sq (by linarith) (by linarith) hr]
  simp only [lensArea, if_pos hdr]
  have hsq : √(r ^ 2 - (d / 2) ^ 2) = √(4 * r ^ 2 - d ^ 2) / 2 := by
    have : r ^ 2 - (d / 2) ^ 2 = (4 * r ^ 2 - d ^ 2) / 4 := by ring
    have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this, Real.sqrt_div (by nlinarith), h4]
  rw [hsq]
  have hdiv : (d / 2) / r = d / (2 * r) := by ring
  rw [hdiv]
  ring

end OMA.P_mo_71945

open OMA.S_mo_71945 OMA.P_mo_71945

theorem OMA.solution : type_of% @OMA.S_mo_71945.main := by
  intro r hr
  dsimp only
  let μ : Measure (ℝ × ℝ) := volume.restrict unitSquare
  let N : ℝ × ℝ → ℝ := fun p => (latticeCount r p : ℝ)
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_unitSquare
  have hN_meas : Measurable N := measurable_latticeCount r
  have hN_bound : ∀ p, ‖N p‖ ≤ ((2 * Nat.ceil r + 3 : ℕ) : ℝ) ^ 2 := fun p => by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact latticeCount_bound r hr p
  have hN_memLp : MemLp N 2 μ := MemLp.of_bound hN_meas.aestronglyMeasurable _ (ae_of_all _ hN_bound)
  have hN_lint : ∫⁻ p, (latticeCount r p : ENNReal) ∂μ = ENNReal.ofReal (Real.pi * r ^ 2) := by
    simp_rw [latticeCount_eq_tsum]
    rw [lintegral_tsum (f := fun m p => (disk r).indicator (fun _ => (1 : ENNReal)) (p - toR m))
      (fun m => ((measurable_const.indicator (measurableSet_disk r)).comp
        (measurable_id.sub measurable_const)).aemeasurable)]
    exact (lintegral_tiling (measurableSet_disk r)).trans (volume_disk r hr)
  have hN_int : ∫ p, N p ∂μ = Real.pi * r ^ 2 := by
    have hnn : 0 ≤ᵐ[μ] N := ae_of_all μ fun p => Nat.cast_nonneg _
    rw [integral_eq_lintegral_of_nonneg_ae hnn hN_meas.aestronglyMeasurable]
    have hcoe : (fun p => ENNReal.ofReal (N p)) = fun p => (latticeCount r p : ENNReal) := by
      ext p; simp [N]
    rw [hcoe, hN_lint, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨hN_int, ?_⟩
  rw [variance_eq_sub hN_memLp, hN_int]
  have hN2_lint : ∫⁻ p, ENNReal.ofReal ((N ^ 2) p) ∂μ =
      ∑' k : ℤ × ℤ, volume (disk r ∩ (fun q => q - toR k) ⁻¹' disk r) := by
    have hcoe2 : (fun p => ENNReal.ofReal ((N ^ 2) p)) =
        fun p => ∑' k : ℤ × ℤ, ∑' m₁ : ℤ × ℤ,
          (disk r ∩ (fun q => q - toR k) ⁻¹' disk r).indicator (fun _ => (1 : ENNReal)) (p - toR m₁) := by
      ext p
      have hsq_eq : ENNReal.ofReal ((N ^ 2) p) =
          (latticeCount r p : ENNReal) * (latticeCount r p : ENNReal) := by
        simp [N, sq]
      rw [hsq_eq, latticeCount_eq_tsum, ← ENNReal.tsum_mul_right]
      have hmul : (∑' m₁ : ℤ × ℤ,
          (disk r).indicator (fun _ => (1 : ENNReal)) (p - toR m₁) *
            ∑' m₂ : ℤ × ℤ, (disk r).indicator (fun _ => (1 : ENNReal)) (p - toR m₂)) =
          ∑' m₁ : ℤ × ℤ, ∑' m₂ : ℤ × ℤ,
            (disk r).indicator (fun _ => (1 : ENNReal)) (p - toR m₁) *
              (disk r).indicator (fun _ => (1 : ENNReal)) (p - toR m₂) :=
        tsum_congr fun m₁ => ENNReal.tsum_mul_left.symm
      rw [hmul]
      let e : (ℤ × ℤ) × (ℤ × ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) :=
        { toFun := fun ⟨k, m₁⟩ => ⟨m₁, m₁ + k⟩
          invFun := fun ⟨m₁, m₂⟩ => ⟨m₂ - m₁, m₁⟩
          left_inv := fun ⟨k, m₁⟩ => by ext <;> simp
          right_inv := fun ⟨m₁, m₂⟩ => by ext <;> simp }
      have hprod_eq : (∑' m₁ : ℤ × ℤ, ∑' m₂ : ℤ × ℤ,
            (disk r).indicator (fun _ => (1 : ENNReal)) (p - toR m₁) *
              (disk r).indicator (fun _ => (1 : ENNReal)) (p - toR m₂)) =
          ∑' m : (ℤ × ℤ) × (ℤ × ℤ),
            (disk r).indicator (fun _ => (1 : ENNReal)) (p - toR m.1) *
              (disk r).indicator (fun _ => (1 : ENNReal)) (p - toR m.2) :=
        (ENNReal.tsum_prod' (f := fun m : (ℤ × ℤ) × (ℤ × ℤ) =>
          (disk r).indicator (fun _ => (1 : ENNReal)) (p - toR m.1) *
            (disk r).indicator (fun _ => (1 : ENNReal)) (p - toR m.2))).symm
      rw [hprod_eq, ← Equiv.tsum_eq e, ENNReal.tsum_prod']
      refine tsum_congr fun k => tsum_congr fun m₁ => ?_
      simp only [e, Equiv.coe_fn_mk, toR, Set.indicator_apply, disk, Set.mem_ofPred_eq,
        Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Int.cast_add]
      by_cases h1 : (p.1 - (m₁.1 : ℝ)) ^ 2 + (p.2 - (m₁.2 : ℝ)) ^ 2 < r ^ 2 <;>
        by_cases h2 : (p.1 - (m₁.1 : ℝ) - (k.1 : ℝ)) ^ 2 + (p.2 - (m₁.2 : ℝ) - (k.2 : ℝ)) ^ 2 < r ^ 2
      · have h2' : (p.1 - ((m₁.1 : ℝ) + (k.1 : ℝ))) ^ 2 + (p.2 - ((m₁.2 : ℝ) + (k.2 : ℝ))) ^ 2 < r ^ 2 := by
          linarith
        simp [h1, h2, h2']
      · have h2' : ¬ ((p.1 - ((m₁.1 : ℝ) + (k.1 : ℝ))) ^ 2 + (p.2 - ((m₁.2 : ℝ) + (k.2 : ℝ))) ^ 2 < r ^ 2) := by
          intro h; apply h2; linarith
        simp [h1, h2, h2']
      · have h2' : (p.1 - ((m₁.1 : ℝ) + (k.1 : ℝ))) ^ 2 + (p.2 - ((m₁.2 : ℝ) + (k.2 : ℝ))) ^ 2 < r ^ 2 := by
          linarith
        simp [h1, h2, h2']
      · have h2' : ¬ ((p.1 - ((m₁.1 : ℝ) + (k.1 : ℝ))) ^ 2 + (p.2 - ((m₁.2 : ℝ) + (k.2 : ℝ))) ^ 2 < r ^ 2) := by
          intro h; apply h2; linarith
        simp [h1, h2, h2']
    rw [hcoe2]
    have hmeas_term : ∀ k m₁ : ℤ × ℤ, AEMeasurable
        (fun p => (disk r ∩ (fun q => q - toR k) ⁻¹' disk r).indicator (fun _ => (1 : ENNReal)) (p - toR m₁)) μ :=
      fun k m₁ => ((measurable_const.indicator
        ((measurableSet_disk r).inter ((measurableSet_disk r).preimage (measurable_id.sub measurable_const)))).comp
        (measurable_id.sub measurable_const)).aemeasurable
    rw [lintegral_tsum (f := fun k p => ∑' m₁ : ℤ × ℤ,
        (disk r ∩ (fun q => q - toR k) ⁻¹' disk r).indicator (fun _ => (1 : ENNReal)) (p - toR m₁))
      (fun k => AEMeasurable.tsum (hmeas_term k))]
    refine tsum_congr fun k => ?_
    rw [lintegral_tsum (f := fun m₁ p =>
        (disk r ∩ (fun q => q - toR k) ⁻¹' disk r).indicator (fun _ => (1 : ENNReal)) (p - toR m₁))
      (hmeas_term k)]
    exact lintegral_tiling
      ((measurableSet_disk r).inter ((measurableSet_disk r).preimage (measurable_id.sub measurable_const)))
  have hN2_int : ∫ p, (N ^ 2) p ∂μ =
      ∑' k : ℤ × ℤ, lensArea r √((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
    have hnn : 0 ≤ᵐ[μ] (N ^ 2) := ae_of_all μ fun p => sq_nonneg _
    rw [integral_eq_lintegral_of_nonneg_ae hnn (hN_meas.pow_const 2).aestronglyMeasurable, hN2_lint]
    let B : ℤ := Int.ceil (2 * r)
    let S : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
    have hzero : ∀ k : ℤ × ℤ, k ∉ S →
        volume (disk r ∩ (fun q => q - toR k) ⁻¹' disk r) = 0 := by
      intro k hk
      have hge : 2 * r ≤ √((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
        have hk' : B < |k.1| ∨ B < |k.2| := by
          simp only [S, Finset.mem_product, Finset.mem_Icc, not_and_or, not_le] at hk
          rcases hk with (h | h) | (h | h)
          · left; exact lt_of_lt_of_le (by linarith) (neg_le_abs k.1)
          · left; exact lt_of_lt_of_le h (le_abs_self k.1)
          · right; exact lt_of_lt_of_le (by linarith) (neg_le_abs k.2)
          · right; exact lt_of_lt_of_le h (le_abs_self k.2)
        have hB : 2 * r ≤ B := Int.le_ceil _
        rcases hk' with h | h
        · have h1 : (2 * r : ℝ) < |(k.1 : ℝ)| := lt_of_le_of_lt hB (by exact_mod_cast h)
          have : (2 * r) ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
            nlinarith [sq_abs (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
          exact Real.le_sqrt_of_sq_le this
        · have h2 : (2 * r : ℝ) < |(k.2 : ℝ)| := lt_of_le_of_lt hB (by exact_mod_cast h)
          have : (2 * r) ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
            nlinarith [sq_abs (k.2 : ℝ), sq_nonneg (k.1 : ℝ)]
          exact Real.le_sqrt_of_sq_le this
      have htoReal := volume_disk_inter r hr (toR k)
      have hlens : lensArea r √((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) = 0 := by
        rw [lensArea, if_neg (not_lt.mpr hge)]
      have hne_top : volume (disk r ∩ (fun q => q - toR k) ⁻¹' disk r) ≠ ⊤ := by
        refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_left)
        rw [volume_disk r hr]; exact ENNReal.ofReal_ne_top
      dsimp only [toR] at htoReal hne_top
      rw [hlens, ENNReal.toReal_eq_zero_iff, or_iff_left hne_top] at htoReal
      exact htoReal
    have hzeroR : ∀ k : ℤ × ℤ, k ∉ S →
        lensArea r √((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) = 0 := by
      intro k hk
      have := hzero k hk
      have htoReal := volume_disk_inter r hr (toR k)
      dsimp only [toR] at this htoReal
      rw [this, ENNReal.toReal_zero] at htoReal
      exact htoReal.symm
    rw [tsum_eq_sum hzero, tsum_eq_sum hzeroR, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun k _ => volume_disk_inter r hr (toR k)
    · intro k _
      refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_left)
      rw [volume_disk r hr]; exact ENNReal.ofReal_ne_top
  rw [hN2_int]
