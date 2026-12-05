import OMAStatements.S_mo_254059
import Mathlib

/-!
Proof of OMA.S_mo_254059.main:
Let `E = EuclideanSpace ℝ (Fin n)` with Lebesgue measure `μ = volume`.
Using `μ.measurePreserving_homeomorphUnitSphereProd`, removing `{0}` (a null set) reduces
`μ {x | |F x| ≤ 1}` to the product measure `(μ.toSphere.prod (volumeIoiPow (n - 1)))` of
`{(θ, r) | r ^ d * |F θ| ≤ 1}` by homogeneity of `F`.
Each fiber in `(0, ∞)` has `volumeIoiPow (n - 1)` measure `(ENNReal.ofReal |F θ|) ^ (-n/d) / n`
(equal to `⊤` when `F θ = 0`), so Tonelli's theorem gives
`μ {x | |F x| ≤ 1} = (n : ℝ≥0∞)⁻¹ * ∫⁻ θ, (ENNReal.ofReal |F θ|) ^ (-n/d) ∂μ.toSphere`,
which is `< ⊤` iff the sphere integral is `< ⊤`.
-/

namespace OMA.P_mo_254059

open MeasureTheory Set
open scoped ENNReal

section Helpers

private lemma eval_smul_homogeneous {n d : ℕ} (F : MvPolynomial (Fin n) ℝ)
    (hF : F.IsHomogeneous d) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (fun i => (r • x) i) F =
      r ^ d * MvPolynomial.eval (fun i => x i) F := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_ne : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hdeg : Finsupp.weight (1 : Fin n → ℕ) m = d := hF hm_ne
  have hwt : ∑ i : Fin n, m i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
  have hprod : ∏ i : Fin n, ((r • x) i) ^ m i =
      r ^ d * ∏ i : Fin n, (x i) ^ m i := by
    have hpt : ∏ i : Fin n, ((r • x) i) ^ m i =
        ∏ i : Fin n, (r ^ m i * (x i) ^ m i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [PiLp.smul_apply, smul_eq_mul, mul_pow]
    rw [hpt, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hwt]
  rw [hprod]
  ring

private lemma continuous_eval_euclideanSpace {n : ℕ} (F : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => MvPolynomial.eval (fun i => x i) F) := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) => MvPolynomial.eval (fun i => x i) F) =
      fun x => ∑ m ∈ F.support, F.coeff m * ∏ i : Fin n, (x i) ^ m i := by
    ext x
    exact MvPolynomial.eval_eq' (fun i => x i) F
  rw [hfun]
  refine continuous_finsetSum _ fun m _ => Continuous.mul continuous_const ?_
  refine continuous_finsetProd _ fun i _ => ?_
  exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).pow (m i)

private lemma volumeIoiPow_univ_eq_top {n : ℕ} (hn : 0 < n) :
    Measure.volumeIoiPow (n - 1) Set.univ = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun C => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt ((C : ℝ) * (n : ℝ))
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ (C : ℝ) * (n : ℝ) := by positivity
    linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hkpos)
  have hle : Measure.volumeIoiPow (n - 1) (Iio ⟨(k : ℝ), hkpos⟩) ≤
      Measure.volumeIoiPow (n - 1) Set.univ := measure_mono (subset_univ _)
  rw [Measure.volumeIoiPow_apply_Iio] at hle
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hsub] at hle
  have hpow : (k : ℝ) ≤ (k : ℝ) ^ n := le_self_pow₀ hk1 hn.ne'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hC_le : (C : ℝ) ≤ (k : ℝ) ^ n / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    linarith
  have hof : (C : ℝ≥0∞) ≤ ENNReal.ofReal ((k : ℝ) ^ n / (n : ℝ)) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hC_le
  exact le_trans hof (by simpa [Nat.cast_sub hn] using hle)

private lemma volumeIoiPow_singleton {m : ℕ} (a : Ioi (0 : ℝ)) :
    Measure.volumeIoiPow m ({a} : Set (Ioi (0 : ℝ))) = 0 := by
  rw [Measure.volumeIoiPow, withDensity_apply _ (measurableSet_singleton a)]
  have hzero : (Measure.comap (Subtype.val : Ioi (0 : ℝ) → ℝ) volume) ({a} : Set (Ioi (0 : ℝ))) = 0 := by
    rw [comap_subtype_coe_apply measurableSet_Ioi, image_singleton, Real.volume_singleton]
  exact setLIntegral_measure_zero _ _ hzero

private lemma volumeIoiPow_apply_Iic {n : ℕ} (hn : 0 < n) (a : Ioi (0 : ℝ)) :
    Measure.volumeIoiPow (n - 1) (Iic a) = ENNReal.ofReal (a.1 ^ n / (n : ℝ)) := by
  have hdiff : Iic a \ ({a} : Set (Ioi (0 : ℝ))) = Iio a := Set.Iic_sdiff_right
  rw [← measure_sdiff_null (volumeIoiPow_singleton a), hdiff, Measure.volumeIoiPow_apply_Iio]
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hsub]
  simp only [Nat.cast_sub hn, Nat.cast_one]
  ring_nf

private lemma fiber_measure_eq {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (c : ℝ) (hc : 0 ≤ c) :
    Measure.volumeIoiPow (n - 1) {r : Ioi (0 : ℝ) | r.1 ^ d * c ≤ 1} =
      (n : ℝ≥0∞)⁻¹ * ENNReal.rpow (ENNReal.ofReal c) (-(n : ℝ) / (d : ℝ)) := by
  simp_rw [ENNReal.rpow_eq_pow]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hneg : -(n : ℝ) / (d : ℝ) < 0 := by
    rw [neg_div, neg_lt_zero]
    exact div_pos hn_pos hd_pos
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hset : {r : Ioi (0 : ℝ) | r.1 ^ d * 0 ≤ 1} = Set.univ := by
      ext r
      simp
    rw [hset, volumeIoiPow_univ_eq_top hn, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg hneg]
    have hinv_ne : (n : ℝ≥0∞)⁻¹ ≠ 0 := by simp [ENNReal.natCast_ne_top n]
    rw [ENNReal.mul_top hinv_ne]
  · set a : ℝ := c ^ (-(1 : ℝ) / (d : ℝ))
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hc_pos _
    have had : a ^ (d : ℝ) = c⁻¹ := by
      dsimp [a]
      rw [← Real.rpow_mul hc_pos.le, neg_div, one_div, neg_mul, inv_mul_cancel₀ hd_pos.ne',
        Real.rpow_neg_one]
    have hset : {r : Ioi (0 : ℝ) | r.1 ^ d * c ≤ 1} = Iic ⟨a, mem_Ioi.2 ha_pos⟩ := by
      ext r
      simp only [mem_ofPred_eq, mem_Iic]
      have hr : 0 < r.1 := r.2
      rw [← le_div_iff₀ hc_pos, one_div, ← had, ← Real.rpow_natCast r.1 d,
        Real.rpow_le_rpow_iff hr.le ha_pos.le hd_pos]
      exact Iff.rfl
    rw [hset, volumeIoiPow_apply_Iic hn ⟨a, mem_Ioi.2 ha_pos⟩]
    have han : a ^ n = c ^ (-(n : ℝ) / (d : ℝ)) := by
      dsimp [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le]
      congr 1
      ring
    rw [han, ENNReal.ofReal_div_of_pos hn_pos, div_eq_mul_inv, mul_comm,
      ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hc_pos]

end Helpers

theorem main_proof :
    ∀ (n d : ℕ) (F : MvPolynomial (Fin n) ℝ),
      0 < n → 2 ≤ d → F.IsHomogeneous d →
      let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
      μ {x | |MvPolynomial.eval (fun i => x i) F| ≤ 1} < ⊤ ↔
        (∫⁻ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            ENNReal.rpow (ENNReal.ofReal |MvPolynomial.eval (fun i => θ.val i) F|)
              (-(n : ℝ) / (d : ℝ)) ∂μ.toSphere) < ⊤ := by
  intro n d F hn hd hF μ
  have hd_pos : 0 < d := by omega
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := by
    refine ⟨⟨WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ)), 0, fun h => ?_⟩⟩
    have h0 := congrArg (fun v : E => v ⟨0, hn⟩) h
    simp at h0
  have hdim : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  let S : Set E := {x | |MvPolynomial.eval (fun i => x i) F| ≤ 1}
  let fEval : E → ℝ := fun x => MvPolynomial.eval (fun i => x i) F
  have hf_cont : Continuous fEval := continuous_eval_euclideanSpace F
  have hS_comap : μ S = (μ.comap (Subtype.val : ({(0 : E)}ᶜ : Set E) → E)) (Subtype.val ⁻¹' S) := by
    rw [comap_subtype_coe_apply (measurableSet_singleton (0 : E)).compl,
      Subtype.image_preimage_coe, inter_comm, ← sdiff_eq, measure_sdiff_null (measure_singleton 0)]
  let T : Set (Metric.sphere (0 : E) 1 × Ioi (0 : ℝ)) :=
    {p | p.2.1 ^ d * |fEval p.1.1| ≤ 1}
  have hT_cont : Continuous (fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) =>
      p.2.1 ^ d * |fEval p.1.1|) := by
    refine Continuous.mul ?_ ?_
    · exact ((continuous_subtype_val.comp continuous_snd).pow d)
    · exact (hf_cont.abs.comp (continuous_subtype_val.comp continuous_fst))
  have hT_meas : MeasurableSet T := (isClosed_le hT_cont continuous_const).measurableSet
  have hpre : homeomorphUnitSphereProd E ⁻¹' T = Subtype.val ⁻¹' S := by
    ext x
    simp only [mem_preimage, T, S, mem_ofPred_eq, fEval]
    have hx_eq : x.1 = (homeomorphUnitSphereProd E x).2.1 • (homeomorphUnitSphereProd E x).1.1 := by
      have hsymm := (homeomorphUnitSphereProd E).symm_apply_apply x
      have hval := congrArg Subtype.val hsymm
      rw [homeomorphUnitSphereProd_symm_apply_coe] at hval
      exact hval.symm
    have hr_nonneg : 0 ≤ (homeomorphUnitSphereProd E x).2.1 :=
      (homeomorphUnitSphereProd E x).2.2.out.le
    conv_rhs => rw [hx_eq]
    rw [eval_smul_homogeneous F hF, abs_mul, abs_pow, abs_of_nonneg hr_nonneg]
  have hmp : MeasurePreserving (homeomorphUnitSphereProd E)
      (μ.comap (Subtype.val : ({(0 : E)}ᶜ : Set E) → E))
      (μ.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    simpa [hdim] using μ.measurePreserving_homeomorphUnitSphereProd
  have hprod_eq : μ S = (μ.toSphere.prod (Measure.volumeIoiPow (n - 1))) T := by
    rw [hS_comap, ← hpre]
    exact (hmp.measure_preimage hT_meas.nullMeasurableSet)
  rw [hprod_eq, Measure.prod_apply hT_meas]
  have hfiber : ∀ θ : Metric.sphere (0 : E) 1,
      Measure.volumeIoiPow (n - 1) (Prod.mk θ ⁻¹' T) =
        (n : ℝ≥0∞)⁻¹ *
          ENNReal.rpow (ENNReal.ofReal |fEval θ.1|) (-(n : ℝ) / (d : ℝ)) := by
    intro θ
    exact fiber_measure_eq hn hd_pos |fEval θ.1| (abs_nonneg _)
  simp_rw [hfiber]
  simp_rw [ENNReal.rpow_eq_pow]
  have hfun_meas : Measurable (fun θ : Metric.sphere (0 : E) 1 =>
      (ENNReal.ofReal |fEval θ.1|) ^ (-(n : ℝ) / (d : ℝ))) := by
    have hcont1 : Continuous (fun θ : Metric.sphere (0 : E) 1 => ENNReal.ofReal |fEval θ.1|) :=
      ENNReal.continuous_ofReal.comp (hf_cont.abs.comp continuous_subtype_val)
    exact (hcont1.measurable.pow_const _)
  rw [lintegral_const_mul _ hfun_meas]
  have hc_ne : (n : ℝ≥0∞)⁻¹ ≠ 0 := by simp [ENNReal.natCast_ne_top n]
  have hc_lt : (n : ℝ≥0∞)⁻¹ < ⊤ := ENNReal.inv_lt_top.2 (by exact_mod_cast hn)
  constructor
  · intro hlt
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hc_ne] at hlt
    exact (lt_irrefl ⊤) hlt
  · intro hlt
    exact ENNReal.mul_lt_top hc_lt hlt

end OMA.P_mo_254059

theorem OMA.solution : type_of% @OMA.S_mo_254059.main :=
  OMA.P_mo_254059.main_proof
