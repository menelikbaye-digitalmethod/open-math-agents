import OMAStatements.S_mo_453962
import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UrysohnsLemma

open Filter MeasureTheory Set Topology
open scoped MatrixGroups

namespace OMA.S_mo_453962

private instance : IsClosed (integerSubgroup : Set RealSL2) := by
  exact Real.isClosedEmbedding_intCast.specialLinearGroup_map.isClosed_range

private instance : LocallyCompactSpace RealSL2 := by
  let _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

private instance : SecondCountableTopology RealSL2 := by
  let _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology

private theorem distinct_lattices : ∃ x y : LatticeSpace, x ≠ y := by
  refine ⟨QuotientGroup.mk (1 : RealSL2), QuotientGroup.mk (realDiagonal 2 (by norm_num)), ?_⟩
  intro h
  have hmem : realDiagonal 2 (by norm_num) ∈ integerSubgroup := by
    simpa using QuotientGroup.eq.mp h
  obtain ⟨g, hg⟩ := hmem
  have he := congrArg (fun A : RealSL2 => A (1 : Fin 2) (1 : Fin 2)) hg
  change ((g 1 1 : ℤ) : ℝ) = (2 : ℝ)⁻¹ at he
  have hpos : 0 < g 1 1 := by
    exact_mod_cast (show (0 : ℝ) < (g 1 1 : ℤ) by rw [he]; norm_num)
  have hge : (1 : ℤ) ≤ g 1 1 := by omega
  have hge' : (1 : ℝ) ≤ (g 1 1 : ℤ) := by exact_mod_cast hge
  rw [he] at hge'
  norm_num at hge'

private theorem powerDiagonal_one (a : ℝ) : powerDiagonal a 1 = 1 := by
  apply Subtype.ext
  change Matrix.diagonal ![Real.exp (Real.log 1 * a), (Real.exp (Real.log 1 * a))⁻¹] = 1
  simp only [Real.log_one, zero_mul, Real.exp_zero, inv_one]
  convert Matrix.diagonal_one (n := Fin 2) (α := ℝ) using 1
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem powerDiagonal_mul (a : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    powerDiagonal a (s * t) = powerDiagonal a s * powerDiagonal a t := by
  apply Subtype.ext
  change Matrix.diagonal ![Real.exp (Real.log (s * t) * a),
      (Real.exp (Real.log (s * t) * a))⁻¹] =
    Matrix.diagonal ![Real.exp (Real.log s * a), (Real.exp (Real.log s * a))⁻¹] *
      Matrix.diagonal ![Real.exp (Real.log t * a), (Real.exp (Real.log t * a))⁻¹]
  rw [Real.log_mul hs.ne' ht.ne', add_mul, Real.exp_add, mul_inv, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem continuousOn_powerDiagonal (a : ℝ) :
    ContinuousOn (powerDiagonal a) (Ioi 0) := by
  have he : ContinuousOn (fun t : ℝ => Real.exp (Real.log t * a)) (Ioi 0) :=
    ((Real.continuousOn_log.mono fun _ h => (mem_Ioi.mp h).ne').mul_const a).rexp
  apply (Topology.IsInducing.subtypeVal.continuousOn_iff).mpr
  change ContinuousOn (fun t : ℝ =>
    Matrix.diagonal ![Real.exp (Real.log t * a), (Real.exp (Real.log t * a))⁻¹]) (Ioi 0)
  apply continuous_id.matrix_diagonal.comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact he
  · exact he.inv₀ (fun t _ => (Real.exp_pos (Real.log t * a)).ne')

private theorem orbit_intervalIntegrable (a : ℝ) (x : LatticeSpace)
    (f : C(LatticeSpace, ℝ)) (hf : ∀ y, f y ∈ Icc (0 : ℝ) 1)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (fun t => f (powerDiagonal a t • x)) volume u v := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
  have hc : ContinuousOn (fun t => f (powerDiagonal a t • x)) (Ioi 0) :=
    f.continuous.comp_continuousOn ((continuousOn_powerDiagonal a).smul continuousOn_const)
  refine IntegrableOn.of_bound (measure_Ioc_lt_top) ?_ 1 (Eventually.of_forall fun t => ?_)
  · exact (hc.mono (fun t ht => hu.trans_lt ht.1)).aestronglyMeasurable measurableSet_Ioc
  · rw [Real.norm_eq_abs, abs_of_nonneg (hf _).1]
    exact (hf _).2

private theorem exists_late_visit (a : ℝ) (x : LatticeSpace)
    (g : C(LatticeSpace, ℝ)) (hg : ∀ y, g y ∈ Icc (0 : ℝ) 1) {m : ℝ} (hm : 0 < m)
    (hlim : Tendsto (fun T : ℝ => (∫ t in 0..T, g (powerDiagonal a t • x)) / T)
      atTop (𝓝 m)) (L : ℝ) (hL : 0 ≤ L) :
    ∃ T ≥ L, g (powerDiagonal a T • x) ≠ 0 := by
  by_contra! h
  let G : ℝ → ℝ := fun t => g (powerDiagonal a t • x)
  have hconstant : ∀ᶠ T in atTop, (∫ t in 0..T, G t) = ∫ t in 0..L, G t := by
    filter_upwards [eventually_ge_atTop L] with T hT
    have hzero : (∫ t in L..T, G t) = 0 := by
      rw [← intervalIntegral.integral_zero (a := L) (b := T) (μ := volume) (E := ℝ)]
      exact intervalIntegral.integral_congr_Ioo_of_le hT (fun t ht => h t ht.1.le)
    have hsplit : (∫ t in 0..L, G t) + (∫ t in L..T, G t) = ∫ t in 0..T, G t :=
      intervalIntegral.integral_add_adjacent_intervals
        (orbit_intervalIntegrable a x g hg le_rfl hL)
        (orbit_intervalIntegrable a x g hg hL hT)
    rw [hzero, add_zero] at hsplit
    exact hsplit.symm
  have hvanishes : Tendsto (fun T : ℝ => (∫ t in 0..T, G t) / T) atTop (𝓝 0) := by
    apply (tendsto_const_nhds.div_atTop tendsto_id).congr'
    exact hconstant.mono fun T hT => congrArg (· / T) hT.symm
  exact hm.ne' (tendsto_nhds_unique hlim hvanishes)

private theorem no_pointwise_equidistribution (μ : Measure LatticeSpace)
    [IsProbabilityMeasure μ] [SMulInvariantMeasure RealSL2 LatticeSpace μ]
    (a : ℝ) (x : LatticeSpace) :
    ¬ (∀ f : C(LatticeSpace, ℝ), HasCompactSupport f →
      Tendsto (fun T : ℝ => (∫ t in 0..T, f (powerDiagonal a t • x)) / T)
        atTop (𝓝 (∫ y, f y ∂μ))) := by
  intro hlim
  have : μ.IsOpenPosMeasure :=
    ⟨fun U hU hne =>
      (measure_isOpen_pos_of_smulInvariant_of_ne_zero RealSL2 (NeZero.ne μ) hU hne).ne'⟩
  obtain ⟨y, z, hyz⟩ := distinct_lattices
  obtain ⟨U, V, hU, hV, hy, hz, hUV⟩ := t2_separation hyz
  obtain ⟨f, hf_one, hf_comp, hf_U, hf_range⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen (isCompact_singleton (x := y))
      hU (singleton_subset_iff.mpr hy)
  obtain ⟨g, hg_one, hg_comp, hg_V, hg_range⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen (isCompact_singleton (x := z))
      hV (singleton_subset_iff.mpr hz)
  have hf_pos : 0 < ∫ w, f w ∂μ := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := y) f.continuous
      (f.continuous.integrable_of_hasCompactSupport hf_comp) (fun w => (hf_range w).1)
    have hyf : f y = 1 := hf_one (mem_singleton y)
    rw [hyf]
    exact one_ne_zero
  have hg_pos : 0 < ∫ w, g w ∂μ := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := z) g.continuous
      (g.continuous.integrable_of_hasCompactSupport hg_comp) (fun w => (hg_range w).1)
    have hzg : g z = 1 := hg_one (mem_singleton z)
    rw [hzg]
    exact one_ne_zero

  -- Continuity of the action gives one identity neighborhood for the whole support of g.
  let W : Set (RealSL2 × LatticeSpace) :=
    (fun p : RealSL2 × LatticeSpace => p.1 • p.2) ⁻¹' (tsupport f)ᶜ
  have hW : IsOpen W := (isClosed_tsupport f).isOpen_compl.preimage continuous_smul
  have hsub : ({1} : Set RealSL2) ×ˢ tsupport g ⊆ W := by
    intro p hp
    have h1 : p.1 = 1 := hp.1
    change p.1 • p.2 ∉ tsupport f
    rw [h1, one_smul]
    exact fun hpf => Set.disjoint_left.mp hUV (hf_U hpf) (hg_V hp.2)
  obtain ⟨N, P, hN, _, h1N, hsP, hNP⟩ :=
    generalized_tube_lemma isCompact_singleton hg_comp hW hsub
  have hnear : (powerDiagonal a) ⁻¹' N ∈ 𝓝 (1 : ℝ) := by
    have h1 : (1 : ℝ) ∈ Ioi 0 := mem_Ioi.mpr zero_lt_one
    have hc := (continuousOn_powerDiagonal a 1 h1).continuousAt
      (Ioi_mem_nhds zero_lt_one)
    apply hc.preimage_mem_nhds
    rw [powerDiagonal_one]
    exact hN.mem_nhds (h1N (mem_singleton 1))
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.mp hnear
  let c : ℝ := 1 + ε / 2
  have hc : 1 < c := lt_add_of_pos_right 1 (half_pos hε)
  have hcpos : 0 < c := zero_lt_one.trans hc
  have hwindow (T : ℝ) (hT : 0 < T) (hgT : g (powerDiagonal a T • x) ≠ 0) :
      (∫ t in T..c * T, f (powerDiagonal a t • x)) = 0 := by
    have hTc : T ≤ c * T := le_mul_of_one_le_left hT.le hc.le
    rw [← intervalIntegral.integral_zero (a := T) (b := c * T) (μ := volume) (E := ℝ)]
    apply intervalIntegral.integral_congr_Ioo_of_le hTc
    intro t ht
    have hratio : t / T ∈ Metric.ball (1 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg]
      · have hlt : t / T < c := (div_lt_iff₀ hT).mpr ht.2
        have hhalf : t / T - 1 < ε / 2 := by
          apply (sub_lt_iff_lt_add).2
          simpa only [c, add_comm] using hlt
        exact hhalf.trans (half_lt_self hε)
      · exact sub_nonneg.mpr ((le_div_iff₀ hT).mpr (by simpa using ht.1.le))
    have hmul :
        powerDiagonal a t • x = powerDiagonal a (t / T) • (powerDiagonal a T • x) := by
      rw [← mul_smul, ← powerDiagonal_mul a (div_pos (hT.trans ht.1) hT) hT,
        div_mul_cancel₀ _ hT.ne']
    have hp : (powerDiagonal a (t / T), powerDiagonal a T • x) ∈ N ×ˢ P :=
      ⟨hεN hratio, hsP (subset_tsupport _ hgT)⟩
    have hns : powerDiagonal a (t / T) • (powerDiagonal a T • x) ∉ tsupport f :=
      hNP hp
    change f (powerDiagonal a t • x) = 0
    rw [hmul]
    exact image_eq_zero_of_notMem_tsupport hns

  let A : ℝ → ℝ := fun T => (∫ t in 0..T, f (powerDiagonal a t • x)) / T
  let m : ℝ := ∫ w, f w ∂μ
  have hA : Tendsto A atTop (𝓝 m) := hlim f hf_comp
  have hscale : Tendsto (fun T : ℝ => c * T) atTop atTop :=
    tendsto_id.const_mul_atTop hcpos
  have hB : Tendsto (fun T : ℝ => c * A (c * T) - A T) atTop (𝓝 (c * m - m)) :=
    (tendsto_const_nhds.mul (hA.comp hscale)).sub hA
  have hB_pos : 0 < c * m - m := by
    rw [← sub_one_mul]
    exact mul_pos (sub_pos.mpr hc) hf_pos
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hB.eventually_const_lt hB_pos)
  obtain ⟨T, hT, hgT⟩ :=
    exists_late_visit a x g hg_range hg_pos (hlim g hg_comp) (max 1 L)
      (zero_le_one.trans (le_max_left 1 L))
  have hTL : L ≤ T := (le_max_right 1 L).trans hT
  have hTpos : 0 < T := zero_lt_one.trans_le ((le_max_left 1 L).trans hT)
  have hTc : T ≤ c * T := le_mul_of_one_le_left hTpos.le hc.le
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (orbit_intervalIntegrable a x f hf_range le_rfl hTpos.le)
    (orbit_intervalIntegrable a x f hf_range hTpos.le hTc)
  rw [hwindow T hTpos hgT, add_zero] at hsplit
  have hBzero : c * A (c * T) - A T = 0 := by
    dsimp [A]
    rw [← hsplit, ← mul_div_assoc, mul_div_mul_left _ _ hcpos.ne', sub_self]
  simpa [hBzero] using hL T hTL

end OMA.S_mo_453962

theorem OMA.solution : type_of% @OMA.S_mo_453962.main := by
  intro μ _ _ a _ h
  obtain ⟨x, hx⟩ := h.exists
  exact OMA.S_mo_453962.no_pointwise_equidistribution μ a x hx
