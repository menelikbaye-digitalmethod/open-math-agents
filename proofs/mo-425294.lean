import OMAStatements.S_mo_425294
import Mathlib
open OMA.S_mo_425294 Filter MeasureTheory Topology
open scoped ENNReal
theorem OMA.solution : type_of% @OMA.S_mo_425294.main := by
  intro M _ E _ _ D mesh _ μ _ U S
  classical
  let L := comap mesh (𝓝 0)
  have ev (P : D → Prop) : (∀ᶠ d in L, P d) ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ d, |mesh d| < δ → P d := by
    change (∃ s ∈ 𝓝 (0:ℝ), mesh ⁻¹' s ⊆ {d | P d}) ↔ _
    constructor
    · rintro ⟨s, hs, h⟩
      obtain ⟨δ,hδ,hs'⟩ := Metric.mem_nhds_iff.mp hs
      exact ⟨δ,hδ,fun d hd => h (hs' (by simpa [Metric.mem_ball, Real.dist_eq] using hd))⟩
    · rintro ⟨δ,hδ,h⟩
      exact ⟨Metric.ball 0 δ, Metric.ball_mem_nhds _ hδ, fun d hd => h d (by simpa [Metric.mem_ball, Real.dist_eq] using hd)⟩
  have eqd (d : D) (c : Paths M) : edist (tag E (U d) c) (tag E S c) = ENNReal.ofReal ‖U d c - S c‖ := by
    change (if h : (c 0,c 1) = (c 0,c 1) then _ else _) = _
    rw [dif_pos rfl]
    change edist (U d c) (S c) = _
    rw [edist_dist, dist_eq_norm]
  unfold TendstoInMeasure
  simp_rw [eqd]
  constructor
  · intro h ε hε η hη
    apply (ev _).mp
    have H := (tendsto_order.mp (h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε))).2 (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
    filter_upwards [H] with d hd
    convert hd using 2
    ext c
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).symm
  · intro h ε hε
    apply tendsto_order.mpr
    constructor
    · simp
    · intro η hη
      obtain ⟨a,_,ha,haε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
      obtain ⟨b,_,hb,hbη⟩ := ENNReal.lt_iff_exists_real_btwn.mp hη
      filter_upwards [(ev _).mpr (h a (ENNReal.ofReal_pos.mp ha) b (ENNReal.ofReal_pos.mp hb))] with d hd
      apply lt_trans (lt_of_le_of_lt (measure_mono _) hd) hbη
      intro c hc
      exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp (haε.le.trans hc)
