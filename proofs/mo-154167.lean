import OMAStatements.S_mo_154167

namespace ZetaAux

open MeasureTheory ProbabilityTheory Filter Topology Set OMA.S_mo_154167

lemma empCdf_mono {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Monotone (empCdf X n ω) := by
  intro x y hxy
  unfold empCdf
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun i hi => by
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans hxy⟩)

lemma exists_cont (F : ℝ → ℝ) (hF : Monotone F) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, ContinuousAt F x := by
  have hd : Dense {x | ¬ContinuousAt F x}ᶜ := hF.countable_not_continuousAt.dense_compl ℝ
  obtain ⟨x, hx1, hx2⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hab)
  exact ⟨x, hx2, by simpa using hx1⟩

end ZetaAux

open MeasureTheory ProbabilityTheory Filter Topology Set OMA.S_mo_154167 in
theorem OMA.solution : type_of% @OMA.S_mo_154167.main := by
  intro Ω _ P _ X hX μ _ hconv p hp hQ
  set F : ℝ → ℝ := fun x => cdf μ x with hFdef
  have hFm : Monotone F := monotone_cdf μ
  have hne : ∀ p' < 1, {x | p' ≤ F x}.Nonempty := by
    intro p' hp'
    obtain ⟨x, hx⟩ := ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hp')).exists
    exact ⟨x, le_of_lt hx⟩
  have hbdd : ∀ p', 0 < p' → BddBelow {x | p' ≤ F x} := by
    intro p' hp'
    obtain ⟨b, hb⟩ := eventually_atBot.1 ((tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hp'))
    refine ⟨b, fun x hx => ?_⟩
    by_contra h
    push_neg at h
    have := hb x h.le
    simp only [mem_setOf_eq] at hx
    exact absurd hx (not_le.2 this)
  set q := quantile F p with hq
  have hQ' : ContinuousAt (quantile F) p := hQ
  -- below the quantile, F is below p
  have ha : ∀ x < q, F x < p := by
    intro x hx
    by_contra h
    push_neg at h
    exact absurd (csInf_le (hbdd p hp.1) h) (not_le.2 hx)
  -- above the quantile, F is above p (uses continuity of the quantile at p)
  have hb : ∀ x, q < x → p < F x := by
    intro x hx
    by_contra h
    push_neg at h
    have hge : ∀ p' ∈ Ioo p 1, x ≤ quantile F p' := by
      intro p' hp'
      apply le_csInf (hne p' hp'.2)
      intro y hy
      by_contra hyx
      push_neg at hyx
      have := hFm hyx.le
      simp only [mem_setOf_eq] at hy
      linarith [hp'.1]
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hQ'.eventually (Iio_mem_nhds hx))
    set y := p + min δ (1 - p) / 2 with hy
    have hm1 : 0 < min δ (1 - p) := lt_min hδ (by linarith [hp.2])
    have hm2 : min δ (1 - p) ≤ δ := min_le_left _ _
    have hm3 : min δ (1 - p) ≤ 1 - p := min_le_right _ _
    have h1 : dist y p < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have h2 : y ∈ Ioo p 1 := ⟨by linarith, by linarith⟩
    have h3 : quantile F y < x := hδ' h1
    have h4 := hge y h2
    linarith
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  obtain ⟨x1, ⟨h1a, h1b⟩, hc1⟩ := ZetaAux.exists_cont F hFm (show q - ε < q by linarith)
  obtain ⟨x2, ⟨h2a, h2b⟩, hc2⟩ := ZetaAux.exists_cont F hFm (show q < q + ε by linarith)
  have hF1 : F x1 < p := ha x1 h1b
  have hF2 : p < F x2 := hb x2 h2a
  have t1 := (tendstoInMeasure_iff_dist.1 (hconv x1 hc1)) (p - F x1) (by linarith)
  have t2 := (tendstoInMeasure_iff_dist.1 (hconv x2 hc2)) (F x2 - p) (by linarith)
  have hsum := t1.add t2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => by simp) (fun n => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [mem_setOf_eq, mem_union] at hω ⊢
  by_contra hcon
  push_neg at hcon
  obtain ⟨c1, c2⟩ := hcon
  rw [Real.dist_eq, abs_lt] at c1 c2
  have e1 : empCdf X n ω x1 < p := by
    have := c1.2; simp only [F] at hF1 ⊢; linarith
  have e2 : p ≤ empCdf X n ω x2 := by
    have := c2.1; simp only [F] at hF2 ⊢; linarith
  have lb : ∀ x ∈ {x | p ≤ empCdf X n ω x}, x1 ≤ x := by
    intro x hx
    by_contra h
    push_neg at h
    have := ZetaAux.empCdf_mono X n ω h.le
    simp only [mem_setOf_eq] at hx
    linarith
  have hS : x2 ∈ {x | p ≤ empCdf X n ω x} := e2
  have hup : quantile (empCdf X n ω) p ≤ x2 := csInf_le ⟨x1, lb⟩ hS
  have hlow : x1 ≤ quantile (empCdf X n ω) p := le_csInf ⟨x2, hS⟩ lb
  rw [Real.dist_eq] at hω
  have : |quantile (empCdf X n ω) p - quantile (cdf μ) p| < ε := by
    rw [abs_lt]; constructor <;> linarith
  linarith
