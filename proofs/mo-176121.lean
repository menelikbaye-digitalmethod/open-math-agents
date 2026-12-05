import OMAStatements.S_mo_176121

/-!
Proof of MathOverflow 176121: `g W` is the lower convex envelope of `f W` on `[0, log |α|]`.
-/

namespace OMA.P176121

open Set MeasureTheory OMA.S_mo_176121

private lemma ent_nonneg {α : Type*} [Fintype α] (p : stdSimplex ℝ α) : 0 ≤ ent p.val := by
  apply Finset.sum_nonneg
  intro i _
  have h0 : 0 ≤ p.val i := p.property.1 i
  have h1 : p.val i ≤ 1 := by
    calc
      p.val i ≤ ∑ j, p.val j :=
        Finset.single_le_sum (fun j _ => p.property.1 j) (Finset.mem_univ i)
      _ = 1 := p.property.2
  exact Real.negMulLog_nonneg h0 h1

private lemma ent_le_log_card {α : Type*} [Fintype α] [Nonempty α] (p : stdSimplex ℝ α) :
    ent p.val ≤ Real.log (Fintype.card α : ℝ) := by
  let N : ℝ := Fintype.card α
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ i : α, Real.negMulLog (p.val i) ≤ p.val i * Real.log N + (1 / N - p.val i) := by
    intro i
    have h0 : 0 ≤ p.val i := p.property.1 i
    rcases eq_or_lt_of_le h0 with hzero | hpos
    · rw [← hzero, Real.negMulLog_zero]
      linarith [div_nonneg zero_le_one hN.le]
    · have hlog : Real.log (1 / (N * p.val i)) ≤ 1 / (N * p.val i) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hlog_eq : Real.log (1 / (N * p.val i)) = -(Real.log N + Real.log (p.val i)) := by
        rw [one_div, Real.log_inv, Real.log_mul hN.ne' hpos.ne']
      rw [hlog_eq] at hmul
      have hrhs : p.val i * (1 / (N * p.val i) - 1) = 1 / N - p.val i := by
        field_simp [hN.ne', hpos.ne']
      rw [hrhs] at hmul
      rw [Real.negMulLog]
      linarith
  calc
    ent p.val = ∑ i : α, Real.negMulLog (p.val i) := rfl
    _ ≤ ∑ i : α, (p.val i * Real.log N + (1 / N - p.val i)) :=
      Finset.sum_le_sum (fun i _ => hterm i)
    _ = (∑ i : α, p.val i) * Real.log N + ((∑ _ : α, (1 / N : ℝ)) - ∑ i : α, p.val i) := by
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
    _ = Real.log N := by
      rw [p.property.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [N]
      field_simp [hN.ne']
      ring

private lemma exists_uniform_simplex (α : Type*) [Fintype α] [Nonempty α] :
    ∃ u : stdSimplex ℝ α, ent u.val = Real.log (Fintype.card α : ℝ) := by
  have hN : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨⟨fun _ => (Fintype.card α : ℝ)⁻¹, ⟨fun _ => by positivity, ?_⟩⟩, ?_⟩
  · simp [Finset.sum_const, nsmul_eq_mul]
  · simp [ent, Real.negMulLog, Real.log_inv, Finset.sum_const, nsmul_eq_mul]

private lemma hOut_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (W : α → stdSimplex ℝ β) (p : stdSimplex ℝ α) : 0 ≤ hOut W p := by
  apply Finset.sum_nonneg
  intro y _
  have h0 : 0 ≤ ∑ x, p.val x * (W x).val y :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (p.property.1 x) ((W x).property.1 y))
  have h1 : ∑ x, p.val x * (W x).val y ≤ 1 := by
    calc
      ∑ x, p.val x * (W x).val y ≤ ∑ x, p.val x * 1 := by
        apply Finset.sum_le_sum
        intro x _
        have hwx : (W x).val y ≤ 1 := by
          calc
            (W x).val y ≤ ∑ z, (W x).val z :=
              Finset.single_le_sum (fun z _ => (W x).property.1 z) (Finset.mem_univ y)
            _ = 1 := (W x).property.2
        exact mul_le_mul_of_nonneg_left hwx (p.property.1 x)
      _ = 1 := by simp [p.property.2]
  exact Real.negMulLog_nonneg h0 h1

private lemma continuous_ent_simplex {α : Type*} [Fintype α] :
    Continuous (fun p : stdSimplex ℝ α => ent p.val) := by
  apply continuous_finsetSum
  intro i _
  exact Real.continuous_negMulLog.comp ((continuous_apply i).comp continuous_subtype_val)

private lemma continuous_hOut {α β : Type*} [Fintype α] [Fintype β]
    (W : α → stdSimplex ℝ β) : Continuous (hOut W) := by
  apply continuous_finsetSum
  intro y _
  apply Real.continuous_negMulLog.comp
  apply continuous_finsetSum
  intro x _
  exact ((continuous_apply x).comp continuous_subtype_val).mul continuous_const

private lemma integrable_of_continuous_simplex {α : Type*} [Fintype α]
    {φ : stdSimplex ℝ α → ℝ} (hφ : Continuous φ) (μ : Measure (stdSimplex ℝ α))
    [IsFiniteMeasure μ] : Integrable φ μ := by
  have : CompactSpace (stdSimplex ℝ α) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ α)
  exact hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)

private lemma f_le_hOut {α β : Type*} [Fintype α] [Fintype β]
    (W : α → stdSimplex ℝ β) {c : ℝ} {p : stdSimplex ℝ α} (hp : c ≤ ent p.val) :
    f W c ≤ hOut W p := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨q, _, rfl⟩
    exact hOut_nonneg W q
  · exact ⟨p, hp, rfl⟩

private lemma g_le_integral_hOut {α β : Type*} [Fintype α] [Fintype β]
    (W : α → stdSimplex ℝ β) {c : ℝ} {μ : ProbabilityMeasure (stdSimplex ℝ α)}
    (hμ : c ≤ ∫ p : stdSimplex ℝ α, ent p.val ∂(μ : Measure (stdSimplex ℝ α))) :
    g W c ≤ ∫ p, hOut W p ∂μ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨ν, _, rfl⟩
    exact integral_nonneg (hOut_nonneg W)
  · exact ⟨μ, hμ, rfl⟩

private lemma feasible_f_nonempty {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (W : α → stdSimplex ℝ β) {c : ℝ} (hc : c ≤ Real.log (Fintype.card α : ℝ)) :
    (hOut W '' {p | c ≤ ent p.val}).Nonempty := by
  obtain ⟨u, hu⟩ := exists_uniform_simplex α
  exact ⟨hOut W u, u, by simpa [hu] using hc, rfl⟩

private lemma feasible_g_nonempty {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (W : α → stdSimplex ℝ β) {c : ℝ} (hc : c ≤ Real.log (Fintype.card α : ℝ)) :
    ((fun μ : ProbabilityMeasure (stdSimplex ℝ α) => ∫ p, hOut W p ∂μ) ''
      {μ : ProbabilityMeasure (stdSimplex ℝ α) |
        c ≤ ∫ p : stdSimplex ℝ α, ent p.val ∂(μ : Measure (stdSimplex ℝ α))}).Nonempty := by
  obtain ⟨u, hu⟩ := exists_uniform_simplex α
  let μ : ProbabilityMeasure (stdSimplex ℝ α) := ⟨Measure.dirac u, inferInstance⟩
  refine ⟨∫ p, hOut W p ∂μ, μ, ?_, rfl⟩
  change c ≤ ∫ p : stdSimplex ℝ α, ent p.val ∂Measure.dirac u
  rw [integral_dirac, hu]
  exact hc

private lemma g_le_f {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (W : α → stdSimplex ℝ β) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) (Real.log (Fintype.card α : ℝ))) :
    g W c ≤ f W c := by
  apply le_csInf (feasible_f_nonempty W hc.2)
  rintro _ ⟨p, hp, rfl⟩
  let μ : ProbabilityMeasure (stdSimplex ℝ α) := ⟨Measure.dirac p, inferInstance⟩
  have hμ : c ≤ ∫ q : stdSimplex ℝ α, ent q.val ∂(μ : Measure (stdSimplex ℝ α)) := by
    change c ≤ ∫ q : stdSimplex ℝ α, ent q.val ∂Measure.dirac p
    rw [integral_dirac]
    exact hp
  calc
    g W c ≤ ∫ q, hOut W q ∂μ := g_le_integral_hOut W hμ
    _ = hOut W p := by
      change ∫ q, hOut W q ∂Measure.dirac p = hOut W p
      exact integral_dirac (hOut W) p

private lemma convexOn_g {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (W : α → stdSimplex ℝ β) : ConvexOn ℝ (Icc (0 : ℝ) (Real.log (Fintype.card α : ℝ))) (g W) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro c₁ hc₁ c₂ hc₂ a b ha hb hab
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨y₁, ⟨μ₁, hμ₁, rfl⟩, hy₁⟩ :=
    exists_lt_of_csInf_lt (feasible_g_nonempty W hc₁.2) (lt_add_of_pos_right (g W c₁) hε)
  obtain ⟨y₂, ⟨μ₂, hμ₂, rfl⟩, hy₂⟩ :=
    exists_lt_of_csInf_lt (feasible_g_nonempty W hc₂.2) (lt_add_of_pos_right (g W c₂) hε)
  have hμ₁_le : c₁ ≤ ∫ p : stdSimplex ℝ α, ent p.val ∂(μ₁ : Measure (stdSimplex ℝ α)) := hμ₁
  have hμ₂_le : c₂ ≤ ∫ p : stdSimplex ℝ α, ent p.val ∂(μ₂ : Measure (stdSimplex ℝ α)) := hμ₂
  have hy₁_le : ∫ p, hOut W p ∂μ₁ ≤ g W c₁ + ε := hy₁.le
  have hy₂_le : ∫ p, hOut W p ∂μ₂ ≤ g W c₂ + ε := hy₂.le
  let ν : Measure (stdSimplex ℝ α) :=
    ENNReal.ofReal a • (μ₁ : Measure (stdSimplex ℝ α)) +
      ENNReal.ofReal b • (μ₂ : Measure (stdSimplex ℝ α))
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp [ν, measure_univ, ← ENNReal.ofReal_add ha hb, hab]
  let μ : ProbabilityMeasure (stdSimplex ℝ α) := ⟨ν, hν_prob⟩
  have hent1 : Integrable (fun p : stdSimplex ℝ α => ent p.val)
      (ENNReal.ofReal a • (μ₁ : Measure (stdSimplex ℝ α))) :=
    (integrable_of_continuous_simplex continuous_ent_simplex _).smul_measure ENNReal.ofReal_ne_top
  have hent2 : Integrable (fun p : stdSimplex ℝ α => ent p.val)
      (ENNReal.ofReal b • (μ₂ : Measure (stdSimplex ℝ α))) :=
    (integrable_of_continuous_simplex continuous_ent_simplex _).smul_measure ENNReal.ofReal_ne_top
  have hout1 : Integrable (hOut W) (ENNReal.ofReal a • (μ₁ : Measure (stdSimplex ℝ α))) :=
    (integrable_of_continuous_simplex (continuous_hOut W) _).smul_measure ENNReal.ofReal_ne_top
  have hout2 : Integrable (hOut W) (ENNReal.ofReal b • (μ₂ : Measure (stdSimplex ℝ α))) :=
    (integrable_of_continuous_simplex (continuous_hOut W) _).smul_measure ENNReal.ofReal_ne_top
  have hμ_ent : a * c₁ + b * c₂ ≤ ∫ p : stdSimplex ℝ α, ent p.val ∂(μ : Measure (stdSimplex ℝ α)) := by
    have hEq : ∫ p : stdSimplex ℝ α, ent p.val ∂(μ : Measure (stdSimplex ℝ α)) =
        a * (∫ p : stdSimplex ℝ α, ent p.val ∂(μ₁ : Measure (stdSimplex ℝ α))) +
          b * (∫ p : stdSimplex ℝ α, ent p.val ∂(μ₂ : Measure (stdSimplex ℝ α))) := by
      change ∫ p : stdSimplex ℝ α, ent p.val ∂ν = _
      simp [ν, integral_add_measure hent1 hent2, integral_smul_measure,
        ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
    rw [hEq]
    nlinarith [hμ₁_le, hμ₂_le]
  have hμ_out : ∫ p, hOut W p ∂μ =
      a * (∫ p, hOut W p ∂μ₁) + b * (∫ p, hOut W p ∂μ₂) := by
    change ∫ p, hOut W p ∂ν =
      a * (∫ p, hOut W p ∂(μ₁ : Measure (stdSimplex ℝ α))) +
        b * (∫ p, hOut W p ∂(μ₂ : Measure (stdSimplex ℝ α)))
    simp [ν, integral_add_measure hout1 hout2, integral_smul_measure,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  calc
    g W (a * c₁ + b * c₂) ≤ ∫ p, hOut W p ∂μ := g_le_integral_hOut W hμ_ent
    _ = a * (∫ p, hOut W p ∂μ₁) + b * (∫ p, hOut W p ∂μ₂) := hμ_out
    _ ≤ a * (g W c₁ + ε) + b * (g W c₂ + ε) :=
      add_le_add (mul_le_mul_of_nonneg_left hy₁_le ha) (mul_le_mul_of_nonneg_left hy₂_le hb)
    _ = a * g W c₁ + b * g W c₂ + ε := by nlinarith [hab]

private lemma supporting_line_of_convexOn {M : ℝ} {h : ℝ → ℝ}
    (hh : ConvexOn ℝ (Icc 0 M) h) {c' : ℝ} (hc' : c' ∈ Ioo 0 M) :
    ∃ a : ℝ, ∀ x ∈ Icc 0 M, h c' + a * (x - c') ≤ h x := by
  let S : Set ℝ := (fun x => (h x - h c') / (x - c')) '' Ico 0 c'
  have hS_ne : S.Nonempty := ⟨(h 0 - h c') / (0 - c'), 0, ⟨le_rfl, hc'.1⟩, rfl⟩
  have hc'D : c' ∈ Icc 0 M := ⟨hc'.1.le, hc'.2.le⟩
  have hMD : M ∈ Icc 0 M := ⟨(lt_trans hc'.1 hc'.2).le, le_rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(h M - h c') / (M - c'), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hh.secant_mono hc'D ⟨hx.1, le_trans hx.2.le hc'.2.le⟩ hMD hx.2.ne hc'.2.ne'
      (le_trans hx.2.le hc'.2.le)
  refine ⟨sSup S, ?_⟩
  intro x hx
  rcases lt_trichotomy x c' with hlt | rfl | hgt
  · have hle : (h x - h c') / (x - c') ≤ sSup S :=
      le_csSup hS_bdd ⟨x, ⟨hx.1, hlt⟩, rfl⟩
    have hmul : ((h x - h c') / (x - c')) * (c' - x) ≤ sSup S * (c' - x) :=
      mul_le_mul_of_nonneg_right hle (sub_pos.mpr hlt).le
    have hcancel : ((h x - h c') / (x - c')) * (c' - x) = -(h x - h c') := by
      have hne : x - c' ≠ 0 := sub_ne_zero.mpr hlt.ne
      field_simp [hne]
      ring
    linarith
  · simp
  · have hle : sSup S ≤ (h x - h c') / (x - c') := by
      apply csSup_le hS_ne
      rintro _ ⟨y, hy, rfl⟩
      exact hh.secant_mono hc'D ⟨hy.1, le_trans hy.2.le hc'.2.le⟩ hx hy.2.ne hgt.ne'
        (le_trans hy.2.le hgt.le)
    have hmul : sSup S * (x - c') ≤ ((h x - h c') / (x - c')) * (x - c') :=
      mul_le_mul_of_nonneg_right hle (sub_pos.mpr hgt).le
    have hcancel : ((h x - h c') / (x - c')) * (x - c') = h x - h c' := by
      have hne : x - c' ≠ 0 := sub_ne_zero.mpr hgt.ne'
      field_simp [hne]
    linarith

private lemma le_g_of_convexOn_le_f {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (W : α → stdSimplex ℝ β) {h : ℝ → ℝ}
    (hh : ConvexOn ℝ (Icc (0 : ℝ) (Real.log (Fintype.card α : ℝ))) h)
    (hhf : ∀ c ∈ Icc (0 : ℝ) (Real.log (Fintype.card α : ℝ)), h c ≤ f W c) :
    ∀ c ∈ Icc (0 : ℝ) (Real.log (Fintype.card α : ℝ)), h c ≤ g W c := by
  intro c hc
  let M := Real.log (Fintype.card α : ℝ)
  have hM0 : 0 ≤ M := le_trans hc.1 hc.2
  have h0D : (0 : ℝ) ∈ Icc 0 M := ⟨le_rfl, hM0⟩
  have hMD : M ∈ Icc 0 M := ⟨hM0, le_rfl⟩
  apply le_csInf (feasible_g_nonempty W hc.2)
  rintro _ ⟨μ, hμ, rfl⟩
  let c' := ∫ p : stdSimplex ℝ α, ent p.val ∂(μ : Measure (stdSimplex ℝ α))
  have hc_le_c' : c ≤ c' := hμ
  have hent_int : Integrable (fun p : stdSimplex ℝ α => ent p.val) (μ : Measure (stdSimplex ℝ α)) :=
    integrable_of_continuous_simplex continuous_ent_simplex _
  have hout_int : Integrable (hOut W) (μ : Measure (stdSimplex ℝ α)) :=
    integrable_of_continuous_simplex (continuous_hOut W) _
  have hc'0 : 0 ≤ c' := integral_nonneg ent_nonneg
  have hc'M : c' ≤ M := by
    calc
      c' ≤ ∫ _ : stdSimplex ℝ α, M ∂(μ : Measure (stdSimplex ℝ α)) :=
        integral_mono hent_int (integrable_const M) (fun p => ent_le_log_card p)
      _ = M := by simp
  have hc'D : c' ∈ Icc 0 M := ⟨hc'0, hc'M⟩
  have hconst_bound : h c ≤ h 0 → h c ≤ ∫ p, hOut W p ∂μ := by
    intro hc0
    have hpt : ∀ p : stdSimplex ℝ α, h c ≤ hOut W p := fun p =>
      calc
        h c ≤ h 0 := hc0
        _ ≤ f W 0 := hhf 0 h0D
        _ ≤ hOut W p := f_le_hOut W (ent_nonneg p)
    calc
      h c = ∫ _ : stdSimplex ℝ α, h c ∂(μ : Measure (stdSimplex ℝ α)) := by simp
      _ ≤ ∫ p, hOut W p ∂μ :=
        integral_mono (integrable_const (h c)) hout_int hpt
  rcases lt_or_ge (h c') (h c) with hlt | hle
  · have hc_lt_c' : c < c' := by
      rcases eq_or_lt_of_le hc_le_c' with rfl | hstrict
      · exact False.elim (lt_irrefl _ hlt)
      · exact hstrict
    have hc'pos : 0 < c' := lt_of_le_of_lt hc.1 hc_lt_c'
    let θ := c / c'
    have hθ0 : 0 ≤ θ := div_nonneg hc.1 hc'pos.le
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hc'pos).mpr hc_lt_c'.le)
    have hθsum : (1 - θ) + θ = 1 := by ring
    have hcomb : (1 - θ) • (0 : ℝ) + θ • c' = c := by
      simp [θ, smul_eq_mul]
      exact div_mul_cancel₀ c hc'pos.ne'
    have hconv := hh.2 h0D hc'D hθ1 hθ0 hθsum
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hc'pos).mpr hc_lt_c')
    have hle0 : (1 - θ) * h c ≤ (1 - θ) * h 0 := by
      nlinarith [hlt, hθ0]
    exact hconst_bound (le_of_mul_le_mul_left hle0 h1θ_pos)
  · rcases eq_or_lt_of_le hc'0 with hc'0_eq | hc'pos
    · rw [← hc'0_eq] at hle
      exact hconst_bound hle
    · rcases eq_or_lt_of_le hc'M with hc'M_eq | hc'ltM
      · have hφ_nonneg : 0 ≤ fun p : stdSimplex ℝ α => M - ent p.val := fun p =>
          sub_nonneg.mpr (ent_le_log_card p)
        have hφ_int : Integrable (fun p : stdSimplex ℝ α => M - ent p.val)
            (μ : Measure (stdSimplex ℝ α)) :=
          (integrable_const M).sub hent_int
        have hφ_zero : ∫ p : stdSimplex ℝ α, (M - ent p.val) ∂(μ : Measure (stdSimplex ℝ α)) = 0 := by
          rw [integral_sub (integrable_const M) hent_int, integral_const]
          simp [c', hc'M_eq]
        have hae : (fun p : stdSimplex ℝ α => M - ent p.val) =ᵐ[(μ : Measure (stdSimplex ℝ α))] 0 :=
          (integral_eq_zero_iff_of_nonneg hφ_nonneg hφ_int).mp hφ_zero
        have hae_ent : ∀ᵐ p ∂(μ : Measure (stdSimplex ℝ α)), ent p.val = M := by
          filter_upwards [hae] with p hp
          dsimp at hp
          linarith
        have hae_out : ∀ᵐ p ∂(μ : Measure (stdSimplex ℝ α)), h M ≤ hOut W p := by
          filter_upwards [hae_ent] with p hp
          calc
            h M ≤ f W M := hhf M hMD
            _ ≤ hOut W p := f_le_hOut W hp.symm.le
        calc
          h c ≤ h c' := hle
          _ = h M := by rw [hc'M_eq]
          _ = ∫ _ : stdSimplex ℝ α, h M ∂(μ : Measure (stdSimplex ℝ α)) := by simp
          _ ≤ ∫ p, hOut W p ∂μ :=
            integral_mono_ae (integrable_const (h M)) hout_int hae_out
      · obtain ⟨a, ha⟩ := supporting_line_of_convexOn hh ⟨hc'pos, hc'ltM⟩
        have hpt : ∀ p : stdSimplex ℝ α, h c' + a * (ent p.val - c') ≤ hOut W p := by
          intro p
          have hpD : ent p.val ∈ Icc 0 M := ⟨ent_nonneg p, ent_le_log_card p⟩
          calc
            h c' + a * (ent p.val - c') ≤ h (ent p.val) := ha (ent p.val) hpD
            _ ≤ f W (ent p.val) := hhf (ent p.val) hpD
            _ ≤ hOut W p := f_le_hOut W le_rfl
        have hsub_int : Integrable (fun p : stdSimplex ℝ α => ent p.val - c')
            (μ : Measure (stdSimplex ℝ α)) :=
          hent_int.sub (integrable_const c')
        have hmul_int : Integrable (fun p : stdSimplex ℝ α => a * (ent p.val - c'))
            (μ : Measure (stdSimplex ℝ α)) :=
          hsub_int.const_mul a
        have hlhs_int : Integrable (fun p : stdSimplex ℝ α => h c' + a * (ent p.val - c'))
            (μ : Measure (stdSimplex ℝ α)) :=
          (integrable_const (h c')).add hmul_int
        have hsub_eq :
            ∫ p : stdSimplex ℝ α, (ent p.val - c') ∂(μ : Measure (stdSimplex ℝ α)) = 0 := by
          rw [integral_sub hent_int (integrable_const c'), integral_const]
          simp [c']
        have hlhs_eq :
            ∫ p : stdSimplex ℝ α, (h c' + a * (ent p.val - c')) ∂(μ : Measure (stdSimplex ℝ α)) =
              h c' := by
          rw [integral_add (integrable_const (h c')) hmul_int, integral_const_mul, hsub_eq,
            mul_zero, add_zero, integral_const]
          simp
        calc
          h c ≤ h c' := hle
          _ = ∫ p : stdSimplex ℝ α, (h c' + a * (ent p.val - c'))
              ∂(μ : Measure (stdSimplex ℝ α)) := hlhs_eq.symm
          _ ≤ ∫ p, hOut W p ∂μ := integral_mono hlhs_int hout_int hpt

end OMA.P176121

theorem OMA.solution : type_of% @OMA.S_mo_176121.main := by
  intro α β _ _ _ W
  exact ⟨OMA.P176121.convexOn_g W, fun _ hc => OMA.P176121.g_le_f W hc,
    fun _ hh hhf => OMA.P176121.le_g_of_convexOn_le_f W hh hhf⟩
