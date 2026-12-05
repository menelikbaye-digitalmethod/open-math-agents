import OMAStatements.S_mo_407316
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Problem: Is homomorphism density of partially labeled graph continuous with respect to cut metric
-- Upstream: formal-conjectures statements/mo-407316.lean:0 (declaration OMA.S_mo_407316.main)
-- Credit: @mattk7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_407316

open MeasureTheory Set OMA.S_mo_407316

private lemma intervalMeasure_univ : intervalMeasure Set.univ = 1 := by
  simp [intervalMeasure, Real.volume_Icc]

private lemma isProbabilityMeasure_intervalMeasure :
    IsProbabilityMeasure intervalMeasure :=
  ⟨intervalMeasure_univ⟩

private lemma integral_indicator_Iic_intervalMeasure {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∫ t, (Set.Iic y).indicator (fun _ => (1 : ℝ)) t ∂intervalMeasure = y := by
  rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
  simp only [Measure.real, intervalMeasure, Measure.restrict_apply measurableSet_Iic]
  have hcap : Set.Iic y ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 y := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hy1⟩
  rw [hcap, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hy0]

private lemma bilinear_rectBound_unit {D : ℝ × ℝ → ℝ} {c M : ℝ}
    (hrect : rectBound D c) (hD : Measurable D) (hM : 0 ≤ M) (hDb : ∀ z, |D z| ≤ M)
    {p q : ℝ → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hp01 : ∀ a, 0 ≤ p a ∧ p a ≤ 1) (hq01 : ∀ b, 0 ≤ q b ∧ q b ≤ 1) :
    |∫ z, p z.1 * q z.2 * D z ∂(intervalMeasure.prod intervalMeasure)| ≤ c := by
  have : IsProbabilityMeasure intervalMeasure := isProbabilityMeasure_intervalMeasure
  set μ₂ : Measure (ℝ × ℝ) := intervalMeasure.prod intervalMeasure
  let A : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {x | x.2.1 ≤ p x.1.1} ∩ {x | x.2.2 ≤ q x.1.2}
  have hA : MeasurableSet A :=
    (measurableSet_le (measurable_fst.comp measurable_snd) (hp.comp (measurable_fst.comp measurable_fst))).inter
      (measurableSet_le (measurable_snd.comp measurable_snd) (hq.comp (measurable_snd.comp measurable_fst)))
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := A.indicator (fun x => D x.1)
  have hF_meas : Measurable F := (hD.comp measurable_fst).indicator hA
  have hF_int : Integrable F (μ₂.prod μ₂) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable M (Filter.Eventually.of_forall ?_)
    intro x
    by_cases hx : x ∈ A
    · simp only [F, Set.indicator_of_mem hx, Real.norm_eq_abs]
      exact hDb x.1
    · simp only [F, Set.indicator_of_notMem hx, norm_zero]
      exact hM
  have hinner_left : ∀ z : ℝ × ℝ, ∫ ts, F (z, ts) ∂μ₂ = p z.1 * q z.2 * D z := by
    intro z
    have hEq : (fun ts : ℝ × ℝ => F (z, ts)) =
        fun ts => ((Set.Iic (p z.1)).indicator (fun _ => (1 : ℝ)) ts.1 *
          (Set.Iic (q z.2)).indicator (fun _ => (1 : ℝ)) ts.2) * D z := by
      funext ts
      by_cases h1 : ts.1 ≤ p z.1 <;> by_cases h2 : ts.2 ≤ q z.2
      · have hm : (z, ts) ∈ A := ⟨h1, h2⟩
        simp [F, hm, Set.indicator_of_mem, Set.mem_Iic, h1, h2]
      · have hm : (z, ts) ∉ A := fun h => h2 h.2
        simp [F, hm, Set.indicator_of_notMem, Set.mem_Iic, h2]
      · have hm : (z, ts) ∉ A := fun h => h1 h.1
        simp [F, hm, Set.indicator_of_notMem, Set.mem_Iic, h1]
      · have hm : (z, ts) ∉ A := fun h => h1 h.1
        simp [F, hm, Set.indicator_of_notMem, Set.mem_Iic, h1]
    rw [hEq, integral_mul_const, integral_prod_mul,
      integral_indicator_Iic_intervalMeasure (hp01 z.1).1 (hp01 z.1).2,
      integral_indicator_Iic_intervalMeasure (hq01 z.2).1 (hq01 z.2).2]
  have hinner_right : ∀ ts : ℝ × ℝ, |∫ z, F (z, ts) ∂μ₂| ≤ c := by
    intro ts
    let S : Set ℝ := {a | ts.1 ≤ p a}
    let T : Set ℝ := {b | ts.2 ≤ q b}
    have hS : MeasurableSet S := measurableSet_le measurable_const hp
    have hT : MeasurableSet T := measurableSet_le measurable_const hq
    have hEq : (fun z : ℝ × ℝ => F (z, ts)) = (S ×ˢ T).indicator D := by
      funext z
      by_cases hz : z ∈ S ×ˢ T
      · have hm : (z, ts) ∈ A := hz
        simp [F, Set.indicator_of_mem hm, Set.indicator_of_mem hz]
      · have hm : (z, ts) ∉ A := hz
        simp [F, Set.indicator_of_notMem hm, Set.indicator_of_notMem hz]
    rw [hEq, integral_indicator (hS.prod hT)]
    exact hrect S T hS hT
  have hswap : ∫ z, p z.1 * q z.2 * D z ∂μ₂ = ∫ ts, (∫ z, F (z, ts) ∂μ₂) ∂μ₂ := by
    calc ∫ z, p z.1 * q z.2 * D z ∂μ₂
        = ∫ z, (∫ ts, F (z, ts) ∂μ₂) ∂μ₂ := by
          refine integral_congr_ae (Filter.Eventually.of_forall ?_)
          intro z; exact (hinner_left z).symm
      _ = ∫ x, F x ∂(μ₂.prod μ₂) := (integral_prod F hF_int).symm
      _ = ∫ ts, (∫ z, F (z, ts) ∂μ₂) ∂μ₂ := integral_prod_symm F hF_int
  rw [hswap]
  have hint_r : Integrable (fun ts => ∫ z, F (z, ts) ∂μ₂) μ₂ := hF_int.integral_prod_right
  calc |∫ ts, (∫ z, F (z, ts) ∂μ₂) ∂μ₂|
      ≤ ∫ ts, |∫ z, F (z, ts) ∂μ₂| ∂μ₂ := abs_integral_le_integral_abs
    _ ≤ ∫ _ts, c ∂μ₂ := integral_mono hint_r.abs (integrable_const c) hinner_right
    _ = c := by simp [Measure.real]

private lemma bilinear_rectBound {D : ℝ × ℝ → ℝ} {c M : ℝ}
    (hrect : rectBound D c) (hD : Measurable D) (hM : 0 ≤ M) (hDb : ∀ z, |D z| ≤ M)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ a, |f a| ≤ 1) (hgb : ∀ b, |g b| ≤ 1) :
    |∫ z, f z.1 * g z.2 * D z ∂(intervalMeasure.prod intervalMeasure)| ≤ 4 * c := by
  have : IsProbabilityMeasure intervalMeasure := isProbabilityMeasure_intervalMeasure
  set μ₂ : Measure (ℝ × ℝ) := intervalMeasure.prod intervalMeasure
  let fp : ℝ → ℝ := fun a => max (f a) 0
  let fm : ℝ → ℝ := fun a => max (-f a) 0
  let gp : ℝ → ℝ := fun b => max (g b) 0
  let gm : ℝ → ℝ := fun b => max (-g b) 0
  have hfp_m : Measurable fp := hf.max measurable_const
  have hfm_m : Measurable fm := hf.neg.max measurable_const
  have hgp_m : Measurable gp := hg.max measurable_const
  have hgm_m : Measurable gm := hg.neg.max measurable_const
  have hfp01 : ∀ a, 0 ≤ fp a ∧ fp a ≤ 1 := fun a => by
    have ha := abs_le.mp (hfb a)
    exact ⟨le_max_right _ _, max_le ha.2 (by norm_num)⟩
  have hfm01 : ∀ a, 0 ≤ fm a ∧ fm a ≤ 1 := fun a => by
    have ha := abs_le.mp (hfb a)
    exact ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩
  have hgp01 : ∀ b, 0 ≤ gp b ∧ gp b ≤ 1 := fun b => by
    have hb := abs_le.mp (hgb b)
    exact ⟨le_max_right _ _, max_le hb.2 (by norm_num)⟩
  have hgm01 : ∀ b, 0 ≤ gm b ∧ gm b ≤ 1 := fun b => by
    have hb := abs_le.mp (hgb b)
    exact ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩
  have hf_eq : ∀ a, f a = fp a - fm a := fun a => by
    dsimp [fp, fm]
    by_cases h : 0 ≤ f a
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · have hlt : f a < 0 := lt_of_not_ge h
      rw [max_eq_right (le_of_lt hlt), max_eq_left (by linarith)]; ring
  have hg_eq : ∀ b, g b = gp b - gm b := fun b => by
    dsimp [gp, gm]
    by_cases h : 0 ≤ g b
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · have hlt : g b < 0 := lt_of_not_ge h
      rw [max_eq_right (le_of_lt hlt), max_eq_left (by linarith)]; ring
  have hint_term : ∀ (p q : ℝ → ℝ), Measurable p → Measurable q →
      (∀ a, 0 ≤ p a ∧ p a ≤ 1) → (∀ b, 0 ≤ q b ∧ q b ≤ 1) →
      Integrable (fun z : ℝ × ℝ => p z.1 * q z.2 * D z) μ₂ := by
    intro p q hp hq hp01 hq01
    refine Integrable.of_bound
      (((hp.comp measurable_fst).mul (hq.comp measurable_snd)).mul hD).aestronglyMeasurable
      M (Filter.Eventually.of_forall ?_)
    intro z
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp01 z.1).1,
      abs_of_nonneg (hq01 z.2).1]
    have h1 : p z.1 * q z.2 ≤ 1 := by nlinarith [hp01 z.1, hq01 z.2]
    have h2 : 0 ≤ |D z| := abs_nonneg _
    nlinarith [hDb z]
  have hi1 := hint_term fp gp hfp_m hgp_m hfp01 hgp01
  have hi2 := hint_term fp gm hfp_m hgm_m hfp01 hgm01
  have hi3 := hint_term fm gp hfm_m hgp_m hfm01 hgp01
  have hi4 := hint_term fm gm hfm_m hgm_m hfm01 hgm01
  have hi12 : Integrable (fun z : ℝ × ℝ => fp z.1 * gp z.2 * D z - fp z.1 * gm z.2 * D z) μ₂ :=
    hi1.sub hi2
  have hi123 : Integrable (fun z : ℝ × ℝ =>
      (fp z.1 * gp z.2 * D z - fp z.1 * gm z.2 * D z) - fm z.1 * gp z.2 * D z) μ₂ :=
    hi12.sub hi3
  have hsplit : (fun z : ℝ × ℝ => f z.1 * g z.2 * D z) =
      fun z => ((fp z.1 * gp z.2 * D z - fp z.1 * gm z.2 * D z) -
        fm z.1 * gp z.2 * D z) + fm z.1 * gm z.2 * D z := by
    funext z
    rw [hf_eq z.1, hg_eq z.2]
    ring
  rw [hsplit, integral_add hi123 hi4, integral_sub hi12 hi3, integral_sub hi1 hi2]
  have hb1 := bilinear_rectBound_unit hrect hD hM hDb hfp_m hgp_m hfp01 hgp01
  have hb2 := bilinear_rectBound_unit hrect hD hM hDb hfp_m hgm_m hfp01 hgm01
  have hb3 := bilinear_rectBound_unit hrect hD hM hDb hfm_m hgp_m hfm01 hgp01
  have hb4 := bilinear_rectBound_unit hrect hD hM hDb hfm_m hgm_m hfm01 hgm01
  have htri : ∀ a b d e : ℝ, |((a - b) - d) + e| ≤ |a| + |b| + |d| + |e| := fun a b d e => by
    calc |((a - b) - d) + e|
        ≤ |(a - b) - d| + |e| := abs_add_le _ _
      _ ≤ (|a - b| + |d|) + |e| := by gcongr; exact abs_sub _ _
      _ ≤ ((|a| + |b|) + |d|) + |e| := by gcongr; exact abs_sub _ _
      _ = |a| + |b| + |d| + |e| := by ring
  linarith [htri (∫ z, fp z.1 * gp z.2 * D z ∂μ₂) (∫ z, fp z.1 * gm z.2 * D z ∂μ₂)
    (∫ z, fm z.1 * gp z.2 * D z ∂μ₂) (∫ z, fm z.1 * gm z.2 * D z ∂μ₂)]

private lemma measurable_edgeFactor {V : Type} (K : Kernel) (e : Sym2 V) :
    Measurable (fun z : V → ℝ => edgeFactor K z e) := by
  induction e using Sym2.ind with
  | _ u v =>
    exact K.measurable_value.comp ((measurable_pi_apply u).prodMk (measurable_pi_apply v))

private lemma abs_edgeFactor_le_one {V : Type} (K : Kernel) (z : V → ℝ) (e : Sym2 V) :
    |edgeFactor K z e| ≤ 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    exact K.abs_value_le_one (z u, z v)

private lemma edgeFactor_congr {V : Type} (K : Kernel) {z₁ z₂ : V → ℝ} {e : Sym2 V}
    (h : ∀ w ∈ e, z₁ w = z₂ w) : edgeFactor K z₁ e = edgeFactor K z₂ e := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [edgeFactor, Sym2.lift_mk]
    rw [h u (Sym2.mem_mk_left u v), h v (Sym2.mem_mk_right u v)]

private lemma not_mem_left_of_mem_right_of_ne {V : Type} {u₀ v₀ : V} (hne : u₀ ≠ v₀)
    {e : Sym2 V} (he : e ≠ s(u₀, v₀)) (hv : v₀ ∈ e) : u₀ ∉ e := by
  induction e using Sym2.ind with
  | _ a b =>
    intro hu
    simp only [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact hne rfl
    · exact he rfl
    · exact he (Sym2.eq_swap)
    · exact hne rfl

private lemma abs_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun i _ => abs_nonneg (f i)) hf

private def putTwo {V : Type} [DecidableEq V] (u₀ v₀ : V)
    (a b : ℝ) (y : {w : V // ¬ (w = u₀ ∨ w = v₀)} → ℝ) (w : V) : ℝ :=
  if h1 : w = u₀ then a
  else if h2 : w = v₀ then b
  else y ⟨w, fun h => h.elim h1 h2⟩

private lemma putTwo_left {V : Type} [DecidableEq V] (u₀ v₀ : V)
    (a b : ℝ) (y : {w : V // ¬ (w = u₀ ∨ w = v₀)} → ℝ) :
    putTwo u₀ v₀ a b y u₀ = a := by
  simp [putTwo]

private lemma putTwo_right {V : Type} [DecidableEq V] {u₀ v₀ : V} (hne : u₀ ≠ v₀)
    (a b : ℝ) (y : {w : V // ¬ (w = u₀ ∨ w = v₀)} → ℝ) :
    putTwo u₀ v₀ a b y v₀ = b := by
  simp [putTwo, hne.symm]

private lemma putTwo_other {V : Type} [DecidableEq V] (u₀ v₀ : V)
    (a b : ℝ) (y : {w : V // ¬ (w = u₀ ∨ w = v₀)} → ℝ)
    (w : {w : V // ¬ (w = u₀ ∨ w = v₀)}) :
    putTwo u₀ v₀ a b y w.1 = y w := by
  have h1 : w.1 ≠ u₀ := fun h => w.2 (Or.inl h)
  have h2 : w.1 ≠ v₀ := fun h => w.2 (Or.inr h)
  simp [putTwo, h1, h2]

private lemma measurable_putTwo_left {V : Type} [DecidableEq V] (u₀ v₀ : V)
    (b : ℝ) (y : {w : V // ¬ (w = u₀ ∨ w = v₀)} → ℝ) :
    Measurable (fun a : ℝ => putTwo u₀ v₀ a b y) := by
  refine measurable_pi_lambda _ (fun w => ?_)
  dsimp [putTwo]
  split_ifs
  · exact measurable_id
  · exact measurable_const
  · exact measurable_const

private lemma measurable_putTwo_right {V : Type} [DecidableEq V] (u₀ v₀ : V)
    (a : ℝ) (y : {w : V // ¬ (w = u₀ ∨ w = v₀)} → ℝ) :
    Measurable (fun b : ℝ => putTwo u₀ v₀ a b y) := by
  refine measurable_pi_lambda _ (fun w => ?_)
  dsimp [putTwo]
  split_ifs
  · exact measurable_const
  · exact measurable_id
  · exact measurable_const

private lemma prod_univ_split_two {V : Type} [Fintype V] [DecidableEq V]
    {u₀ v₀ : V} (hne : u₀ ≠ v₀) (f : V → ℝ) :
    ∏ w : V, f w = f u₀ * f v₀ * ∏ w : {w : V // ¬ (w = u₀ ∨ w = v₀)}, f w.1 := by
  let p : V → Prop := fun w => w = u₀ ∨ w = v₀
  have hsplit := Fintype.prod_subtype_mul_prod_subtype p f
  rw [← hsplit]
  have hp : ∏ w : {w : V // p w}, f w.1 = f u₀ * f v₀ := by
    let eIdx : Fin 2 ≃ {w : V // p w} :=
      { toFun := fun i => if i = 0 then ⟨u₀, Or.inl rfl⟩ else ⟨v₀, Or.inr rfl⟩
        invFun := fun w => if w.1 = u₀ then 0 else 1
        left_inv := fun i => by fin_cases i <;> simp [hne.symm]
        right_inv := fun w => by
          rcases w with ⟨w, hw⟩
          rcases hw with rfl | rfl
          · simp
          · simp [hne.symm] }
    rw [← Fintype.prod_equiv eIdx (fun i => f (eIdx i).1) (fun w => f w.1) (fun _ => rfl)]
    simp [Fin.prod_univ_two, eIdx]
  rw [hp]

private lemma single_edge_bound {V : Type} [Fintype V] [DecidableEq V]
    (U W : Kernel) {c : ℝ} (hrect : rectBound (fun z => U.value z - W.value z) c)
    (box : V → ℝ → ℝ) (hbox_m : ∀ v, Measurable (box v)) (hbox_b : ∀ v a, |box v a| ≤ 1)
    {u₀ v₀ : V} (hne : u₀ ≠ v₀)
    (s t : Finset (Sym2 V))
    (hs : ∀ e ∈ s, e ≠ s(u₀, v₀)) (ht : ∀ e ∈ t, e ≠ s(u₀, v₀)) :
    |∫ z : V → ℝ,
      (∏ v : V, box v (z v)) *
        (edgeFactor U z s(u₀, v₀) - edgeFactor W z s(u₀, v₀)) *
        (∏ e ∈ s, edgeFactor U z e) *
        (∏ e ∈ t, edgeFactor W z e)
      ∂Measure.pi (fun _ : V => intervalMeasure)| ≤ 4 * c := by
  have : IsProbabilityMeasure intervalMeasure := isProbabilityMeasure_intervalMeasure
  set μV : Measure (V → ℝ) := Measure.pi (fun _ : V => intervalMeasure)
  let p : V → Prop := fun w => w = u₀ ∨ w = v₀
  set μp : Measure ({w : V // p w} → ℝ) := Measure.pi (fun _ => intervalMeasure)
  set μnp : Measure ({w : V // ¬ p w} → ℝ) := Measure.pi (fun _ => intervalMeasure)
  set μ₂ : Measure (ℝ × ℝ) := intervalMeasure.prod intervalMeasure
  let e1 : (V → ℝ) ≃ᵐ (({w : V // p w} → ℝ) × ({w : V // ¬ p w} → ℝ)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => ℝ) p
  have hmp1 : MeasurePreserving e1 μV (μp.prod μnp) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : V => intervalMeasure) p
  let eIdx : Fin 2 ≃ {w : V // p w} :=
    { toFun := fun i => if i = 0 then ⟨u₀, Or.inl rfl⟩ else ⟨v₀, Or.inr rfl⟩
      invFun := fun w => if w.1 = u₀ then 0 else 1
      left_inv := fun i => by fin_cases i <;> simp [hne.symm]
      right_inv := fun w => by
        rcases w with ⟨w, hw⟩
        rcases hw with rfl | rfl
        · simp
        · simp [hne.symm] }
  let eCongr : (Fin 2 → ℝ) ≃ᵐ ({w : V // p w} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : {w : V // p w} => ℝ) eIdx
  have hmpCongr : MeasurePreserving eCongr (Measure.pi (fun _ : Fin 2 => intervalMeasure)) μp :=
    measurePreserving_piCongrLeft (fun _ : {w : V // p w} => intervalMeasure) eIdx
  let eFin2 : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) :=
    MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have hmpFin2 : MeasurePreserving eFin2 (Measure.pi (fun _ : Fin 2 => intervalMeasure)) μ₂ :=
    measurePreserving_piFinTwo (fun _ : Fin 2 => intervalMeasure)
  let ePair : ({w : V // p w} → ℝ) ≃ᵐ (ℝ × ℝ) := eCongr.symm.trans eFin2
  have hmpPair : MeasurePreserving ePair μp μ₂ := hmpFin2.comp hmpCongr.symm
  let eSplit : (V → ℝ) ≃ᵐ ((ℝ × ℝ) × ({w : V // ¬ p w} → ℝ)) :=
    e1.trans (ePair.prodCongr (MeasurableEquiv.refl _))
  have hmpSplit : MeasurePreserving eSplit μV (μ₂.prod μnp) :=
    (hmpPair.prod (MeasurePreserving.id μnp)).comp hmp1
  have heSplit_symm : ∀ (ab : ℝ × ℝ) (y : {w : V // ¬ p w} → ℝ),
      eSplit.symm (ab, y) = putTwo u₀ v₀ ab.1 ab.2 y := by
    intro ab y
    funext w
    change e1.symm (ePair.symm ab, y) w = putTwo u₀ v₀ ab.1 ab.2 y w
    by_cases h1 : w = u₀
    · rw [h1, putTwo_left]
      have hp0 : p u₀ := Or.inl rfl
      have h0 : (⟨u₀, hp0⟩ : {w : V // p w}) = eIdx 0 := by simp [eIdx]
      simp only [e1, ePair, eCongr, eFin2]
      rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
      simp only [dif_pos hp0, MeasurableEquiv.trans_symm, MeasurableEquiv.symm_symm,
        MeasurableEquiv.trans_apply, MeasurableEquiv.piFinTwo_symm_apply, h0]
      change Equiv.piCongrLeft (fun _ : {w : V // p w} => ℝ) eIdx ![ab.1, ab.2] (eIdx 0) = ab.1
      rw [Equiv.piCongrLeft_apply_apply]
      rfl
    · by_cases h2 : w = v₀
      · rw [h2, putTwo_right hne]
        have hp1 : p v₀ := Or.inr rfl
        have h1' : (⟨v₀, hp1⟩ : {w : V // p w}) = eIdx 1 := by simp [eIdx]
        simp only [e1, ePair, eCongr, eFin2]
        rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
        simp only [dif_pos hp1, MeasurableEquiv.trans_symm, MeasurableEquiv.symm_symm,
          MeasurableEquiv.trans_apply, MeasurableEquiv.piFinTwo_symm_apply, h1']
        change Equiv.piCongrLeft (fun _ : {w : V // p w} => ℝ) eIdx ![ab.1, ab.2] (eIdx 1) = ab.2
        rw [Equiv.piCongrLeft_apply_apply]
        rfl
      · have hnp : ¬ p w := fun h => h.elim h1 h2
        simp [e1, putTwo, h1, h2, hnp]
  let G : (V → ℝ) → ℝ := fun z =>
    (∏ v : V, box v (z v)) *
      (edgeFactor U z s(u₀, v₀) - edgeFactor W z s(u₀, v₀)) *
      (∏ e ∈ s, edgeFactor U z e) *
      (∏ e ∈ t, edgeFactor W z e)
  have hG_meas : Measurable G := by
    refine (((Finset.measurable_prod Finset.univ fun v _ =>
        (hbox_m v).comp (measurable_pi_apply v)).mul
      ((measurable_edgeFactor U s(u₀, v₀)).sub (measurable_edgeFactor W s(u₀, v₀)))).mul
      (Finset.measurable_prod s fun e _ => measurable_edgeFactor U e)).mul
      (Finset.measurable_prod t fun e _ => measurable_edgeFactor W e)
  have hG_bound : ∀ z, ‖G z‖ ≤ 2 := by
    intro z
    rw [Real.norm_eq_abs]
    dsimp [G]
    rw [abs_mul, abs_mul, abs_mul]
    have h1 : |∏ v : V, box v (z v)| ≤ 1 := abs_prod_le_one _ _ (fun v _ => hbox_b v (z v))
    have h2 : |edgeFactor U z s(u₀, v₀) - edgeFactor W z s(u₀, v₀)| ≤ 2 := by
      calc |edgeFactor U z s(u₀, v₀) - edgeFactor W z s(u₀, v₀)|
          ≤ |edgeFactor U z s(u₀, v₀)| + |edgeFactor W z s(u₀, v₀)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (abs_edgeFactor_le_one U z _) (abs_edgeFactor_le_one W z _)
        _ = 2 := by norm_num
    have h3 : |∏ e ∈ s, edgeFactor U z e| ≤ 1 :=
      abs_prod_le_one _ _ (fun e _ => abs_edgeFactor_le_one U z e)
    have h4 : |∏ e ∈ t, edgeFactor W z e| ≤ 1 :=
      abs_prod_le_one _ _ (fun e _ => abs_edgeFactor_le_one W z e)
    have ha1 := abs_nonneg (∏ v : V, box v (z v))
    have ha2 := abs_nonneg (edgeFactor U z s(u₀, v₀) - edgeFactor W z s(u₀, v₀))
    have ha3 := abs_nonneg (∏ e ∈ s, edgeFactor U z e)
    have ha4 := abs_nonneg (∏ e ∈ t, edgeFactor W z e)
    have h12 : |∏ v : V, box v (z v)| * |edgeFactor U z s(u₀, v₀) - edgeFactor W z s(u₀, v₀)| ≤ 2 := by
      nlinarith
    have h123 : |∏ v : V, box v (z v)| * |edgeFactor U z s(u₀, v₀) - edgeFactor W z s(u₀, v₀)| *
        |∏ e ∈ s, edgeFactor U z e| ≤ 2 := by
      nlinarith
    nlinarith
  have hComp_int : Integrable (fun q : (ℝ × ℝ) × ({w : V // ¬ p w} → ℝ) => G (eSplit.symm q))
      (μ₂.prod μnp) := by
    refine Integrable.of_bound (hG_meas.comp eSplit.symm.measurable).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun q => hG_bound (eSplit.symm q))
  have hrew : ∫ z, G z ∂μV =
      ∫ y : {w : V // ¬ p w} → ℝ, (∫ ab : ℝ × ℝ, G (putTwo u₀ v₀ ab.1 ab.2 y) ∂μ₂) ∂μnp := by
    calc ∫ z, G z ∂μV
        = ∫ z, G (eSplit.symm (eSplit z)) ∂μV := by
          refine integral_congr_ae (Filter.Eventually.of_forall ?_)
          intro z; simp
      _ = ∫ q, G (eSplit.symm q) ∂(μ₂.prod μnp) :=
          hmpSplit.integral_comp' (g := fun q => G (eSplit.symm q))
      _ = ∫ y, (∫ ab, G (eSplit.symm (ab, y)) ∂μ₂) ∂μnp :=
          integral_prod_symm (fun q => G (eSplit.symm q)) hComp_int
      _ = ∫ y, (∫ ab, G (putTwo u₀ v₀ ab.1 ab.2 y) ∂μ₂) ∂μnp := by
          refine integral_congr_ae (Filter.Eventually.of_forall ?_)
          intro y
          refine integral_congr_ae (Filter.Eventually.of_forall ?_)
          intro ab
          dsimp only
          rw [heSplit_symm]
  have hinner : ∀ y : {w : V // ¬ p w} → ℝ,
      |∫ ab : ℝ × ℝ, G (putTwo u₀ v₀ ab.1 ab.2 y) ∂μ₂| ≤ 4 * c := by
    intro y
    let sL := s.filter (fun e => v₀ ∉ e)
    let sR := s.filter (fun e => v₀ ∈ e)
    let tL := t.filter (fun e => v₀ ∉ e)
    let tR := t.filter (fun e => v₀ ∈ e)
    let fy : ℝ → ℝ := fun a =>
      box u₀ a *
        (∏ w : {w : V // ¬ p w}, box w.1 (y w)) *
        (∏ e ∈ sL, edgeFactor U (putTwo u₀ v₀ a 0 y) e) *
        (∏ e ∈ tL, edgeFactor W (putTwo u₀ v₀ a 0 y) e)
    let gy : ℝ → ℝ := fun b =>
      box v₀ b *
        (∏ e ∈ sR, edgeFactor U (putTwo u₀ v₀ 0 b y) e) *
        (∏ e ∈ tR, edgeFactor W (putTwo u₀ v₀ 0 b y) e)
    have hfy_m : Measurable fy := by
      refine ((((hbox_m u₀).mul measurable_const).mul
        (Finset.measurable_prod sL fun e _ =>
          (measurable_edgeFactor U e).comp (measurable_putTwo_left u₀ v₀ 0 y))).mul
        (Finset.measurable_prod tL fun e _ =>
          (measurable_edgeFactor W e).comp (measurable_putTwo_left u₀ v₀ 0 y)))
    have hgy_m : Measurable gy := by
      refine (((hbox_m v₀).mul
        (Finset.measurable_prod sR fun e _ =>
          (measurable_edgeFactor U e).comp (measurable_putTwo_right u₀ v₀ 0 y))).mul
        (Finset.measurable_prod tR fun e _ =>
          (measurable_edgeFactor W e).comp (measurable_putTwo_right u₀ v₀ 0 y)))
    have hfy_b : ∀ a, |fy a| ≤ 1 := fun a => by
      dsimp [fy]
      rw [abs_mul, abs_mul, abs_mul]
      have h1 : |box u₀ a| ≤ 1 := hbox_b u₀ a
      have h2 : |∏ w : {w : V // ¬ p w}, box w.1 (y w)| ≤ 1 :=
        abs_prod_le_one _ _ (fun w _ => hbox_b w.1 (y w))
      have h3 : |∏ e ∈ sL, edgeFactor U (putTwo u₀ v₀ a 0 y) e| ≤ 1 :=
        abs_prod_le_one _ _ (fun e _ => abs_edgeFactor_le_one U _ e)
      have h4 : |∏ e ∈ tL, edgeFactor W (putTwo u₀ v₀ a 0 y) e| ≤ 1 :=
        abs_prod_le_one _ _ (fun e _ => abs_edgeFactor_le_one W _ e)
      have ha1 := abs_nonneg (box u₀ a)
      have ha2 := abs_nonneg (∏ w : {w : V // ¬ p w}, box w.1 (y w))
      have ha3 := abs_nonneg (∏ e ∈ sL, edgeFactor U (putTwo u₀ v₀ a 0 y) e)
      have ha4 := abs_nonneg (∏ e ∈ tL, edgeFactor W (putTwo u₀ v₀ a 0 y) e)
      have h12 : |box u₀ a| * |∏ w : {w : V // ¬ p w}, box w.1 (y w)| ≤ 1 := by nlinarith
      have h123 : |box u₀ a| * |∏ w : {w : V // ¬ p w}, box w.1 (y w)| *
          |∏ e ∈ sL, edgeFactor U (putTwo u₀ v₀ a 0 y) e| ≤ 1 := by nlinarith
      nlinarith
    have hgy_b : ∀ b, |gy b| ≤ 1 := fun b => by
      dsimp [gy]
      rw [abs_mul, abs_mul]
      have h1 : |box v₀ b| ≤ 1 := hbox_b v₀ b
      have h2 : |∏ e ∈ sR, edgeFactor U (putTwo u₀ v₀ 0 b y) e| ≤ 1 :=
        abs_prod_le_one _ _ (fun e _ => abs_edgeFactor_le_one U _ e)
      have h3 : |∏ e ∈ tR, edgeFactor W (putTwo u₀ v₀ 0 b y) e| ≤ 1 :=
        abs_prod_le_one _ _ (fun e _ => abs_edgeFactor_le_one W _ e)
      have ha1 := abs_nonneg (box v₀ b)
      have ha2 := abs_nonneg (∏ e ∈ sR, edgeFactor U (putTwo u₀ v₀ 0 b y) e)
      have ha3 := abs_nonneg (∏ e ∈ tR, edgeFactor W (putTwo u₀ v₀ 0 b y) e)
      have h12 : |box v₀ b| * |∏ e ∈ sR, edgeFactor U (putTwo u₀ v₀ 0 b y) e| ≤ 1 := by nlinarith
      nlinarith
    have hfactor : ∀ ab : ℝ × ℝ,
        G (putTwo u₀ v₀ ab.1 ab.2 y) = fy ab.1 * gy ab.2 * (U.value ab - W.value ab) := by
      intro ⟨a, b⟩
      dsimp [G, fy, gy]
      have hbox_prod : ∏ v : V, box v (putTwo u₀ v₀ a b y v) =
          box u₀ a * box v₀ b * ∏ w : {w : V // ¬ p w}, box w.1 (y w) := by
        rw [prod_univ_split_two hne (fun v => box v (putTwo u₀ v₀ a b y v)),
          putTwo_left, putTwo_right hne]
        congr 1
        refine Finset.prod_congr rfl fun w _ => ?_
        rw [putTwo_other]
      have he0U : edgeFactor U (putTwo u₀ v₀ a b y) s(u₀, v₀) = U.value (a, b) := by
        simp [edgeFactor, putTwo_left, putTwo_right hne]
      have he0W : edgeFactor W (putTwo u₀ v₀ a b y) s(u₀, v₀) = W.value (a, b) := by
        simp [edgeFactor, putTwo_left, putTwo_right hne]
      have hs_split : ∏ e ∈ s, edgeFactor U (putTwo u₀ v₀ a b y) e =
          (∏ e ∈ sR, edgeFactor U (putTwo u₀ v₀ 0 b y) e) *
          (∏ e ∈ sL, edgeFactor U (putTwo u₀ v₀ a 0 y) e) := by
        rw [← Finset.prod_filter_mul_prod_filter_not s (fun e => v₀ ∈ e)]
        congr 1
        · refine Finset.prod_congr rfl fun e he => ?_
          rw [Finset.mem_filter] at he
          have hu : u₀ ∉ e := not_mem_left_of_mem_right_of_ne hne (hs e he.1) he.2
          refine edgeFactor_congr U fun w hw => ?_
          have hwu : w ≠ u₀ := fun h => hu (h ▸ hw)
          simp [putTwo, hwu]
        · refine Finset.prod_congr rfl fun e he => ?_
          rw [Finset.mem_filter] at he
          refine edgeFactor_congr U fun w hw => ?_
          have hwv : w ≠ v₀ := fun h => he.2 (h ▸ hw)
          simp [putTwo, hwv]
      have ht_split : ∏ e ∈ t, edgeFactor W (putTwo u₀ v₀ a b y) e =
          (∏ e ∈ tR, edgeFactor W (putTwo u₀ v₀ 0 b y) e) *
          (∏ e ∈ tL, edgeFactor W (putTwo u₀ v₀ a 0 y) e) := by
        rw [← Finset.prod_filter_mul_prod_filter_not t (fun e => v₀ ∈ e)]
        congr 1
        · refine Finset.prod_congr rfl fun e he => ?_
          rw [Finset.mem_filter] at he
          have hu : u₀ ∉ e := not_mem_left_of_mem_right_of_ne hne (ht e he.1) he.2
          refine edgeFactor_congr W fun w hw => ?_
          have hwu : w ≠ u₀ := fun h => hu (h ▸ hw)
          simp [putTwo, hwu]
        · refine Finset.prod_congr rfl fun e he => ?_
          rw [Finset.mem_filter] at he
          refine edgeFactor_congr W fun w hw => ?_
          have hwv : w ≠ v₀ := fun h => he.2 (h ▸ hw)
          simp [putTwo, hwv]
      rw [hbox_prod, he0U, he0W, hs_split, ht_split]
      ring
    have hEqInt : ∫ ab : ℝ × ℝ, G (putTwo u₀ v₀ ab.1 ab.2 y) ∂μ₂ =
        ∫ ab : ℝ × ℝ, fy ab.1 * gy ab.2 * (U.value ab - W.value ab) ∂μ₂ := by
      refine integral_congr_ae (Filter.Eventually.of_forall hfactor)
    rw [hEqInt]
    refine bilinear_rectBound (M := 2) hrect (U.measurable_value.sub W.measurable_value) (by norm_num)
      (fun z => by
        calc |U.value z - W.value z|
            ≤ |U.value z| + |W.value z| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (U.abs_value_le_one z) (W.abs_value_le_one z)
          _ = 2 := by norm_num)
      hfy_m hgy_m hfy_b hgy_b
  have hint_outer : Integrable (fun y : {w : V // ¬ p w} → ℝ =>
      ∫ ab : ℝ × ℝ, G (putTwo u₀ v₀ ab.1 ab.2 y) ∂μ₂) μnp := by
    have h1 := hComp_int.integral_prod_right
    have h2 : (fun y : {w : V // ¬ p w} → ℝ => ∫ ab : ℝ × ℝ, G (eSplit.symm (ab, y)) ∂μ₂) =
        fun y => ∫ ab : ℝ × ℝ, G (putTwo u₀ v₀ ab.1 ab.2 y) ∂μ₂ := by
      funext y
      refine integral_congr_ae (Filter.Eventually.of_forall ?_)
      intro ab
      dsimp only
      rw [heSplit_symm]
    rwa [h2] at h1
  rw [hrew]
  calc |∫ y, (∫ ab, G (putTwo u₀ v₀ ab.1 ab.2 y) ∂μ₂) ∂μnp|
      ≤ ∫ y, |∫ ab, G (putTwo u₀ v₀ ab.1 ab.2 y) ∂μ₂| ∂μnp := abs_integral_le_integral_abs
    _ ≤ ∫ _y, (4 * c) ∂μnp := integral_mono hint_outer.abs (integrable_const (4 * c)) hinner
    _ = 4 * c := by simp [Measure.real]

private lemma telescope_bound {V : Type} [Fintype V] [DecidableEq V]
    (U W : Kernel) {c : ℝ} (hrect : rectBound (fun z => U.value z - W.value z) c)
    (box : V → ℝ → ℝ) (hbox_m : ∀ v, Measurable (box v)) (hbox_b : ∀ v a, |box v a| ≤ 1)
    (s : Finset (Sym2 V)) :
    ∀ (t : Finset (Sym2 V)), (∀ e ∈ s, ¬ e.IsDiag) → Disjoint s t →
    |∫ z : V → ℝ,
      (∏ v : V, box v (z v)) *
        (∏ e ∈ t, edgeFactor W z e) *
        (∏ e ∈ s, edgeFactor U z e - ∏ e ∈ s, edgeFactor W z e)
      ∂Measure.pi (fun _ : V => intervalMeasure)| ≤ 4 * (s.card : ℝ) * c := by
  have : IsProbabilityMeasure intervalMeasure := isProbabilityMeasure_intervalMeasure
  set μV : Measure (V → ℝ) := Measure.pi (fun _ : V => intervalMeasure)
  induction s using Finset.induction_on with
  | empty =>
    intro t _ _
    simp
  | @insert e₀ s he₀ ih =>
    intro t hnd hdisj
    have hnd0 : ¬ e₀.IsDiag := hnd e₀ (Finset.mem_insert_self e₀ s)
    have hnds : ∀ e ∈ s, ¬ e.IsDiag := fun e he => hnd e (Finset.mem_insert_of_mem he)
    have he₀t : e₀ ∉ t := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self e₀ s)
    have hdisj' : Disjoint s (insert e₀ t) := by
      rw [Finset.disjoint_insert_right]
      exact ⟨he₀, Finset.disjoint_of_subset_left (Finset.subset_insert e₀ s) hdisj⟩
    have hpoint : ∀ z : V → ℝ,
        (∏ v : V, box v (z v)) *
          (∏ e ∈ t, edgeFactor W z e) *
          (∏ e ∈ insert e₀ s, edgeFactor U z e - ∏ e ∈ insert e₀ s, edgeFactor W z e) =
        (∏ v : V, box v (z v)) *
          (edgeFactor U z e₀ - edgeFactor W z e₀) *
          (∏ e ∈ s, edgeFactor U z e) *
          (∏ e ∈ t, edgeFactor W z e) +
        (∏ v : V, box v (z v)) *
          (∏ e ∈ insert e₀ t, edgeFactor W z e) *
          (∏ e ∈ s, edgeFactor U z e - ∏ e ∈ s, edgeFactor W z e) := by
      intro z
      rw [Finset.prod_insert he₀, Finset.prod_insert he₀, Finset.prod_insert he₀t]
      ring
    have hint1 : Integrable (fun z : V → ℝ =>
        (∏ v : V, box v (z v)) *
          (edgeFactor U z e₀ - edgeFactor W z e₀) *
          (∏ e ∈ s, edgeFactor U z e) *
          (∏ e ∈ t, edgeFactor W z e)) μV := by
      refine Integrable.of_bound
        ((((Finset.measurable_prod Finset.univ fun v _ =>
            (hbox_m v).comp (measurable_pi_apply v)).mul
          ((measurable_edgeFactor U e₀).sub (measurable_edgeFactor W e₀))).mul
          (Finset.measurable_prod s fun e _ => measurable_edgeFactor U e)).mul
          (Finset.measurable_prod t fun e _ => measurable_edgeFactor W e)).aestronglyMeasurable
        2 (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have h1 : |∏ v : V, box v (z v)| ≤ 1 := abs_prod_le_one _ _ (fun v _ => hbox_b v (z v))
      have h2 : |edgeFactor U z e₀ - edgeFactor W z e₀| ≤ 2 := by
        calc |edgeFactor U z e₀ - edgeFactor W z e₀|
            ≤ |edgeFactor U z e₀| + |edgeFactor W z e₀| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (abs_edgeFactor_le_one U z _) (abs_edgeFactor_le_one W z _)
          _ = 2 := by norm_num
      have h3 : |∏ e ∈ s, edgeFactor U z e| ≤ 1 :=
        abs_prod_le_one _ _ (fun e _ => abs_edgeFactor_le_one U z e)
      have h4 : |∏ e ∈ t, edgeFactor W z e| ≤ 1 :=
        abs_prod_le_one _ _ (fun e _ => abs_edgeFactor_le_one W z e)
      have ha1 := abs_nonneg (∏ v : V, box v (z v))
      have ha2 := abs_nonneg (edgeFactor U z e₀ - edgeFactor W z e₀)
      have ha3 := abs_nonneg (∏ e ∈ s, edgeFactor U z e)
      have ha4 := abs_nonneg (∏ e ∈ t, edgeFactor W z e)
      have h12 : |∏ v : V, box v (z v)| * |edgeFactor U z e₀ - edgeFactor W z e₀| ≤ 2 := by
        nlinarith
      have h123 : |∏ v : V, box v (z v)| * |edgeFactor U z e₀ - edgeFactor W z e₀| *
          |∏ e ∈ s, edgeFactor U z e| ≤ 2 := by
        nlinarith
      nlinarith
    have hint2 : Integrable (fun z : V → ℝ =>
        (∏ v : V, box v (z v)) *
          (∏ e ∈ insert e₀ t, edgeFactor W z e) *
          (∏ e ∈ s, edgeFactor U z e - ∏ e ∈ s, edgeFactor W z e)) μV := by
      refine Integrable.of_bound
        (((Finset.measurable_prod Finset.univ fun v _ =>
            (hbox_m v).comp (measurable_pi_apply v)).mul
          (Finset.measurable_prod (insert e₀ t) fun e _ => measurable_edgeFactor W e)).mul
          ((Finset.measurable_prod s fun e _ => measurable_edgeFactor U e).sub
            (Finset.measurable_prod s fun e _ => measurable_edgeFactor W e))).aestronglyMeasurable
        2 (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |∏ v : V, box v (z v)| ≤ 1 := abs_prod_le_one _ _ (fun v _ => hbox_b v (z v))
      have h2 : |∏ e ∈ insert e₀ t, edgeFactor W z e| ≤ 1 :=
        abs_prod_le_one _ _ (fun e _ => abs_edgeFactor_le_one W z e)
      have h3 : |∏ e ∈ s, edgeFactor U z e - ∏ e ∈ s, edgeFactor W z e| ≤ 2 := by
        calc |∏ e ∈ s, edgeFactor U z e - ∏ e ∈ s, edgeFactor W z e|
            ≤ |∏ e ∈ s, edgeFactor U z e| + |∏ e ∈ s, edgeFactor W z e| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add
              (abs_prod_le_one _ _ (fun e _ => abs_edgeFactor_le_one U z e))
              (abs_prod_le_one _ _ (fun e _ => abs_edgeFactor_le_one W z e))
          _ = 2 := by norm_num
      have ha1 := abs_nonneg (∏ v : V, box v (z v))
      have ha2 := abs_nonneg (∏ e ∈ insert e₀ t, edgeFactor W z e)
      have ha3 := abs_nonneg (∏ e ∈ s, edgeFactor U z e - ∏ e ∈ s, edgeFactor W z e)
      have h12 : |∏ v : V, box v (z v)| * |∏ e ∈ insert e₀ t, edgeFactor W z e| ≤ 1 := by
        nlinarith
      nlinarith
    have hsplit_int :
        ∫ z : V → ℝ,
          (∏ v : V, box v (z v)) *
            (∏ e ∈ t, edgeFactor W z e) *
            (∏ e ∈ insert e₀ s, edgeFactor U z e - ∏ e ∈ insert e₀ s, edgeFactor W z e) ∂μV =
        (∫ z : V → ℝ,
          (∏ v : V, box v (z v)) *
            (edgeFactor U z e₀ - edgeFactor W z e₀) *
            (∏ e ∈ s, edgeFactor U z e) *
            (∏ e ∈ t, edgeFactor W z e) ∂μV) +
        (∫ z : V → ℝ,
          (∏ v : V, box v (z v)) *
            (∏ e ∈ insert e₀ t, edgeFactor W z e) *
            (∏ e ∈ s, edgeFactor U z e - ∏ e ∈ s, edgeFactor W z e) ∂μV) := by
      rw [← integral_add hint1 hint2]
      exact integral_congr_ae (Filter.Eventually.of_forall hpoint)
    have hfirst :
        |∫ z : V → ℝ,
          (∏ v : V, box v (z v)) *
            (edgeFactor U z e₀ - edgeFactor W z e₀) *
            (∏ e ∈ s, edgeFactor U z e) *
            (∏ e ∈ t, edgeFactor W z e) ∂μV| ≤ 4 * c := by
      induction e₀ using Sym2.ind with
      | _ u₀ v₀ =>
        have hne : u₀ ≠ v₀ := by
          intro h
          exact hnd0 (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
        exact single_edge_bound U W hrect box hbox_m hbox_b hne s t
          (fun e he hEq => he₀ (hEq ▸ he))
          (fun e he hEq => he₀t (hEq ▸ he))
    have hsecond := ih (insert e₀ t) hnds hdisj'
    rw [hsplit_int, Finset.card_insert_of_notMem he₀]
    push_cast
    calc |(_ : ℝ) + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ 4 * c + 4 * (s.card : ℝ) * c := add_le_add hfirst hsecond
      _ = 4 * ((s.card : ℝ) + 1) * c := by ring

private lemma integral_rootedDensity_eq_pi {V : Type} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [Fintype F.edgeSet] (R : Finset V) (U W : Kernel)
    (B : {v // v ∈ R} → Set ℝ) (hB : ∀ r, MeasurableSet (B r)) :
    ∫ x in Set.pi Set.univ B,
      rootedDensity F R U x - rootedDensity F R W x
      ∂Measure.pi (fun _ => intervalMeasure) =
    ∫ z : V → ℝ,
      (∏ v : V, (if h : v ∈ R then (B ⟨v, h⟩).indicator (fun _ => (1 : ℝ)) (z v) else 1)) *
        (∏ e ∈ F.edgeFinset, edgeFactor U z e - ∏ e ∈ F.edgeFinset, edgeFactor W z e)
      ∂Measure.pi (fun _ => intervalMeasure) := by
  have : IsProbabilityMeasure intervalMeasure := isProbabilityMeasure_intervalMeasure
  set μV : Measure (V → ℝ) := Measure.pi (fun _ : V => intervalMeasure)
  set μR : Measure ({v : V // v ∈ R} → ℝ) := Measure.pi (fun _ => intervalMeasure)
  set μRc : Measure ({v : V // v ∉ R} → ℝ) := Measure.pi (fun _ => intervalMeasure)
  let eR : (V → ℝ) ≃ᵐ (({v : V // v ∈ R} → ℝ) × ({v : V // v ∉ R} → ℝ)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => ℝ) (fun v => v ∈ R)
  have hmpR : MeasurePreserving eR μV (μR.prod μRc) := by
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : V => intervalMeasure) (fun v => v ∈ R)
  let box : V → ℝ → ℝ :=
    fun v a => if h : v ∈ R then (B ⟨v, h⟩).indicator (fun _ => (1 : ℝ)) a else 1
  have hbox_m : ∀ v, Measurable (box v) := fun v => by
    dsimp [box]
    split_ifs with h
    · exact measurable_const.indicator (hB ⟨v, h⟩)
    · exact measurable_const
  have hbox_b : ∀ v a, |box v a| ≤ 1 := fun v a => by
    dsimp [box]
    split_ifs with h
    · by_cases ha : a ∈ B ⟨v, h⟩
      · simp [Set.indicator_of_mem ha]
      · simp [Set.indicator_of_notMem ha]
    · simp
  have hbox_ind : ∀ (x : {v : V // v ∈ R} → ℝ) (y : {v : V // v ∉ R} → ℝ),
      ∏ v : V, box v (eR.symm (x, y) v) =
        (Set.pi Set.univ B).indicator (fun _ => (1 : ℝ)) x := by
    intro x y
    by_cases hx : x ∈ Set.pi Set.univ B
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_eq_one fun v _ => ?_
      dsimp [box]
      split_ifs with hv
      · have hval : eR.symm (x, y) v = x ⟨v, hv⟩ := by
          simp [eR, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hv]
        rw [hval, Set.indicator_of_mem (hx ⟨v, hv⟩ (Set.mem_univ _))]
      · rfl
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      rcases hx with ⟨r, hr⟩
      refine Finset.prod_eq_zero (Finset.mem_univ r.1) ?_
      dsimp [box]
      rw [if_pos r.2]
      have hval : eR.symm (x, y) r.1 = x r := by
        simp [eR, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, r.2]
      rw [hval, Set.indicator_of_notMem hr]
  let G : (V → ℝ) → ℝ := fun z =>
    (∏ v : V, box v (z v)) *
      (∏ e ∈ F.edgeFinset, edgeFactor U z e - ∏ e ∈ F.edgeFinset, edgeFactor W z e)
  have hG_meas : Measurable G :=
    (Finset.measurable_prod Finset.univ fun v _ => (hbox_m v).comp (measurable_pi_apply v)).mul
      ((Finset.measurable_prod F.edgeFinset fun e _ => measurable_edgeFactor U e).sub
        (Finset.measurable_prod F.edgeFinset fun e _ => measurable_edgeFactor W e))
  have hG_int : Integrable (fun p : ({v : V // v ∈ R} → ℝ) × ({v : V // v ∉ R} → ℝ) =>
      G (eR.symm p)) (μR.prod μRc) := by
    refine Integrable.of_bound (hG_meas.comp eR.symm.measurable).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    dsimp [G]
    rw [abs_mul]
    have h1 : |∏ v : V, box v (eR.symm p v)| ≤ 1 :=
      abs_prod_le_one _ _ (fun v _ => hbox_b v _)
    have h2 : |∏ e ∈ F.edgeFinset, edgeFactor U (eR.symm p) e -
        ∏ e ∈ F.edgeFinset, edgeFactor W (eR.symm p) e| ≤ 2 := by
      calc |∏ e ∈ F.edgeFinset, edgeFactor U (eR.symm p) e -
              ∏ e ∈ F.edgeFinset, edgeFactor W (eR.symm p) e|
          ≤ |∏ e ∈ F.edgeFinset, edgeFactor U (eR.symm p) e| +
              |∏ e ∈ F.edgeFinset, edgeFactor W (eR.symm p) e| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add
            (abs_prod_le_one _ _ (fun e _ => abs_edgeFactor_le_one U _ e))
            (abs_prod_le_one _ _ (fun e _ => abs_edgeFactor_le_one W _ e))
        _ = 2 := by norm_num
    nlinarith [abs_nonneg (∏ v : V, box v (eR.symm p v)),
      abs_nonneg (∏ e ∈ F.edgeFinset, edgeFactor U (eR.symm p) e -
        ∏ e ∈ F.edgeFinset, edgeFactor W (eR.symm p) e)]
  have hinner : ∀ x : {v : V // v ∈ R} → ℝ,
      ∫ y : {v : V // v ∉ R} → ℝ, G (eR.symm (x, y)) ∂μRc =
        (Set.pi Set.univ B).indicator (fun x => rootedDensity F R U x - rootedDensity F R W x) x := by
    intro x
    have hEq : (fun y : {v : V // v ∉ R} → ℝ => G (eR.symm (x, y))) =
        fun y => (Set.pi Set.univ B).indicator (fun _ => (1 : ℝ)) x *
          (∏ e ∈ F.edgeFinset, edgeFactor U (eR.symm (x, y)) e -
            ∏ e ∈ F.edgeFinset, edgeFactor W (eR.symm (x, y)) e) := by
      funext y
      dsimp [G]
      rw [hbox_ind x y]
    rw [hEq, integral_const_mul]
    have hmeas_y : Measurable (fun y : {v : V // v ∉ R} → ℝ => eR.symm (x, y)) :=
      eR.symm.measurable.comp (measurable_const.prodMk measurable_id)
    have hintU : Integrable (fun y : {v : V // v ∉ R} → ℝ =>
        ∏ e ∈ F.edgeFinset, edgeFactor U (eR.symm (x, y)) e) μRc :=
      Integrable.of_bound
        ((Finset.measurable_prod F.edgeFinset fun e _ => measurable_edgeFactor U e).comp
          hmeas_y).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]
          exact abs_prod_le_one _ _ (fun e _ => abs_edgeFactor_le_one U _ e))
    have hintW : Integrable (fun y : {v : V // v ∉ R} → ℝ =>
        ∏ e ∈ F.edgeFinset, edgeFactor W (eR.symm (x, y)) e) μRc :=
      Integrable.of_bound
        ((Finset.measurable_prod F.edgeFinset fun e _ => measurable_edgeFactor W e).comp
          hmeas_y).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]
          exact abs_prod_le_one _ _ (fun e _ => abs_edgeFactor_le_one W _ e))
    rw [integral_sub hintU hintW]
    by_cases hx : x ∈ Set.pi Set.univ B
    · simp [Set.indicator_of_mem hx, rootedDensity, eR, μRc]
    · simp [Set.indicator_of_notMem hx]
  have hpiB : MeasurableSet (Set.pi Set.univ B) :=
    MeasurableSet.univ_pi hB
  calc ∫ x in Set.pi Set.univ B, rootedDensity F R U x - rootedDensity F R W x ∂μR
      = ∫ x, (Set.pi Set.univ B).indicator
          (fun x => rootedDensity F R U x - rootedDensity F R W x) x ∂μR :=
        (integral_indicator hpiB).symm
    _ = ∫ x, (∫ y, G (eR.symm (x, y)) ∂μRc) ∂μR := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => (hinner x).symm)
    _ = ∫ p, G (eR.symm p) ∂(μR.prod μRc) :=
        (integral_prod (fun p => G (eR.symm p)) hG_int).symm
    _ = ∫ z, G (eR.symm (eR z)) ∂μV :=
        (hmpR.integral_comp' (g := fun p => G (eR.symm p))).symm
    _ = ∫ z, G z ∂μV := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => by simp)

end OMA.P_mo_407316

theorem OMA.solution : type_of% @OMA.S_mo_407316.main := by
  intro V _ _ F _ R _ U W c hrect B hB
  rw [OMA.P_mo_407316.integral_rootedDensity_eq_pi F R U W B hB]
  let box : V → ℝ → ℝ :=
    fun v a => if h : v ∈ R then (B ⟨v, h⟩).indicator (fun _ => (1 : ℝ)) a else 1
  have hbox_m : ∀ v, Measurable (box v) := fun v => by
    dsimp [box]
    split_ifs with h
    · exact measurable_const.indicator (hB ⟨v, h⟩)
    · exact measurable_const
  have hbox_b : ∀ v a, |box v a| ≤ 1 := fun v a => by
    dsimp [box]
    split_ifs with h
    · by_cases ha : a ∈ B ⟨v, h⟩
      · simp [Set.indicator_of_mem ha]
      · simp [Set.indicator_of_notMem ha]
    · simp
  have htele := OMA.P_mo_407316.telescope_bound U W hrect box hbox_m hbox_b
    F.edgeFinset ∅
    (fun e he => F.not_isDiag_of_mem_edgeSet (F.mem_edgeFinset.mp he))
    (Finset.disjoint_empty_right _)
  simpa [box] using htele
