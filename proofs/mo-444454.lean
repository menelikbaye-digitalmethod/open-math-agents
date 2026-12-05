import OMAStatements.S_mo_444454
import Mathlib

namespace MO444454
open Real Set Filter Topology

/-- the opening width near `x = 0` -/
noncomputable def h (n : ℕ) (x : ℝ) : ℝ := max 0 (1 - n * x)

/-- the damped sine curve `(1 - h) sin (1/x)` -/
noncomputable def m (n : ℕ) (x : ℝ) : ℝ := (1 - h n x) * sin x⁻¹

lemma h_cont (n : ℕ) : Continuous (h n) :=
  continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))

lemma h_nonneg (n : ℕ) (x : ℝ) : 0 ≤ h n x := le_max_left _ _

lemma h_le_one (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : h n x ≤ 1 :=
  max_le zero_le_one (by have : (0 : ℝ) ≤ n * x := by positivity
                         linarith)

lemma one_sub_h_bound (n : ℕ) (y : ℝ) : |1 - h n y| ≤ n * |y| := by
  simpa [h, max_comm, abs_mul] using
    abs_max_sub_max_le_abs (1 : ℝ) (1 - n * y) 0

lemma m_cont (n : ℕ) : Continuous (m n) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have h0 : m n 0 = 0 := by simp [m, h]
    rw [ContinuousAt, h0]
    apply squeeze_zero_norm (a := fun y : ℝ => (n : ℝ) * |y|)
    · intro y
      rw [Real.norm_eq_abs, m, abs_mul]
      have := one_sub_h_bound n y
      have := abs_sin_le_one y⁻¹
      nlinarith [abs_nonneg (1 - h n y), abs_nonneg (sin y⁻¹)]
    · have : Tendsto (fun y : ℝ => (n : ℝ) * |y|) (𝓝 0) (𝓝 ((n : ℝ) * |0|)) :=
        (continuous_const.mul continuous_abs).tendsto 0
      simpa using this
  · exact ((continuous_const.sub (h_cont n)).continuousAt).mul
      ((continuous_sin.continuousAt).comp (continuousAt_inv₀ hx))

lemma m_abs_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : |m n x| ≤ 1 := by
  rw [m, abs_mul]
  have h1 := h_nonneg n x
  have h2 := h_le_one n hx
  have h3 := abs_sin_le_one x⁻¹
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - h n x)]
  nlinarith [abs_nonneg (sin x⁻¹)]

/-- the compact sets: a thickening of the closed topologist's sine curve near `x = 0` -/
def S (n : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ m n p.1 - h n p.1 ≤ p.2 ∧ p.2 ≤ m n p.1 + h n p.1}

lemma S_closed (n : ℕ) : IsClosed (S n) := by
  have c1 : Continuous fun p : ℝ × ℝ => m n p.1 := (m_cont n).comp continuous_fst
  have c2 : Continuous fun p : ℝ × ℝ => h n p.1 := (h_cont n).comp continuous_fst
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le (c1.sub c2) continuous_snd).inter (isClosed_le continuous_snd (c1.add c2))))

lemma S_compact (n : ℕ) : IsCompact (S n) := by
  apply (isCompact_Icc.prod (isCompact_Icc (a := (-2 : ℝ)) (b := 2))).of_isClosed_subset (S_closed n)
  rintro ⟨x, y⟩ ⟨h0, h1, h2, h3⟩
  have hm := abs_le.mp (m_abs_le n h0)
  have hh := h_le_one n h0
  exact ⟨⟨h0, h1⟩, ⟨by linarith, by linarith⟩⟩

lemma S_mono (n : ℕ) : S (n + 1) ⊆ S n := by
  rintro ⟨x, y⟩ ⟨h0, h1, h2, h3⟩
  have hle : h (n + 1) x ≤ h n x := by
    unfold h; push_cast
    exact max_le_max le_rfl (by nlinarith)
  refine ⟨h0, h1, ?_, ?_⟩ <;> simp only [m] at h2 h3 ⊢
  · nlinarith [neg_one_le_sin x⁻¹]
  · nlinarith [sin_le_one x⁻¹]

/-- points of the sine curve lie in every `S n` -/
lemma curve_mem (n : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (x, sin x⁻¹) ∈ S n := by
  refine ⟨h0, h1, ?_, ?_⟩ <;> simp only [m]
  · have := h_nonneg n x; have := neg_one_le_sin x⁻¹; nlinarith
  · have := h_nonneg n x; have := sin_le_one x⁻¹; nlinarith

lemma origin_mem (n : ℕ) : ((0 : ℝ), (0 : ℝ)) ∈ S n := by
  refine ⟨le_rfl, zero_le_one, ?_, ?_⟩ <;> simp [m, h]

/-- the contraction of `S n` to the origin -/
noncomputable def contr (n : ℕ) : ContinuousMap.Homotopy (ContinuousMap.id (S n))
    (ContinuousMap.const (S n) ⟨(0, 0), origin_mem n⟩) where
  toFun q := ⟨((1 - (q.1 : ℝ)) * (q.2 : ℝ × ℝ).1,
      max (m n ((1 - (q.1 : ℝ)) * (q.2 : ℝ × ℝ).1) - h n ((1 - (q.1 : ℝ)) * (q.2 : ℝ × ℝ).1))
        (min ((1 - (q.1 : ℝ)) * (q.2 : ℝ × ℝ).2)
          (m n ((1 - (q.1 : ℝ)) * (q.2 : ℝ × ℝ).1) + h n ((1 - (q.1 : ℝ)) * (q.2 : ℝ × ℝ).1)))), by
      obtain ⟨⟨t, ht0, ht1⟩, ⟨⟨x, y⟩, hx0, hx1, _, _⟩⟩ := q
      simp only
      refine ⟨by nlinarith, by nlinarith, le_max_left _ _, max_le ?_ (min_le_right _ _)⟩
      have := h_nonneg n ((1 - t) * x)
      linarith⟩
  continuous_toFun := by
    have hm := m_cont n
    have hh := h_cont n
    fun_prop
  map_zero_left p := by
    obtain ⟨⟨x, y⟩, _, _, h2, h3⟩ := p
    apply Subtype.ext
    simp only [Set.Icc.coe_zero, sub_zero, one_mul, ContinuousMap.id_apply]
    rw [min_eq_left h3, max_eq_right h2]
  map_one_left p := by
    apply Subtype.ext
    simp [m, h]

instance (n : ℕ) : ContractibleSpace (S n) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨_, ⟨contr n⟩⟩

/-- points of `⋂ S n` with positive abscissa lie on the sine curve -/
lemma inter_curve {p : ℝ × ℝ} (hp : p ∈ ⋂ n, S n) (hx : 0 < p.1) : p.2 = sin p.1⁻¹ := by
  obtain ⟨k, hk⟩ := exists_nat_gt p.1⁻¹
  have hk' : 1 ≤ (k : ℝ) * p.1 := by
    have := (inv_lt_iff_one_lt_mul₀ hx).mp hk
    linarith
  have hS := mem_iInter.mp hp k
  have h0 : h k p.1 = 0 := max_eq_left (by linarith)
  obtain ⟨_, _, h2, h3⟩ := hS
  simp only [m, h0, sub_zero, one_mul, add_zero] at h2 h3
  linarith

lemma sin_up (k : ℕ) : sin (π / 2 + k * (2 * π)) = 1 := by
  rw [sin_add_nat_mul_two_pi, sin_pi_div_two]

lemma sin_down (k : ℕ) : sin (π / 2 + π + k * (2 * π)) = -1 := by
  rw [sin_add_nat_mul_two_pi, sin_add_pi, sin_pi_div_two]

theorem not_path (T : Set (ℝ × ℝ)) (hT : ∀ p ∈ T, 0 ≤ p.1 ∧ (0 < p.1 → p.2 = sin p.1⁻¹))
    (p0 p1 : T) (hp0 : (p0 : ℝ × ℝ).1 = 0) (hp1 : (p1 : ℝ × ℝ).1 = 1) (γ : Path p0 p1) : False := by
  set X : ℝ → ℝ := fun s => (γ.extend s : ℝ × ℝ).1 with hXdef
  set Y : ℝ → ℝ := fun s => (γ.extend s : ℝ × ℝ).2 with hYdef
  have cX : Continuous X := continuous_fst.comp (continuous_subtype_val.comp γ.continuous_extend)
  have cY : Continuous Y := continuous_snd.comp (continuous_subtype_val.comp γ.continuous_extend)
  have hX0 : X 0 = 0 := by simp [X, hp0]
  have hX1 : X 1 = 1 := by simp [X, hp1]
  have hXnn : ∀ s, 0 ≤ X s := fun s => (hT _ (γ.extend s).2).1
  have hcurve : ∀ s, 0 < X s → Y s = sin (X s)⁻¹ := fun s hs => (hT _ (γ.extend s).2).2 hs
  set A : Set ℝ := Icc 0 1 ∩ X ⁻¹' {0} with hA
  have hAc : IsClosed A := isClosed_Icc.inter (isClosed_singleton.preimage cX)
  have hAne : A.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, hX0⟩
  have hAb : BddAbove A := ⟨1, fun s hs => hs.1.2⟩
  set t0 := sSup A
  have ht0 : t0 ∈ A := hAc.csSup_mem hAne hAb
  have ht0le : t0 ≤ 1 := ht0.1.2
  have ht0lt : t0 < 1 := by
    rcases lt_or_eq_of_le ht0le with h | h
    · exact h
    · exfalso; have := ht0.2; simp only [mem_preimage, mem_singleton_iff] at this
      rw [h, hX1] at this; norm_num at this
  have hpos : ∀ s, t0 < s → s ≤ 1 → 0 < X s := by
    intro s hs hs1
    rcases lt_or_eq_of_le (hXnn s) with h | h
    · exact h
    · exfalso
      have : s ∈ A := ⟨⟨by linarith [ht0.1.1], hs1⟩, h.symm⟩
      have := le_csSup hAb this
      linarith
  obtain ⟨δ, hδ, hδY⟩ := Metric.continuousAt_iff.mp (cY.continuousAt (x := t0)) (1 / 2) (by norm_num)
  set t1 := min (t0 + δ / 2) 1
  have ht01 : t0 < t1 := lt_min (by linarith) ht0lt
  have ht11 : t1 ≤ 1 := min_le_right _ _
  have ht1d : t1 ≤ t0 + δ / 2 := min_le_left _ _
  set a := X t1
  have ha : 0 < a := hpos t1 ht01 ht11
  obtain ⟨k, hk⟩ := exists_nat_gt (a⁻¹ / (2 * π))
  have hk' : a⁻¹ < k * (2 * π) := by
    rw [div_lt_iff₀ (by positivity)] at hk; linarith
  have hpi := pi_pos
  -- the abscissa `X` takes the values `u` and `v` between `t0` and `t1`
  have hit : ∀ w : ℝ, a⁻¹ < w → ∃ s, t0 < s ∧ s ≤ t1 ∧ X s = w⁻¹ := by
    intro w hw
    have hwpos : 0 < w := lt_trans (inv_pos.mpr ha) hw
    have hwa : w⁻¹ < a := by
      rw [inv_lt_comm₀ hwpos ha]; exact hw
    obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := intermediate_value_Icc ht01.le cX.continuousOn
      (show w⁻¹ ∈ Icc (X t0) (X t1) from ⟨by rw [ht0.2]; positivity, hwa.le⟩)
    refine ⟨s, lt_of_le_of_ne hs0 ?_, hs1, hs⟩
    rintro rfl
    have : X t0 = 0 := ht0.2
    rw [this] at hs
    exact (inv_pos.mpr hwpos).ne' hs.symm
  obtain ⟨s1, hs1a, hs1b, hs1X⟩ := hit (π / 2 + k * (2 * π)) (by linarith)
  obtain ⟨s2, hs2a, hs2b, hs2X⟩ := hit (π / 2 + π + k * (2 * π)) (by linarith)
  have hY1 : Y s1 = 1 := by
    rw [hcurve s1 (hpos s1 hs1a (hs1b.trans ht11)), hs1X, inv_inv, sin_up]
  have hY2 : Y s2 = -1 := by
    rw [hcurve s2 (hpos s2 hs2a (hs2b.trans ht11)), hs2X, inv_inv, sin_down]
  have d1 := hδY (x := s1) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have d2 := hδY (x := s2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, hY1] at d1
  rw [Real.dist_eq, hY2] at d2
  have := abs_sub_abs_le_abs_sub (1 - Y t0) (-1 - Y t0)
  rw [abs_lt] at d1 d2
  linarith [d1.1, d1.2, d2.1, d2.2]

theorem disproof : ¬ (type_of% @OMA.S_mo_444454.main) := by
  intro hmain
  have hsc := hmain S S_compact (fun n => inferInstance) S_mono
  have hT : ∀ p ∈ (⋂ n, S n), 0 ≤ p.1 ∧ (0 < p.1 → p.2 = sin p.1⁻¹) := fun p hp =>
    ⟨(mem_iInter.mp hp 0).1, fun hx => inter_curve hp hx⟩
  let p0 : (⋂ n, S n : Set (ℝ × ℝ)) := ⟨(0, 0), mem_iInter.mpr origin_mem⟩
  let p1 : (⋂ n, S n : Set (ℝ × ℝ)) :=
    ⟨(1, sin 1⁻¹), mem_iInter.mpr fun n => curve_mem n zero_le_one le_rfl⟩
  exact not_path _ hT p0 p1 rfl rfl (PathConnectedSpace.somePath p0 p1)

end MO444454

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444454.main) := MO444454.disproof
