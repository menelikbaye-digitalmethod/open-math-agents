import OMAStatements.S_mo_242355

open MeasureTheory OMA.S_mo_242355

namespace OMA.P_mo_242355

private lemma densityOne_nonneg (A : Set ℝ) (x : ℝ) : 0 ≤ densityOne A x :=
  Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr ENNReal.toReal_nonneg) x

private lemma densityOne_symm (A : Set ℝ) (hAsym : ∀ x, x ∈ A → -x ∈ A) (x : ℝ) :
    densityOne A (-x) = densityOne A x := by
  have hx : -x ∈ A ↔ x ∈ A := ⟨fun h => by simpa using hAsym (-x) h, hAsym x⟩
  unfold densityOne
  by_cases h : x ∈ A
  · rw [Set.indicator_of_mem (hx.mpr h), Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem (mt hx.mp h), Set.indicator_of_notMem h]

private lemma densityOne_le (A : Set ℝ) (x : ℝ) : densityOne A x ≤ (volume A).toReal⁻¹ :=
  Set.indicator_le' (fun _ _ => le_rfl) (fun _ _ => inv_nonneg.mpr ENNReal.toReal_nonneg) x

private lemma densityOne_supp (A : Set ℝ) (hAsub : A ⊆ Set.Icc (-1 : ℝ) 1) {x : ℝ}
    (hx : x ∉ Set.Icc (-1 : ℝ) 1) : densityOne A x = 0 :=
  Set.indicator_of_notMem (fun h => hx (hAsub h)) _

private lemma densityOne_props (A : Set ℝ) (hAm : MeasurableSet A)
    (hAsub : A ⊆ Set.Icc (-1 : ℝ) 1) (hApos : 0 < (volume A).toReal) :
    StronglyMeasurable (densityOne A) ∧ Integrable (densityOne A) ∧
      (∫ x, densityOne A x = 1) := by
  have hA_ne_top : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono hAsub)
  have hsm : StronglyMeasurable (densityOne A) := stronglyMeasurable_const.indicator hAm
  have hint : Integrable (densityOne A) :=
    (integrableOn_const hA_ne_top).integrable_indicator hAm
  have hvol : ∫ x, densityOne A x = 1 := by
    rw [densityOne, integral_indicator hAm, setIntegral_const, smul_eq_mul,
      Measure.real_def, mul_inv_cancel₀ hApos.ne']
  exact ⟨hsm, hint, hvol⟩

private lemma density_props (A : Set ℝ) (hAm : MeasurableSet A)
    (hAsub : A ⊆ Set.Icc (-1 : ℝ) 1) (hApos : 0 < (volume A).toReal) :
    ∀ n : ℕ, StronglyMeasurable (density A (n + 1)) ∧
      (∀ x, 0 ≤ density A (n + 1) x) ∧
      (∀ x, density A (n + 1) x ≤ (volume A).toReal⁻¹) ∧
      (∀ x, x ∉ Set.Icc (-(n + 1 : ℝ)) (n + 1) → density A (n + 1) x = 0) ∧
      Integrable (density A (n + 1)) ∧
      (∫ x, density A (n + 1) x = 1) := by
  obtain ⟨hsm1, hint1, hvol1⟩ := densityOne_props A hAm hAsub hApos
  intro n
  induction n with
  | zero =>
    refine ⟨hsm1, densityOne_nonneg A, densityOne_le A, ?_, hint1, hvol1⟩
    intro x hx
    exact densityOne_supp A hAsub (by simpa using hx)
  | succ n ih =>
    rcases ih with ⟨hsmn, hnn, hlen, hsuppn, hintn, hvoln⟩
    have hsm_prod : StronglyMeasurable (fun p : ℝ × ℝ =>
        density A (n + 1) p.2 * densityOne A (p.1 - p.2)) :=
      (hsmn.comp_measurable measurable_snd).mul (hsm1.comp_measurable measurable_sub)
    have hsm : StronglyMeasurable (density A (n + 2)) := hsm_prod.integral_prod_right'
    have hnn' : ∀ x, 0 ≤ density A (n + 2) x := fun x =>
      integral_nonneg fun y => mul_nonneg (hnn y) (densityOne_nonneg A (x - y))
    have hsupp' : ∀ x, x ∉ Set.Icc (-((n + 1 : ℕ) + 1 : ℝ)) ((n + 1 : ℕ) + 1) →
        density A (n + 2) x = 0 := by
      intro x hx
      have hzero : ∀ y, density A (n + 1) y * densityOne A (x - y) = 0 := by
        intro y
        by_cases hy : y ∈ Set.Icc (-(n + 1 : ℝ)) (n + 1)
        · have hxy : x - y ∉ Set.Icc (-1 : ℝ) 1 := by
            intro hxy
            apply hx
            simp only [Set.mem_Icc] at hy hxy ⊢
            push_cast
            constructor <;> linarith
          rw [densityOne_supp A hAsub hxy, mul_zero]
        · rw [hsuppn y hy, zero_mul]
      simp [density, hzero]
    have hle' : ∀ x, density A (n + 2) x ≤ (volume A).toReal⁻¹ := by
      intro x
      have hint_y : Integrable (fun y => density A (n + 1) y * densityOne A (x - y)) := by
        refine (hintn.mul_const (volume A).toReal⁻¹).mono'
          ((hsm_prod.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hnn y) (densityOne_nonneg A (x - y)))]
        exact mul_le_mul_of_nonneg_left (densityOne_le A (x - y)) (hnn y)
      calc density A (n + 2) x
          ≤ ∫ y, density A (n + 1) y * (volume A).toReal⁻¹ :=
            integral_mono hint_y (hintn.mul_const _) fun y =>
              mul_le_mul_of_nonneg_left (densityOne_le A (x - y)) (hnn y)
        _ = (∫ y, density A (n + 1) y) * (volume A).toReal⁻¹ := integral_mul_const _ _
        _ = (volume A).toReal⁻¹ := by rw [hvoln, one_mul]
    have hint_box : Integrable (Set.Icc (-((n + 1 : ℕ) + 1 : ℝ)) ((n + 1 : ℕ) + 1) |>.indicator
        fun _ => (volume A).toReal⁻¹) := by
      refine (integrableOn_const ?_).integrable_indicator measurableSet_Icc
      simp [Real.volume_Icc]
    have hint' : Integrable (density A (n + 2)) := by
      refine hint_box.mono' hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (hnn' x)]
      by_cases hx : x ∈ Set.Icc (-((n + 1 : ℕ) + 1 : ℝ)) ((n + 1 : ℕ) + 1)
      · rw [Set.indicator_of_mem hx]
        exact hle' x
      · rw [Set.indicator_of_notMem hx, hsupp' x hx]
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        density A (n + 1) p.2 * densityOne A (p.1 - p.2)) (volume.prod volume) := by
      refine (integrable_prod_iff' hsm_prod.aestronglyMeasurable).mpr ⟨?_, ?_⟩
      · filter_upwards with y
        have h1 : Integrable (fun x => densityOne A (x - y)) := hint1.comp_sub_right y
        simpa [mul_comm] using h1.const_mul (density A (n + 1) y)
      · have hnorm : (fun y => ∫ x, ‖density A (n + 1) y * densityOne A (x - y)‖) =
            density A (n + 1) := by
          ext y
          have hnn_xy : ∀ x, 0 ≤ density A (n + 1) y * densityOne A (x - y) := fun x =>
            mul_nonneg (hnn y) (densityOne_nonneg A (x - y))
          simp_rw [Real.norm_of_nonneg (hnn_xy _), integral_const_mul,
            integral_sub_right_eq_self (densityOne A) y, hvol1, mul_one]
        rw [hnorm]
        exact hintn
    have hvol' : ∫ x, density A (n + 2) x = 1 := by
      change ∫ x, ∫ y, density A (n + 1) y * densityOne A (x - y) = 1
      rw [integral_integral_swap hprod_int]
      simp_rw [integral_const_mul, integral_sub_right_eq_self (densityOne A), hvol1, mul_one]
      exact hvoln
    exact ⟨hsm, hnn', hle', hsupp', hint', hvol'⟩

private lemma density_symm (A : Set ℝ) (hAsym : ∀ x, x ∈ A → -x ∈ A) :
    ∀ n x, density A (n + 1) (-x) = density A (n + 1) x := by
  intro n
  induction n with
  | zero => exact densityOne_symm A hAsym
  | succ n ih =>
    intro x
    change (∫ y, density A (n + 1) y * densityOne A (-x - y)) =
      ∫ y, density A (n + 1) y * densityOne A (x - y)
    rw [← integral_neg_eq_self (fun y => density A (n + 1) y * densityOne A (-x - y))]
    congr 1
    ext y
    rw [ih y, show -x - -y = -(x - y) by ring, densityOne_symm A hAsym (x - y)]

private lemma density_assoc (A : Set ℝ) (hAm : MeasurableSet A)
    (hAsub : A ⊆ Set.Icc (-1 : ℝ) 1) (hApos : 0 < (volume A).toReal) :
    ∀ n m x, density A (m + n + 2) x = ∫ y, density A (m + 1) y * density A (n + 1) (x - y) := by
  obtain ⟨hsm1, hint1, _⟩ := densityOne_props A hAm hAsub hApos
  intro n
  induction n with
  | zero =>
    intro m x
    rfl
  | succ n ih =>
    intro m x
    have hm := density_props A hAm hAsub hApos m
    have hn := density_props A hAm hAsub hApos n
    have hmn := density_props A hAm hAsub hApos (m + n + 1)
    change (∫ z, density A (m + n + 2) z * densityOne A (x - z)) =
      ∫ y, density A (m + 1) y * ∫ z, density A (n + 1) z * densityOne A (x - y - z)
    have hrew : ∀ z, density A (m + n + 2) z * densityOne A (x - z) =
        ∫ y, density A (m + 1) y * (density A (n + 1) (z - y) * densityOne A (x - z)) := by
      intro z
      rw [ih m z, ← integral_mul_const]
      congr 1
      ext y
      ring
    simp_rw [hrew]
    have hsm_f : StronglyMeasurable (fun p : ℝ × ℝ =>
        density A (m + 1) p.2 * (density A (n + 1) (p.1 - p.2) * densityOne A (x - p.1))) :=
      (hm.1.comp_measurable measurable_snd).mul
        ((hn.1.comp_measurable measurable_sub).mul
          (hsm1.comp_measurable (measurable_const.sub measurable_fst)))
    have hdom : Integrable (fun p : ℝ × ℝ =>
        ((volume A).toReal⁻¹ * densityOne A (x - p.1)) * density A (m + 1) p.2)
        (volume.prod volume) :=
      ((hint1.comp_sub_left x).const_mul _).mul_prod hm.2.2.2.2.1
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        density A (m + 1) p.2 * (density A (n + 1) (p.1 - p.2) * densityOne A (x - p.1)))
        (volume.prod volume) := by
      refine hdom.mono' hsm_f.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
      have hm0 := hm.2.1 p.2
      have hn0 := hn.2.1 (p.1 - p.2)
      have h10 := densityOne_nonneg A (x - p.1)
      rw [Real.norm_of_nonneg (mul_nonneg hm0 (mul_nonneg hn0 h10))]
      calc density A (m + 1) p.2 * (density A (n + 1) (p.1 - p.2) * densityOne A (x - p.1))
          ≤ density A (m + 1) p.2 * ((volume A).toReal⁻¹ * densityOne A (x - p.1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hn.2.2.1 _) h10) hm0
        _ = ((volume A).toReal⁻¹ * densityOne A (x - p.1)) * density A (m + 1) p.2 := by ring
    rw [integral_integral_swap hprod_int]
    congr 1
    ext y
    rw [integral_const_mul]
    congr 1
    rw [← integral_sub_right_eq_self
      (fun a => density A (n + 1) a * densityOne A (x - y - a)) y]
    congr 1
    ext a
    rw [show x - y - (a - y) = x - a by ring]

end OMA.P_mo_242355

open OMA.P_mo_242355

theorem OMA.solution : type_of% @OMA.S_mo_242355.main := by
  constructor
  · intro A hAm hAsub hAsym hApos
    have hp := density_props A hAm hAsub hApos
    constructor
    · change (∫ y, densityOne A y * densityOne A (0 - y)) = (volume A).toReal⁻¹
      have hmul : ∀ y, densityOne A y * densityOne A (0 - y) =
          (volume A).toReal⁻¹ * densityOne A y := by
        intro y
        rw [zero_sub, densityOne_symm A hAsym]
        unfold densityOne
        by_cases hy : y ∈ A
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy, zero_mul, mul_zero]
      simp_rw [hmul, integral_const_mul]
      change (volume A).toReal⁻¹ * ∫ y, density A 1 y = (volume A).toReal⁻¹
      rw [(hp 0).2.2.2.2.2, mul_one]
    · intro k hk
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hk_pos : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) := by positivity
      have h2k : 2 * (n + 1) = n + n + 2 := by ring
      rw [h2k, density_assoc A hAm hAsub hApos n n 0]
      have hsq : (fun y => density A (n + 1) y * density A (n + 1) (0 - y)) =
          fun y => (density A (n + 1) y) ^ 2 := by
        ext y
        rw [zero_sub, density_symm A hAsym, sq]
      rw [hsq]
      let S : Set ℝ := Set.Icc (-(n + 1 : ℝ)) (n + 1)
      have hS_meas : MeasurableSet S := measurableSet_Icc
      have hS_vol : (volume S).toReal = 2 * ((n + 1 : ℕ) : ℝ) := by
        simp only [S, Real.volume_Icc]
        rw [ENNReal.toReal_ofReal (by linarith [Nat.cast_nonneg (α := ℝ) n])]
        push_cast
        ring
      have hS_ne_top : volume S ≠ ⊤ := by simp [S, Real.volume_Icc]
      have hpn := hp n
      have hint_g : IntegrableOn (density A (n + 1)) S := hpn.2.2.2.2.1.integrableOn
      have hint_g2 : IntegrableOn (fun y => (density A (n + 1) y) ^ 2) S := by
        refine (integrableOn_const (C := (volume A).toReal⁻¹ ^ 2) hS_ne_top).mono'
          (hpn.1.pow 2).aestronglyMeasurable
          (ae_restrict_of_forall_mem hS_meas fun y _ => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hpn.2.1 y) (hpn.2.2.1 y) 2
      have h_int_S : ∫ y in S, density A (n + 1) y = 1 := by
        rw [← integral_indicator hS_meas, ← hpn.2.2.2.2.2]
        congr 1
        ext y
        by_cases hy : y ∈ S
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy, hpn.2.2.2.1 y hy]
      have h_int2_S : ∫ y in S, (density A (n + 1) y) ^ 2 =
          ∫ y, (density A (n + 1) y) ^ 2 := by
        rw [← integral_indicator hS_meas]
        congr 1
        ext y
        by_cases hy : y ∈ S
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy, hpn.2.2.2.1 y hy, zero_pow (by norm_num)]
      let c : ℝ := 1 / (2 * ((n + 1 : ℕ) : ℝ))
      have hint_2cg : IntegrableOn (fun y => 2 * c * density A (n + 1) y) S volume :=
        hint_g.const_mul (2 * c)
      have hint_c2 : IntegrableOn (fun _ : ℝ => c ^ 2) S volume := integrableOn_const hS_ne_top
      have h_nonneg : 0 ≤ ∫ y in S, (density A (n + 1) y - c) ^ 2 :=
        setIntegral_nonneg hS_meas fun y _ => sq_nonneg _
      have hexp : ∫ y in S, (density A (n + 1) y - c) ^ 2 =
          (∫ y in S, (density A (n + 1) y) ^ 2) -
            (∫ y in S, 2 * c * density A (n + 1) y) +
            (∫ y in S, c ^ 2) := by
        have hsub : ∫ y in S, (density A (n + 1) y - c) ^ 2 =
            ∫ y in S, (density A (n + 1) y ^ 2 - 2 * c * density A (n + 1) y) + c ^ 2 :=
          setIntegral_congr_fun hS_meas fun y _ => by ring
        have h12 : IntegrableOn (fun y => density A (n + 1) y ^ 2 - 2 * c * density A (n + 1) y) S :=
          hint_g2.sub hint_2cg
        have hadd : ∫ y in S, (density A (n + 1) y ^ 2 - 2 * c * density A (n + 1) y) + c ^ 2 =
            (∫ y in S, density A (n + 1) y ^ 2 - 2 * c * density A (n + 1) y) + ∫ y in S, c ^ 2 :=
          integral_add h12 hint_c2
        have hsub2 : ∫ y in S, density A (n + 1) y ^ 2 - 2 * c * density A (n + 1) y =
            (∫ y in S, density A (n + 1) y ^ 2) - ∫ y in S, 2 * c * density A (n + 1) y :=
          integral_sub hint_g2 hint_2cg
        rw [hsub, hadd, hsub2]
      rw [hexp, integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def,
        hS_vol, h_int_S, h_int2_S] at h_nonneg
      have hcalc : (1 : ℝ) / (2 * ((n : ℝ) + 1)) = 2 * c * 1 - 2 * ((n : ℝ) + 1) * c ^ 2 := by
        dsimp [c]
        push_cast
        field_simp
        ring
      push_cast at h_nonneg ⊢
      linarith
  · let A : Set ℝ := Set.Icc (-1 : ℝ) (-7 / 8) ∪ Set.Icc (7 / 8 : ℝ) 1
    have hAm : MeasurableSet A := measurableSet_Icc.union measurableSet_Icc
    have hAsub : A ⊆ Set.Icc (-1 : ℝ) 1 := by
      intro x hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hAsym : ∀ x, x ∈ A → -x ∈ A := by
      intro x hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; exact ⟨by linarith, by linarith⟩
      · left; exact ⟨by linarith, by linarith⟩
    have hdisj : Disjoint (Set.Icc (-1 : ℝ) (-7 / 8)) (Set.Icc (7 / 8 : ℝ) 1) := by
      rw [Set.disjoint_iff]
      intro x ⟨⟨_, h2⟩, ⟨h3, _⟩⟩
      linarith
    have hvol : (volume A).toReal = 1 / 4 := by
      rw [show A = Set.Icc (-1 : ℝ) (-7 / 8) ∪ Set.Icc (7 / 8 : ℝ) 1 from rfl,
        measure_union hdisj measurableSet_Icc, ENNReal.toReal_add (by simp [Real.volume_Icc])
          (by simp [Real.volume_Icc])]
      simp [Real.volume_Icc]
      norm_num
    have h0 : 0 ∉ A := by
      rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith
    have hg1 : density A 1 0 = 0 := by
      change densityOne A 0 = 0
      exact Set.indicator_of_notMem h0 _
    have hg3 : density A 3 0 = 0 := by
      change (∫ y, (∫ z, densityOne A z * densityOne A (y - z)) * densityOne A (0 - y)) = 0
      have hzero : ∀ y z : ℝ,
          densityOne A z * densityOne A (y - z) * densityOne A (-y) = 0 := by
        intro y z
        by_cases hz : z ∈ A
        · by_cases hyz : y - z ∈ A
          · by_cases hy : -y ∈ A
            · exfalso
              rcases hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩ <;>
                rcases hyz with ⟨hyz1, hyz2⟩ | ⟨hyz1, hyz2⟩ <;>
                rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
                linarith
            · rw [densityOne, Set.indicator_of_notMem hy, mul_zero]
          · rw [densityOne, Set.indicator_of_notMem hyz, mul_zero, zero_mul]
        · rw [densityOne, Set.indicator_of_notMem hz, zero_mul, zero_mul]
      have houter : ∀ y : ℝ,
          (∫ z, densityOne A z * densityOne A (y - z)) * densityOne A (-y) = 0 := by
        intro y
        rw [← integral_mul_const]
        simp_rw [hzero y]
        simp
      simp_rw [zero_sub, houter]
      simp
    exact ⟨A, hAm, hAsub, hAsym, hvol, hg1, hg3⟩
