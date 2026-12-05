import OMAStatements.S_mo_70622

namespace OMA.A_mo_70622

open scoped RealInnerProductSpace

private lemma norm_sq_combo_ge (t : Finset (EuclideanSpace ℝ (Fin 3)))
    (ht : ∀ x ∈ t, ‖x‖ = 1) (c : ℝ) (hc1 : c ≤ 1)
    (hpair : ∀ x ∈ t, ∀ y ∈ t, c ≤ inner ℝ x y) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hw0 : ∀ x ∈ t, 0 ≤ w x) (hw1 : ∑ x ∈ t, w x = 1) (k : ℝ) (hk0 : 0 < k)
    (hcard : (t.card : ℝ) ≤ k) :
    (1 + (k - 1) * c) / k ≤ ‖∑ x ∈ t, w x • x‖ ^ 2 := by
  classical
  have hnorm_sq :
      ‖∑ x ∈ t, w x • x‖ ^ 2 = ∑ x ∈ t, ∑ y ∈ t, w x * w y * inner ℝ x y := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    simp_rw [Finset.mul_sum, real_inner_comm, mul_assoc]
  have hdiag :
      ∑ x ∈ t, ∑ y ∈ t, w x * w y * (if x = y then 1 else c) =
        (1 - c) * ∑ x ∈ t, w x ^ 2 + c := by
    have hc_sum : ∑ x ∈ t, ∑ y ∈ t, w x * w y * c = c := by
      calc
        ∑ x ∈ t, ∑ y ∈ t, w x * w y * c
            = (∑ x ∈ t, ∑ y ∈ t, w x * w y) * c := by simp_rw [← Finset.sum_mul]
        _ = (∑ x ∈ t, w x) * (∑ y ∈ t, w y) * c := by rw [Finset.sum_mul_sum]
        _ = c := by rw [hw1]; ring
    have hsplit :
        ∑ x ∈ t, ∑ y ∈ t, w x * w y * (if x = y then 1 else c) =
          ∑ x ∈ t, ∑ y ∈ t, (w x * w y * c + if x = y then (1 - c) * (w x * w y) else 0) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    simp_rw [Finset.sum_add_distrib]
    rw [hc_sum]
    have hdiag2 :
        ∑ x ∈ t, ∑ y ∈ t, (if x = y then (1 - c) * (w x * w y) else 0) =
          (1 - c) * ∑ x ∈ t, w x ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_ite_eq, if_pos hx]
      ring
    rw [hdiag2]
    ring_nf
  have hge_diag :
      ∑ x ∈ t, ∑ y ∈ t, w x * w y * (if x = y then 1 else c) ≤
        ∑ x ∈ t, ∑ y ∈ t, w x * w y * inner ℝ x y := by
    refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
    have hwxy : 0 ≤ w x * w y := mul_nonneg (hw0 x hx) (hw0 y hy)
    refine mul_le_mul_of_nonneg_left ?_ hwxy
    split_ifs with hxy
    · subst hxy
      rw [real_inner_self_eq_norm_sq, ht x hx, one_pow]
    · exact hpair x hx y hy
  have hcs : 1 ≤ k * ∑ x ∈ t, w x ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := t) (f := w)
    rw [hw1, one_pow] at h1
    have hsum_nn : 0 ≤ ∑ x ∈ t, w x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg (w x)
    exact h1.trans (mul_le_mul_of_nonneg_right hcard hsum_nn)
  have hinv : 1 / k ≤ ∑ x ∈ t, w x ^ 2 := by
    rw [div_le_iff₀ hk0]
    linarith
  have hc_nn : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  have hfinal : (1 - c) * (1 / k) + c ≤ (1 - c) * ∑ x ∈ t, w x ^ 2 + c := by
    linarith [mul_le_mul_of_nonneg_left hinv hc_nn]
  have halg : (1 + (k - 1) * c) / k = (1 - c) * (1 / k) + c := by
    field_simp
    ring
  linarith [hnorm_sq, hdiag, hge_diag, hfinal, halg]

private lemma card_le_three_of_affineIndependent_hyperplane
    (t : Finset (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3))
    (hu : ‖u‖ = 1) (m : ℝ) (ht : ∀ x ∈ t, inner ℝ u x = m)
    (hind : AffineIndependent ℝ ((↑) : t → EuclideanSpace ℝ (Fin 3))) :
    t.card ≤ 3 := by
  by_cases hne : t.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hlin :=
      (affineIndependent_iff_linearIndependent_vsub ℝ ((↑) : t → EuclideanSpace ℝ (Fin 3))
        ⟨x₀, hx₀⟩).mp hind
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := LinearMap.ker (innerSL ℝ u).toLinearMap
    have hmemW : ∀ y : { y : t // y ≠ ⟨x₀, hx₀⟩ }, ((y.1 : EuclideanSpace ℝ (Fin 3)) -ᵥ x₀) ∈ W := by
      intro y
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply, vsub_eq_sub,
        inner_sub_right, ht y.1.1 y.1.2, ht x₀ hx₀, sub_self]
    let f : { y : t // y ≠ ⟨x₀, hx₀⟩ } → W := fun y => ⟨(y.1 : EuclideanSpace ℝ (Fin 3)) -ᵥ x₀, hmemW y⟩
    have hlinW : LinearIndependent ℝ f :=
      LinearIndependent.of_comp W.subtype hlin
    have hcardW : Fintype.card { y : t // y ≠ ⟨x₀, hx₀⟩ } ≤ Module.finrank ℝ W :=
      hlinW.fintype_card_le_finrank
    have hu_nmem : u ∉ W := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, hu, one_pow]
      norm_num
    have hne_top : W ≠ ⊤ := fun htop => hu_nmem (htop ▸ Submodule.mem_top)
    have hfin_lt : Module.finrank ℝ W < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) :=
      Submodule.finrank_lt hne_top
    have hfin_E : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by
      simp
    have hcard_eq : Fintype.card { y : t // y ≠ ⟨x₀, hx₀⟩ } = t.card - 1 := by
      simp [Fintype.card_subtype_compl]
    have hpos : 0 < t.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

end OMA.A_mo_70622

theorem OMA.solution : type_of% @OMA.S_mo_70622.main := by
  intro S hS hunit d hd0 hd hdiam
  let K : Set (EuclideanSpace ℝ (Fin 3)) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))
  have hK_compact : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  have hK_ne : K.Nonempty := by
    refine ⟨hS.choose, ?_⟩
    exact subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))) hS.choose_spec
  obtain ⟨p, hpK, hpmin⟩ := hK_compact.exists_isMinOn hK_ne continuous_norm.continuousOn
  set c : ℝ := Real.cos d
  have hc1 : c ≤ 1 := Real.cos_le_one d
  have hd_pi : d ≤ Real.pi := le_of_lt (hd.trans_le (Real.arccos_le_pi _))
  have hc_gt : -1 / 3 < c := by
    have h1 := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨hd0, hd_pi⟩)
      (Set.mem_Icc.mpr ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩) hd
    rwa [Real.cos_arccos (by norm_num) (by norm_num)] at h1
  have hpair : ∀ x ∈ S, ∀ y ∈ S, c ≤ inner ℝ x y := by
    intro x hx y hy
    have hxy_abs : |inner ℝ x y| ≤ 1 := by
      simpa [hunit x hx, hunit y hy] using abs_real_inner_le_norm x y
    obtain ⟨hxy1, hxy2⟩ := abs_le.mp hxy_abs
    have harc_nn : 0 ≤ Real.arccos (inner ℝ x y) := Real.arccos_nonneg _
    have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi harc_nn hd_pi (hdiam x hx y hy)
    rwa [Real.cos_arccos hxy1 hxy2] at hcos_le
  have hp_ne : p ≠ 0 := by
    intro hp0
    have h0K : (0 : EuclideanSpace ℝ (Fin 3)) ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))) :=
      hp0 ▸ hpK
    rw [convexHull_eq_union] at h0K
    simp only [Set.mem_iUnion, exists_prop] at h0K
    obtain ⟨t, htS, htind, h0t⟩ := h0K
    have hcard_le : t.card ≤ 4 := by
      have h1 := htind.card_le_finrank_succ
      have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → EuclideanSpace ℝ (Fin 3))))
      simp only [Fintype.card_coe, finrank_euclideanSpace_fin] at h1 h2
      omega
    rw [Finset.mem_convexHull'] at h0t
    obtain ⟨w, hw0, hw1, hsum⟩ := h0t
    have hcomb := OMA.A_mo_70622.norm_sq_combo_ge t (fun x hx => hunit x (htS hx)) c hc1
      (fun x hx y hy => hpair x (htS hx) y (htS hy)) w hw0 hw1 4 (by norm_num)
      (by exact_mod_cast hcard_le)
    rw [hsum, norm_zero, zero_pow two_ne_zero] at hcomb
    linarith
  set m : ℝ := ‖p‖
  have hm_pos : 0 < m := norm_pos_iff.mpr hp_ne
  obtain ⟨wS, hwS0, hwS1, hwSsum⟩ := Finset.mem_convexHull'.mp hpK
  have hm_le1 : m ≤ 1 := by
    calc
      m = ‖∑ x ∈ S, wS x • x‖ := by rw [hwSsum]
      _ ≤ ∑ x ∈ S, ‖wS x • x‖ := norm_sum_le S _
      _ = ∑ x ∈ S, wS x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [norm_smul, Real.norm_of_nonneg (hwS0 x hx), hunit x hx, mul_one]
      _ = 1 := hwS1
  set u : EuclideanSpace ℝ (Fin 3) := m⁻¹ • p
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), inv_mul_cancel₀ hm_pos.ne']
  set R : ℝ := Real.arccos m
  have hR0 : 0 ≤ R := Real.arccos_nonneg m
  have hR_lt : R < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hm_pos
  have hR_pi : R ≤ Real.pi := le_of_lt (hR_lt.trans (by linarith [Real.pi_pos]))
  have hp_min_inner : ∀ q ∈ K, m ^ 2 ≤ inner ℝ p q := by
    intro q hqK
    by_contra hlt
    push Not at hlt
    have hdiff_neg : inner ℝ p (q - p) < 0 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      linarith
    have hqp_ne : q - p ≠ 0 := fun h => by
      rw [h, inner_zero_right] at hdiff_neg
      exact lt_irrefl 0 hdiff_neg
    have hqp_sq_pos : 0 < ‖q - p‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hqp_ne)
    let τ : ℝ := min (1 / 2) (-inner ℝ p (q - p) / ‖q - p‖ ^ 2)
    have hτ_pos : 0 < τ := lt_min (by norm_num) (div_pos (neg_pos.mpr hdiff_neg) hqp_sq_pos)
    have hτ_le1 : τ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hqτK : (1 - τ) • p + τ • q ∈ K :=
      (convex_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))) hpK hqK (by linarith) hτ_pos.le (by ring)
    have hnorm_le : m ≤ ‖(1 - τ) • p + τ • q‖ := hpmin hqτK
    have hsq_le : m ^ 2 ≤ ‖(1 - τ) • p + τ • q‖ ^ 2 :=
      pow_le_pow_left₀ hm_pos.le hnorm_le 2
    have hcomb_eq : (1 - τ) • p + τ • q = p + τ • (q - p) := by
      module
    have hexpand : ‖p + τ • (q - p)‖ ^ 2 = m ^ 2 + 2 * τ * inner ℝ p (q - p) + τ ^ 2 * ‖q - p‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hτ_pos.le, real_inner_smul_right]
      ring
    have hτ_mul : τ * ‖q - p‖ ^ 2 ≤ -inner ℝ p (q - p) := by
      rw [← le_div_iff₀ hqp_sq_pos]
      exact min_le_right _ _
    have hneg_step : 2 * τ * inner ℝ p (q - p) + τ ^ 2 * ‖q - p‖ ^ 2 ≤ τ * inner ℝ p (q - p) := by
      have h := mul_le_mul_of_nonneg_left hτ_mul hτ_pos.le
      linarith
    have hstrict : τ * inner ℝ p (q - p) < 0 := mul_neg_of_pos_of_neg hτ_pos hdiff_neg
    rw [hcomb_eq, hexpand] at hsq_le
    linarith
  have hu_ge : ∀ x ∈ S, m ≤ inner ℝ u x := by
    intro x hx
    have hxK : x ∈ K := subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))) hx
    have hpx := hp_min_inner x hxK
    rw [inner_smul_left, RCLike.conj_to_real]
    have hm2 : m * m ≤ inner ℝ p x := by linarith [show m ^ 2 = m * m by ring]
    calc
      m = m⁻¹ * (m * m) := by field_simp [hm_pos.ne']
      _ ≤ m⁻¹ * inner ℝ p x := mul_le_mul_of_nonneg_left hm2 (inv_nonneg.mpr hm_pos.le)
  have hu_dist : ∀ x ∈ S, Real.arccos (inner ℝ u x) ≤ R := by
    intro x hx
    exact Real.arccos_le_arccos (hu_ge x hx)
  let A : Finset (EuclideanSpace ℝ (Fin 3)) := S.filter (fun x => inner ℝ u x = m)
  have hpA : p ∈ convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin 3))) := by
    have hzero : ∑ x ∈ S, wS x * (inner ℝ u x - m) = 0 := by
      have h1 : ∑ x ∈ S, wS x * inner ℝ u x = inner ℝ u p := by
        rw [← hwSsum, inner_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [inner_smul_right]
      have hup : inner ℝ u p = m := by
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        change m⁻¹ * (m ^ 2) = m
        field_simp [hm_pos.ne']
      calc
        ∑ x ∈ S, wS x * (inner ℝ u x - m)
            = (∑ x ∈ S, wS x * inner ℝ u x) - (∑ x ∈ S, wS x) * m := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = m - 1 * m := by rw [h1, hup, hwS1]
        _ = 0 := by ring
    have hterm_nn : ∀ x ∈ S, 0 ≤ wS x * (inner ℝ u x - m) := fun x hx =>
      mul_nonneg (hwS0 x hx) (sub_nonneg.mpr (hu_ge x hx))
    have hterm_zero : ∀ x ∈ S, wS x * (inner ℝ u x - m) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hzero
    have hwA1 : ∑ x ∈ A, wS x = 1 := by
      rw [← hwS1]
      refine Finset.sum_subset (Finset.filter_subset _ S) fun x hx hnA => ?_
      have hne_m : inner ℝ u x - m ≠ 0 := by
        intro heq
        apply hnA
        exact Finset.mem_filter.mpr ⟨hx, sub_eq_zero.mp heq⟩
      exact (mul_eq_zero.mp (hterm_zero x hx)).resolve_right hne_m
    have hwAsum : ∑ x ∈ A, wS x • x = p := by
      rw [← hwSsum]
      refine Finset.sum_subset (Finset.filter_subset _ S) fun x hx hnA => ?_
      have hne_m : inner ℝ u x - m ≠ 0 := by
        intro heq
        apply hnA
        exact Finset.mem_filter.mpr ⟨hx, sub_eq_zero.mp heq⟩
      rw [(mul_eq_zero.mp (hterm_zero x hx)).resolve_right hne_m, zero_smul]
    exact Finset.mem_convexHull'.mpr ⟨wS, fun x hx => hwS0 x (Finset.mem_filter.mp hx).1, hwA1, hwAsum⟩
  have hm_sq_ge : (1 + 2 * c) / 3 ≤ m ^ 2 := by
    rw [convexHull_eq_union] at hpA
    simp only [Set.mem_iUnion, exists_prop] at hpA
    obtain ⟨t, htA, htind, hpt⟩ := hpA
    have hcard3 : t.card ≤ 3 := OMA.A_mo_70622.card_le_three_of_affineIndependent_hyperplane t u
      hu_norm m (fun x hx => (Finset.mem_filter.mp (htA hx)).2) htind
    rw [Finset.mem_convexHull'] at hpt
    obtain ⟨w, hw0, hw1, hsum⟩ := hpt
    have hcomb := OMA.A_mo_70622.norm_sq_combo_ge t
      (fun x hx => hunit x (Finset.mem_filter.mp (htA hx)).1) c hc1
      (fun x hx y hy => hpair x (Finset.mem_filter.mp (htA hx)).1 y (Finset.mem_filter.mp (htA hy)).1)
      w hw0 hw1 3 (by norm_num) (by exact_mod_cast hcard3)
    rw [hsum] at hcomb
    linarith
  have hsin_le : Real.sin R ≤ (2 / Real.sqrt 3) * Real.sin (d / 2) := by
    have hcosR : Real.cos R = m := Real.cos_arccos (by linarith) hm_le1
    have hsinR_sq : Real.sin R ^ 2 ≤ (4 / 3) * Real.sin (d / 2) ^ 2 := by
      have h1 := Real.sin_sq R
      have h2 := Real.cos_two_mul (d / 2)
      have h3 := Real.sin_sq (d / 2)
      have h2d : 2 * (d / 2) = d := by ring
      rw [h2d] at h2
      rw [hcosR] at h1
      nlinarith
    have hsinR_nn : 0 ≤ Real.sin R := Real.sin_nonneg_of_nonneg_of_le_pi hR0 hR_pi
    have hsind_nn : 0 ≤ Real.sin (d / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have h23 : (0 : ℝ) ≤ 2 / Real.sqrt 3 := by positivity
    have hrhs_nn : 0 ≤ (2 / Real.sqrt 3) * Real.sin (d / 2) := mul_nonneg h23 hsind_nn
    have hsq_eq : ((2 / Real.sqrt 3) * Real.sin (d / 2)) ^ 2 = (4 / 3) * Real.sin (d / 2) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [← hsq_eq] at hsinR_sq
    nlinarith [sq_nonneg ((2 / Real.sqrt 3) * Real.sin (d / 2) - Real.sin R)]
  refine ⟨u, R, hu_norm, hR0, hR_lt, hu_dist, hsin_le, ?_⟩
  intro u' R' hu' hR'0 hdist'
  by_cases hR'_pi : Real.pi < R'
  · exact ⟨le_of_lt (hR_pi.trans_lt hR'_pi), fun h => absurd h (by linarith [hR_lt, hR'_pi])⟩
  · push Not at hR'_pi
    have hu'_ge : ∀ x ∈ S, Real.cos R' ≤ inner ℝ u' x := by
      intro x hx
      have hax : |inner ℝ u' x| ≤ 1 := by
        simpa [hu', hunit x hx] using abs_real_inner_le_norm u' x
      obtain ⟨hx1, hx2⟩ := abs_le.mp hax
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hR'_pi (hdist' x hx)
      rwa [Real.cos_arccos hx1 hx2] at hcos
    have hup_ge : Real.cos R' ≤ inner ℝ u' p := by
      rw [← hwSsum, inner_sum]
      calc
        Real.cos R' = ∑ x ∈ S, wS x * Real.cos R' := by rw [← Finset.sum_mul, hwS1, one_mul]
        _ ≤ ∑ x ∈ S, wS x * inner ℝ u' x :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hu'_ge x hx) (hwS0 x hx)
        _ = ∑ x ∈ S, inner ℝ u' (wS x • x) := by
          refine Finset.sum_congr rfl fun x _ => (inner_smul_right _ _ _).symm
    have hup_le : inner ℝ u' p ≤ m := by
      simpa [hu'] using real_inner_le_norm u' p
    have hcos_le : Real.cos R' ≤ Real.cos R := by
      rw [Real.cos_arccos (by linarith) hm_le1]
      exact hup_ge.trans hup_le
    have hR_le : R ≤ R' := by
      by_contra hlt
      push Not at hlt
      have hstrict := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨hR'0, hR'_pi⟩)
        (Set.mem_Icc.mpr ⟨hR0, hR_pi⟩) hlt
      linarith
    refine ⟨hR_le, fun hReq => ?_⟩
    have hup_eq : inner ℝ u' p = m := by
      have hcos_eq : Real.cos R' = m := by
        rw [hReq, Real.cos_arccos (by linarith) hm_le1]
      linarith
    have huu'_eq : inner ℝ u' u = 1 := by
      rw [inner_smul_right, hup_eq, inv_mul_cancel₀ hm_pos.ne']
    have hdiff_sq : ‖u' - u‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu', hu_norm, huu'_eq]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
