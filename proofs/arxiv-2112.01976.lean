import OMAStatements.S_arxiv_2112_01976

-- Proof (Doğa Özden and Claude) of Lemma 3.1 of arXiv:2112.01976 (Páles–Pasteczka).
-- One calculus lemma (`assemble`) turns sign information on g', g'' into (i)-(iii); the two
-- shapes of g (p ≠ q after the symmetry g_{p,q} = g_{q,p}, and p = q) supply that information.

namespace OMA.P2112_01976

open OMA.S_arxiv_2112_01976 Set

theorem assemble (f f' f'' : ℝ → ℝ) (T : ℝ) (hT : 1 < T)
    (hd : ∀ t, 0 < t → HasDerivAt f (f' t) t)
    (hd2 : ∀ t, 0 < t → HasDerivAt f' (f'' t) t)
    (hpos : ∀ t, 0 < t → t < T → 0 < f' t)
    (hneg : ∀ t, T < t → f' t < 0)
    (h2 : ∀ t, 0 < t → t < T → f'' t < 0)
    (hsign : ∀ t : ℝ, 0 < t → SignType.sign (f t) = SignType.sign (t - 1)) :
    (1 < T ∧ IsMaxOn f (Ioi 0) T) ∧
    (∀ t : ℝ, 0 < t → SignType.sign (f t) = SignType.sign (t - 1)) ∧
    (StrictMonoOn f (Ioo 0 T) ∧ ConcaveOn ℝ (Ioo 0 T) f) := by
  have hT0 : 0 < T := by linarith
  have hcont : ContinuousOn f (Ioi 0) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hderiv : ∀ t, 0 < t → deriv f t = f' t := fun t ht => (hd t ht).deriv
  have hmonoIoc : StrictMonoOn f (Ioc 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 T) (hcont.mono Ioc_subset_Ioi_self)
    intro x hx
    rw [interior_Ioc] at hx
    rw [hderiv x hx.1]
    exact hpos x hx.1 hx.2
  have hantiIci : StrictAntiOn f (Ici T) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici T)
      (hcont.mono (fun x hx => lt_of_lt_of_le hT0 hx))
    intro x hx
    rw [interior_Ici] at hx
    rw [hderiv x (lt_trans hT0 hx)]
    exact hneg x hx
  refine ⟨⟨hT, ?_⟩, hsign, ?_, ?_⟩
  · refine isMaxOn_iff.2 (fun t ht => ?_)
    rcases le_or_gt t T with h | h
    · exact hmonoIoc.monotoneOn ⟨ht, h⟩ ⟨hT0, le_refl T⟩ h
    · exact (hantiIci (show T ∈ Ici T from le_refl T) (le_of_lt h) h).le
  · exact hmonoIoc.mono Ioo_subset_Ioc_self
  · have hanti' : StrictAntiOn f' (Ioo 0 T) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioo 0 T)
      · intro x hx
        exact (hd2 x hx.1).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioo] at hx
        rw [(hd2 x hx.1).deriv]
        exact h2 x hx.1 hx.2
    have hD : StrictAntiOn (deriv f) (interior (Ioo 0 T)) := by
      rw [interior_Ioo]
      intro a ha b hb hab
      rw [hderiv a ha.1, hderiv b hb.1]
      exact hanti' ha hb hab
    exact (hD.strictConcaveOn_of_deriv (convex_Ioo 0 T)
      (hcont.mono (fun x hx => hx.1))).concaveOn

theorem caseA (p q : ℝ) (hqp : q < p) (hp : p < 0) :
    (1 < τ p q ∧ IsMaxOn (g p q) (Ioi 0) (τ p q)) ∧
    (∀ t : ℝ, 0 < t → SignType.sign (g p q t) = SignType.sign (t - 1)) ∧
    (StrictMonoOn (g p q) (Ioo 0 (τ p q)) ∧ ConcaveOn ℝ (Ioo 0 (τ p q)) (g p q)) := by
  have hne : p ≠ q := ne_of_gt hqp
  have hq : q < 0 := by linarith
  set d := p - q with hd_def
  have hd0 : 0 < d := by rw [hd_def]; linarith
  set c := q / p with hc_def
  have hc1 : 1 < c := by rw [hc_def, one_lt_div_of_neg hp]; exact hqp
  have hpc : p * c = q := by rw [hc_def, mul_div_assoc']; exact mul_div_cancel_left₀ q hp.ne
  have gfun : g p q = fun t => (t ^ p - t ^ q) / (p - q) := by
    funext t; simp only [g, if_neg hne]
  have tfun : τ p q = c ^ (1 / d) := by
    simp only [τ, if_neg hne]
    have hpq0 : 0 ≤ p / q := div_nonneg_of_nonpos hp.le hq.le
    have e1 : (1 : ℝ) / (q - p) = -(1 / d) := by rw [hd_def]; field_simp; ring
    rw [e1, Real.rpow_neg hpq0, hc_def, ← inv_div p q, Real.inv_rpow hpq0]
  rw [gfun, tfun]
  set T := c ^ (1 / d) with hT_def
  have hT1 : 1 < T := Real.one_lt_rpow hc1 (by positivity)
  have hT0 : 0 < T := by linarith
  have hTd : T ^ d = c := by
    rw [hT_def, ← Real.rpow_mul (by linarith), one_div_mul_cancel hd0.ne', Real.rpow_one]
  have split : ∀ t : ℝ, 0 < t → ∀ x : ℝ, t ^ (x + d) = t ^ x * t ^ d :=
    fun t ht x => Real.rpow_add ht x d
  have ep1 : p - 1 = (q - 1) + d := by rw [hd_def]; ring
  have ep2 : p - 1 - 1 = (q - 1 - 1) + d := by rw [hd_def]; ring
  apply assemble _ (fun t => (p * t ^ (p - 1) - q * t ^ (q - 1)) / (p - q))
    (fun t => (p * ((p - 1) * t ^ (p - 1 - 1)) - q * ((q - 1) * t ^ (q - 1 - 1))) / (p - q)) T hT1
  · intro t ht
    have h1 := Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inl ht.ne')
    have h2 := Real.hasDerivAt_rpow_const (x := t) (p := q) (Or.inl ht.ne')
    exact (h1.sub h2).div_const (p - q)
  · intro t ht
    have h1 := (Real.hasDerivAt_rpow_const (x := t) (p := p - 1) (Or.inl ht.ne')).const_mul p
    have h2 := (Real.hasDerivAt_rpow_const (x := t) (p := q - 1) (Or.inl ht.ne')).const_mul q
    exact (h1.sub h2).div_const (p - q)
  · intro t ht htT
    have htd : t ^ d < c := by rw [← hTd]; exact Real.rpow_lt_rpow ht.le htT hd0
    have hlt : q < p * t ^ d := by
      rw [← hpc]; exact mul_lt_mul_of_neg_left htd hp
    have hpow : 0 < t ^ (q - 1) := Real.rpow_pos_of_pos ht _
    apply div_pos _ (by linarith)
    rw [ep1, split t ht]
    nlinarith
  · intro t hTt
    have ht : 0 < t := by linarith
    have htd : c < t ^ d := by rw [← hTd]; exact Real.rpow_lt_rpow hT0.le hTt hd0
    have hlt : p * t ^ d < q := by
      rw [← hpc]; exact mul_lt_mul_of_neg_left htd hp
    have hpow : 0 < t ^ (q - 1) := Real.rpow_pos_of_pos ht _
    apply div_neg_of_neg_of_pos _ (by linarith)
    rw [ep1, split t ht]
    nlinarith
  · intro t ht htT
    have htd : t ^ d < c := by rw [← hTd]; exact Real.rpow_lt_rpow ht.le htT hd0
    have hpp : 0 < p * (p - 1) := by nlinarith
    have hA : p * (p - 1) * t ^ d < (p - 1) * q := by
      have := mul_lt_mul_of_pos_left htd hpp
      calc p * (p - 1) * t ^ d < p * (p - 1) * c := this
        _ = (p - 1) * (p * c) := by ring
        _ = (p - 1) * q := by rw [hpc]
    have hB : (p - 1) * q < q * (q - 1) := by nlinarith
    have hpow : 0 < t ^ (q - 1 - 1) := Real.rpow_pos_of_pos ht _
    apply div_neg_of_neg_of_pos _ (by linarith)
    rw [ep2, split t ht]
    nlinarith
  · intro t ht
    rcases lt_trichotomy t 1 with h | h | h
    · have : t ^ p < t ^ q := Real.rpow_lt_rpow_of_exponent_gt ht h hqp
      rw [sign_neg (by linarith : t - 1 < 0)]
      exact sign_neg (div_neg_of_neg_of_pos (by linarith) (by linarith))
    · subst h; simp
    · have : t ^ q < t ^ p := Real.rpow_lt_rpow_of_exponent_lt h hqp
      rw [sign_pos (by linarith : 0 < t - 1)]
      exact sign_pos (div_pos (by linarith) (by linarith))

theorem caseB (p : ℝ) (hp : p < 0) :
    (1 < τ p p ∧ IsMaxOn (g p p) (Ioi 0) (τ p p)) ∧
    (∀ t : ℝ, 0 < t → SignType.sign (g p p t) = SignType.sign (t - 1)) ∧
    (StrictMonoOn (g p p) (Ioo 0 (τ p p)) ∧ ConcaveOn ℝ (Ioo 0 (τ p p)) (g p p)) := by
  have gfun : g p p = fun t => t ^ p * Real.log t := by
    funext t; simp only [g, if_true]
  have tfun : τ p p = Real.exp (-1 / p) := by simp only [τ, if_true]
  rw [gfun, tfun]
  have hT1 : 1 < Real.exp (-1 / p) := by
    have h0 : 0 < -1 / p := div_pos_of_neg_of_neg (by norm_num) hp
    have := Real.add_one_lt_exp h0.ne'
    linarith
  have hpm : p * (-1 / p) = -1 := by
    rw [mul_div_assoc', mul_neg_one, neg_div, div_self hp.ne]
  apply assemble _ (fun t => t ^ (p - 1) * (p * Real.log t + 1))
    (fun t => (p - 1) * t ^ (p - 1 - 1) * (p * Real.log t + 1) + t ^ (p - 1) * (p * t⁻¹)) _ hT1
  · intro t ht
    have h1 := Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inl ht.ne')
    have h2 := Real.hasDerivAt_log ht.ne'
    refine (h1.mul h2).congr_deriv ?_
    rw [Real.rpow_sub_one ht.ne']
    field_simp
  · intro t ht
    have h1 := Real.hasDerivAt_rpow_const (x := t) (p := p - 1) (Or.inl ht.ne')
    have h2 := ((Real.hasDerivAt_log ht.ne').const_mul p).add_const 1
    exact h1.mul h2
  · intro t ht htT
    have hl : Real.log t < -1 / p := by
      have := Real.log_lt_log ht htT; rwa [Real.log_exp] at this
    have : -1 < p * Real.log t := by
      have := mul_lt_mul_of_neg_left hl hp; linarith
    exact mul_pos (Real.rpow_pos_of_pos ht _) (by linarith)
  · intro t hTt
    have ht : 0 < t := lt_trans (Real.exp_pos _) hTt
    have hl : -1 / p < Real.log t := by
      have := Real.log_lt_log (Real.exp_pos _) hTt; rwa [Real.log_exp] at this
    have : p * Real.log t < -1 := by
      have := mul_lt_mul_of_neg_left hl hp; linarith
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos ht _) (by linarith)
  · intro t ht htT
    have hl : Real.log t < -1 / p := by
      have := Real.log_lt_log ht htT; rwa [Real.log_exp] at this
    have hpos : 0 < p * Real.log t + 1 := by
      have := mul_lt_mul_of_neg_left hl hp; linarith
    have a1 : 0 < t ^ (p - 1 - 1) := Real.rpow_pos_of_pos ht _
    have a2 : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos ht _
    have a3 : p * t⁻¹ < 0 := mul_neg_of_neg_of_pos hp (inv_pos.2 ht)
    have b1 : (p - 1) * t ^ (p - 1 - 1) * (p * Real.log t + 1) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) a1) hpos
    have b2 : t ^ (p - 1) * (p * t⁻¹) < 0 := mul_neg_of_pos_of_neg a2 a3
    linarith
  · intro t ht
    have hpow : 0 < t ^ p := Real.rpow_pos_of_pos ht _
    rw [sign_mul, sign_pos hpow, one_mul]
    rcases lt_trichotomy t 1 with h | h | h
    · rw [sign_neg (Real.log_neg ht h), sign_neg (by linarith : t - 1 < 0)]
    · subst h; simp
    · rw [sign_pos (Real.log_pos h), sign_pos (by linarith : 0 < t - 1)]

theorem g_symm (p q : ℝ) (h : p ≠ q) : g p q = g q p := by
  funext t
  simp only [g, if_neg h, if_neg (Ne.symm h)]
  rw [div_eq_div_iff (sub_ne_zero.2 h) (sub_ne_zero.2 (Ne.symm h))]
  ring

theorem τ_symm (p q : ℝ) (hp : p < 0) (hq : q < 0) (h : p ≠ q) : τ p q = τ q p := by
  simp only [τ, if_neg h, if_neg (Ne.symm h)]
  have hpq0 : 0 ≤ p / q := div_nonneg_of_nonpos hp.le hq.le
  have e1 : (1 : ℝ) / (p - q) = -(1 / (q - p)) := by
    rw [← neg_sub q p, div_neg]
  rw [e1, ← inv_div p q, Real.inv_rpow hpq0, Real.rpow_neg hpq0, inv_inv]

end OMA.P2112_01976

open OMA.P2112_01976 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_01976.main := by
  intro p q hp hq
  by_cases h : p = q
  · subst h
    exact caseB p hp
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [g_symm p q h, τ_symm p q hp hq h]
      exact caseA q p hlt hq
    · exact caseA p q hgt hp
