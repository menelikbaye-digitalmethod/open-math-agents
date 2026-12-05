import OMAStatements.S_mo_331414

private lemma eval_continuous (q : MvPolynomial (Fin 2) ℝ) :
    Continuous fun v : Fin 2 → ℝ => MvPolynomial.eval v q := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (continuous_apply i)

private lemma eval_hasDerivAt (q : MvPolynomial (Fin 2) ℝ) {γ : ℝ → Fin 2 → ℝ}
    {t0 d0 d1 : ℝ}
    (h0 : HasDerivAt (fun t => γ t 0) d0 t0)
    (h1 : HasDerivAt (fun t => γ t 1) d1 t0) :
    HasDerivAt (fun t => MvPolynomial.eval (γ t) q)
      (MvPolynomial.eval (γ t0) (MvPolynomial.pderiv 0 q) * d0 +
        MvPolynomial.eval (γ t0) (MvPolynomial.pderiv 1 q) * d1) t0 := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simpa [MvPolynomial.pderiv_C] using hasDerivAt_const t0 a
  | add p q hp hq =>
    simp only [map_add]
    refine (hp.add hq).congr_deriv ?_
    ring
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    fin_cases i
    · refine (hp.mul h0).congr_deriv ?_
      simp [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring
    · refine (hp.mul h1).congr_deriv ?_
      simp [MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331414.main) := by
  intro hmain
  let p : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1
  obtain ⟨f, hf⟩ := hmain p
  have hcrit : ∀ v : Fin 2 → ℝ,
      (∀ i, MvPolynomial.eval v (MvPolynomial.pderiv i f) = 0) ↔ v 0 ^ 2 + v 1 ^ 2 = 1 := by
    intro v
    have hmem : v ∈ {v : Fin 2 → ℝ | ∀ i, MvPolynomial.eval v (MvPolynomial.pderiv i f) = 0} ↔
        v ∈ {v : Fin 2 → ℝ | MvPolynomial.eval v p = 0} := by
      rw [hf]
    simpa [p, sub_eq_zero] using hmem
  let c : ℝ := MvPolynomial.eval ![1, 0] f
  have hcircle : ∀ v : Fin 2 → ℝ, v 0 ^ 2 + v 1 ^ 2 = 1 → MvPolynomial.eval v f = c := by
    let γ : ℝ → Fin 2 → ℝ := fun θ => ![Real.cos θ, Real.sin θ]
    have hγ_const : ∀ θ : ℝ, MvPolynomial.eval (γ θ) f = MvPolynomial.eval (γ 0) f := by
      have hd : ∀ θ : ℝ, HasDerivAt (fun t => MvPolynomial.eval (γ t) f) 0 θ := by
        intro θ
        have hcos : HasDerivAt (fun t => γ t 0) (-Real.sin θ) θ := by
          simpa [γ] using Real.hasDerivAt_cos θ
        have hsin : HasDerivAt (fun t => γ t 1) (Real.cos θ) θ := by
          simpa [γ] using Real.hasDerivAt_sin θ
        have hcirc : γ θ 0 ^ 2 + γ θ 1 ^ 2 = 1 := by
          simp [γ, Real.cos_sq_add_sin_sq]
        have hder := (hcrit (γ θ)).mpr hcirc
        refine (eval_hasDerivAt f hcos hsin).congr_deriv ?_
        rw [hder 0, hder 1]
        ring
      intro θ
      exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
        (fun t => (hd t).deriv) θ 0
    intro v hv
    have hv0_le : -1 ≤ v 0 := by nlinarith [sq_nonneg (v 0 + 1), sq_nonneg (v 1)]
    have hv0_ge : v 0 ≤ 1 := by nlinarith [sq_nonneg (v 0 - 1), sq_nonneg (v 1)]
    let θ₀ : ℝ := Real.arccos (v 0)
    have hcos0 : Real.cos θ₀ = v 0 := Real.cos_arccos hv0_le hv0_ge
    have hsin0 : Real.sin θ₀ = |v 1| := by
      rw [Real.sin_arccos, show 1 - v 0 ^ 2 = v 1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    have hθ : ∃ θ : ℝ, γ θ = v := by
      rcases le_total 0 (v 1) with hv1 | hv1
      · refine ⟨θ₀, ?_⟩
        ext i
        fin_cases i
        · simpa [γ] using hcos0
        · simpa [γ, abs_of_nonneg hv1] using hsin0
      · refine ⟨-θ₀, ?_⟩
        ext i
        fin_cases i
        · simpa [γ, Real.cos_neg] using hcos0
        · simpa [γ, Real.sin_neg, abs_of_nonpos hv1] using neg_inj.mpr hsin0
    obtain ⟨θ, rfl⟩ := hθ
    have hγ0 : γ 0 = ![1, 0] := by
      ext i
      fin_cases i <;> simp [γ]
    rw [hγ_const θ, hγ0]
  let D : Set (Fin 2 → ℝ) := {v | v 0 ^ 2 + v 1 ^ 2 ≤ 1}
  let U : Set (Fin 2 → ℝ) := {v | v 0 ^ 2 + v 1 ^ 2 < 1}
  have hUD : U ⊆ D := fun v hv => le_of_lt (show v 0 ^ 2 + v 1 ^ 2 < 1 from hv)
  have hU_open : IsOpen U :=
    isOpen_lt ((continuous_apply 0 |>.pow 2).add (continuous_apply 1 |>.pow 2)) continuous_const
  have hD_closed : IsClosed D :=
    isClosed_le ((continuous_apply 0 |>.pow 2).add (continuous_apply 1 |>.pow 2)) continuous_const
  have hD_sub : D ⊆ Metric.closedBall (0 : Fin 2 → ℝ) 1 := by
    intro v hv
    dsimp [D] at hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i <;>
      · dsimp
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hD_compact : IsCompact D := (isCompact_closedBall (0 : Fin 2 → ℝ) 1).of_isClosed_subset hD_closed hD_sub
  have h10_mem : (![1, 0] : Fin 2 → ℝ) ∈ D := by simp [D]
  have h0_mem : (0 : Fin 2 → ℝ) ∈ U := by simp [U]
  have interior_contradiction : ∀ v0 : Fin 2 → ℝ, v0 ∈ U →
      (IsMaxOn (fun v => MvPolynomial.eval v f) D v0 ∨
        IsMinOn (fun v => MvPolynomial.eval v f) D v0) → False := by
    intro v0 hv0 hextr
    let γ0 : ℝ → Fin 2 → ℝ := fun t => ![v0 0 + t, v0 1]
    let γ1 : ℝ → Fin 2 → ℝ := fun t => ![v0 0, v0 1 + t]
    have hγ0_0 : γ0 0 = v0 := by ext i; fin_cases i <;> simp [γ0]
    have hγ1_0 : γ1 0 = v0 := by ext i; fin_cases i <;> simp [γ1]
    have hcont0 : Continuous γ0 :=
      continuous_pi fun i => by fin_cases i <;> [exact continuous_const.add continuous_id; exact continuous_const]
    have hcont1 : Continuous γ1 :=
      continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_const.add continuous_id]
    have hev0 : ∀ᶠ t in nhds (0 : ℝ), γ0 t ∈ D :=
      Filter.Eventually.mono (hcont0.continuousAt.preimage_mem_nhds (by simpa [hγ0_0] using hU_open.mem_nhds hv0))
        fun _ ht => hUD ht
    have hev1 : ∀ᶠ t in nhds (0 : ℝ), γ1 t ∈ D :=
      Filter.Eventually.mono (hcont1.continuousAt.preimage_mem_nhds (by simpa [hγ1_0] using hU_open.mem_nhds hv0))
        fun _ ht => hUD ht
    have h00 : HasDerivAt (fun t => γ0 t 0) (0 + 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (v0 0)).add (hasDerivAt_id (0 : ℝ))
    have h01 : HasDerivAt (fun t => γ0 t 1) 0 0 := hasDerivAt_const (0 : ℝ) (v0 1)
    have hd0 : HasDerivAt (fun t => MvPolynomial.eval (γ0 t) f)
        (MvPolynomial.eval v0 (MvPolynomial.pderiv 0 f)) 0 := by
      have h := eval_hasDerivAt f (γ := γ0) h00 h01
      simpa [hγ0_0] using h
    have h10 : HasDerivAt (fun t => γ1 t 0) 0 0 := hasDerivAt_const (0 : ℝ) (v0 0)
    have h11 : HasDerivAt (fun t => γ1 t 1) (0 + 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (v0 1)).add (hasDerivAt_id (0 : ℝ))
    have hd1 : HasDerivAt (fun t => MvPolynomial.eval (γ1 t) f)
        (MvPolynomial.eval v0 (MvPolynomial.pderiv 1 f)) 0 := by
      have h := eval_hasDerivAt f (γ := γ1) h10 h11
      simpa [hγ1_0] using h
    have hgrad : ∀ i : Fin 2, MvPolynomial.eval v0 (MvPolynomial.pderiv i f) = 0 := by
      rcases hextr with hmax | hmin
      · have hm0 : IsLocalMax (fun t => MvPolynomial.eval (γ0 t) f) 0 :=
          Filter.Eventually.mono hev0 fun t ht => by simpa [hγ0_0] using hmax ht
        have hm1 : IsLocalMax (fun t => MvPolynomial.eval (γ1 t) f) 0 :=
          Filter.Eventually.mono hev1 fun t ht => by simpa [hγ1_0] using hmax ht
        intro i
        fin_cases i
        · exact hm0.hasDerivAt_eq_zero hd0
        · exact hm1.hasDerivAt_eq_zero hd1
      · have hm0 : IsLocalMin (fun t => MvPolynomial.eval (γ0 t) f) 0 :=
          Filter.Eventually.mono hev0 fun t ht => by simpa [hγ0_0] using hmin ht
        have hm1 : IsLocalMin (fun t => MvPolynomial.eval (γ1 t) f) 0 :=
          Filter.Eventually.mono hev1 fun t ht => by simpa [hγ1_0] using hmin ht
        intro i
        fin_cases i
        · exact hm0.hasDerivAt_eq_zero hd0
        · exact hm1.hasDerivAt_eq_zero hd1
    have hcirc := (hcrit v0).mp hgrad
    have hlt : v0 0 ^ 2 + v0 1 ^ 2 < 1 := hv0
    linarith
  obtain ⟨vmax, hvmax_mem, hvmax⟩ :=
    hD_compact.exists_isMaxOn ⟨![1, 0], h10_mem⟩ (eval_continuous f).continuousOn
  obtain ⟨vmin, hvmin_mem, hvmin⟩ :=
    hD_compact.exists_isMinOn ⟨![1, 0], h10_mem⟩ (eval_continuous f).continuousOn
  have hc_le : c ≤ MvPolynomial.eval vmax f := hvmax h10_mem
  have hle_c : MvPolynomial.eval vmin f ≤ c := hvmin h10_mem
  rcases lt_or_eq_of_le hc_le with hmax_lt | hmax_eq
  · have hvmax_U : vmax ∈ U := by
      refine lt_of_le_of_ne (show vmax 0 ^ 2 + vmax 1 ^ 2 ≤ 1 from hvmax_mem) fun heq => ?_
      exact hmax_lt.ne' (hcircle vmax heq)
    exact interior_contradiction vmax hvmax_U (Or.inl hvmax)
  · rcases lt_or_eq_of_le hle_c with hmin_lt | hmin_eq
    · have hvmin_U : vmin ∈ U := by
        refine lt_of_le_of_ne (show vmin 0 ^ 2 + vmin 1 ^ 2 ≤ 1 from hvmin_mem) fun heq => ?_
        exact hmin_lt.ne (hcircle vmin heq)
      exact interior_contradiction vmin hvmin_U (Or.inr hvmin)
    · have h0_max : IsMaxOn (fun v => MvPolynomial.eval v f) D 0 := by
        intro v hv
        calc MvPolynomial.eval v f ≤ MvPolynomial.eval vmax f := hvmax hv
          _ = c := hmax_eq.symm
          _ = MvPolynomial.eval vmin f := hmin_eq.symm
          _ ≤ MvPolynomial.eval 0 f := hvmin (hUD h0_mem)
      exact interior_contradiction 0 h0_mem (Or.inl h0_max)
