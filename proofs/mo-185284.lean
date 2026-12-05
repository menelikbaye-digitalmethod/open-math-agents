import OMAStatements.S_mo_185284

open OMA.S_mo_185284 Polynomial Set
open scoped BigOperators

section

variable {k n : ℕ}

private theorem symbol_eval (p : MvPolynomial (Fin k) ℝ) (x v : Domain k) (h : ℝ) :
    (lineSymbol p).eval₂ (MvPolynomial.eval (Sum.elim x v)) h =
      MvPolynomial.eval (x + h • v) p := by
  let e := Polynomial.eval₂RingHom (MvPolynomial.eval (Sum.elim x v)) h
  change e (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C) _ p) = _
  rw [MvPolynomial.hom_eval₂]
  have hc : e.comp (Polynomial.C.comp MvPolynomial.C) = RingHom.id ℝ := by
    ext a
    simp [e]
  rw [hc]
  change MvPolynomial.eval _ p = MvPolynomial.eval _ p
  congr 2
  funext j
  simp [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact mul_comm _ _

private theorem continuous_secants (p : Fin n → MvPolynomial (Fin k) ℝ) :
    Continuous (secant p) := by
  rw [continuous_pi_iff]
  intro i
  simp only [secant, Polynomial.eval₂_eq_sum, Polynomial.sum]
  apply continuous_finsetSum
  intro j _
  apply Continuous.mul _ (continuous_snd.snd.pow j)
  apply (MvPolynomial.continuous_eval _).comp
  rw [continuous_pi_iff]
  intro a
  cases a with
  | inl a => exact (continuous_apply a).comp continuous_fst
  | inr a => exact (continuous_apply a).comp continuous_snd.fst

private theorem secant_factor (p : Fin n → MvPolynomial (Fin k) ℝ) (x v : Domain k) (h : ℝ) :
    polyMap p (x + h • v) - polyMap p x = h • secant p (x,v,h) := by
  ext i
  let a := lineSymbol (p i)
  let e := MvPolynomial.eval (Sum.elim x v)
  have he (t : ℝ) :=
    congrArg (Polynomial.eval₂RingHom e t) (Polynomial.divX_mul_X_add a)
  have hh : a.divX.eval₂ e h * h + e (a.coeff 0) = polyMap p (x+h•v) i := by
    simpa [a, e, Polynomial.eval₂RingHom, symbol_eval, polyMap] using he h
  have h0 : e (a.coeff 0) = polyMap p x i := by
    simpa only [a, e, Polynomial.eval₂_at_zero, zero_smul, add_zero, polyMap] using
      symbol_eval (p i) x v 0
  rw [h0] at hh
  change polyMap p (x+h•v) i - polyMap p x i = h * a.divX.eval₂ e h
  nlinarith only [hh]

private theorem line_derivative (p : Fin n → MvPolynomial (Fin k) ℝ)
    (x v : Domain k) (i : Fin n) :
    HasDerivAt (fun h : ℝ => polyMap p (x + h • v) i) (secant p (x,v,0) i) 0 := by
  let a := lineSymbol (p i)
  let e := MvPolynomial.eval (Sum.elim x v)
  have hval (h : ℝ) : (a.map e).eval h = polyMap p (x+h•v) i := by
    rw [Polynomial.eval_map]
    exact symbol_eval (p i) x v h
  have hder : ((a.map e).derivative).eval 0 = secant p (x,v,0) i := by
    change ((a.map e).derivative).eval 0 = a.divX.eval₂ e 0
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
      Polynomial.eval₂_at_zero, Polynomial.coeff_map, Polynomial.coeff_divX]
    simp
  simpa only [hval, hder] using (a.map e).hasDerivAt (0 : ℝ)

private theorem fr_derivative (p : Fin n → MvPolynomial (Fin k) ℝ)
    (x v : Domain k) (L : Domain k →L[ℝ] Values n) (hL : HasFDerivAt (polyMap p) L x) :
    secant p (x,v,0) = L v := by
  ext i
  have hline : HasDerivAt (fun h : ℝ => x + h • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hL' : HasFDerivAt (polyMap p) L (x + (0 : ℝ) • v) := by simpa using hL
  have h := hL'.comp_hasDerivAt 0 hline
  have hi := (ContinuousLinearMap.proj i : Values n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 (by
    simpa [Function.comp_def] using h : HasDerivAt _ _ _)
  exact (line_derivative p x v i).unique (by simpa [Function.comp_def] using hi)

private theorem compact_domain (S : Set (Domain k)) (D : ℝ) (hS : IsCompact S) :
    IsCompact (secantDomain S D) := by
  let W := S ×ˢ (Metric.sphere (0 : Domain k) 1 ×ˢ Icc (0 : ℝ) D)
  let g (z : Domain k × Domain k × ℝ) := z.1 + z.2.2 • z.2.1
  have he : secantDomain S D = W ∩ g ⁻¹' S := by
    ext z
    simp [secantDomain, W, g, and_assoc]
  rw [he]
  refine (hS.prod ((isCompact_sphere _ _).prod isCompact_Icc)).inter_right ?_
  exact hS.isClosed.preimage (continuous_fst.add (continuous_snd.snd.smul continuous_snd.fst))

private theorem certify (p : Fin n → MvPolynomial (Fin k) ℝ)
    (S : Set (Domain k)) (D : ℝ) (v₀ : Domain k)
    (hS : IsCompact S) (hSn : S.Nonempty) (hD : 0 ≤ D) (hv₀ : ‖v₀‖ = 1)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖y - x‖ ≤ D) :
    ∃ δ : ℝ, 0 ≤ δ ∧
      (∃ z ∈ secantDomain S D, δ = ‖secant p z‖) ∧
      (∀ x ∈ S, ∀ y ∈ S, δ * ‖y - x‖ ≤ ‖polyMap p y - polyMap p x‖) ∧
      (δ = 0 ↔
        (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ polyMap p x = polyMap p y) ∨
        ∃ x ∈ S, ∃ v : Domain k, ‖v‖ = 1 ∧ secant p (x,v,0) = 0) := by
  let W := secantDomain S D
  have h0 (x : Domain k) (hx : x ∈ S) (v : Domain k) (hv : ‖v‖ = 1) : (x,v,0) ∈ W :=
    ⟨hx,hv,⟨le_rfl,hD⟩,by simpa using hx⟩
  have hW : W.Nonempty := by
    obtain ⟨x,hx⟩ := hSn
    exact ⟨(x,v₀,0),h0 x hx v₀ hv₀⟩
  obtain ⟨z,hz,hmin⟩ :=
    (compact_domain S D hS).exists_isMinOn hW (continuous_secants p).norm.continuousOn
  let δ := ‖secant p z‖
  have section_point (x : Domain k) (hx : x ∈ S) (y : Domain k) (hy : y ∈ S) (hne : y ≠ x) :
      ∃ v : Domain k, (x,v,‖y-x‖) ∈ W ∧ x + ‖y-x‖ • v = y := by
    let a := ‖y-x‖
    have han : a ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    let v := a⁻¹ • (y-x)
    have hv : ‖v‖ = 1 := by
      change ‖a⁻¹ • (y-x)‖ = 1
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg (y-x))]
      exact inv_mul_cancel₀ han
    have hxy : x + a • v = y := by
      dsimp only [v]
      rw [smul_smul, mul_inv_cancel₀ han, one_smul]
      abel
    exact ⟨v, ⟨hx, hv, ⟨norm_nonneg _, hdiam x hx y hy⟩, hxy.symm ▸ hy⟩, hxy⟩
  have hbound (x : Domain k) (hx : x ∈ S) (y : Domain k) (hy : y ∈ S) :
      δ * ‖y-x‖ ≤ ‖polyMap p y-polyMap p x‖ := by
    by_cases h : y = x
    · simp [h]
    · obtain ⟨v,hv,hy'⟩ := section_point x hx y hy h
      have hf : polyMap p y - polyMap p x = ‖y-x‖ • secant p (x,v,‖y-x‖) := by
        simpa only [hy'] using secant_factor p x v ‖y-x‖
      rw [hf, norm_smul, Real.norm_of_nonneg (norm_nonneg (y-x)), mul_comm ‖y-x‖]
      exact mul_le_mul_of_nonneg_right (hmin hv) (norm_nonneg _)
  refine ⟨δ, norm_nonneg _, ⟨z,hz,rfl⟩, hbound, ?_⟩
  constructor
  · intro hδ
    have hQ : secant p z = 0 := norm_eq_zero.mp hδ
    rcases z with ⟨x,v,h⟩
    change (x,v,h) ∈ secantDomain S D at hz
    rcases hz with ⟨hx,hv,hh,hy⟩
    by_cases hh0 : h = 0
    · subst h
      exact Or.inr ⟨x,hx,v,hv,hQ⟩
    · left
      have hnd : h • v ≠ 0 := smul_ne_zero hh0 (fun hv0 => by simp [hv0] at hv)
      refine ⟨x,hx,x+h•v,hy, ?_, ?_⟩
      · intro he
        apply hnd
        calc
          h • v = (x+h•v)-x := by abel
          _ = 0 := sub_eq_zero.mpr he.symm
      · apply (sub_eq_zero.mp _).symm
        rw [secant_factor, hQ, smul_zero]
  · rintro (⟨x,hx,y,hy,hxy,he⟩ | ⟨x,hx,v,hv,hQ⟩)
    · have h := hbound x hx y hy
      rw [he, sub_self, norm_zero] at h
      exact le_antisymm (nonpos_of_mul_nonpos_left h (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)))
        (norm_nonneg _)
    · have h : δ ≤ ‖secant p (x,v,0)‖ := hmin (h0 x hx v hv)
      rw [hQ, norm_zero] at h
      exact le_antisymm h (norm_nonneg _)

end

theorem OMA.solution : type_of% @OMA.S_mo_185284.main := by
  intro k n p
  exact ⟨continuous_secants p, secant_factor p, line_derivative p, fr_derivative p, certify p⟩
