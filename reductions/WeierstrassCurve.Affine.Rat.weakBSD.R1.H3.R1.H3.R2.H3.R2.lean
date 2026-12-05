import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2

/-!
A reduction of the Taylor-order comparison by the central order of vanishing.
The order `a` of the Hecke L-function at `s = 1` is finite because the matched
first coefficient is `1`.  The cases `a = 0` and `a = 1` are the theorems of
Kolyvagin and Gross–Zagier–Kolyvagin; they are isolated as `H1` and `H2`.
For `a ≥ 2` the comparison is split into its two one-sided inequalities.
-/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3
-- Credit: @jwiedeman
-- uses note #541837

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2

open Complex Filter UpperHalfPlane

/-- Analytic rank zero (Kolyvagin, with Gross–Zagier and a nonvanishing twist):
if `L(f, 1) ≠ 0` then `E(ℚ)` is finite modulo 2-power torsion and no nonzero
element of `Ш[2]` is infinitely 2-divisible. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2^n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2^n)).range
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 →
      Nat.card (E.Point ⧸ U) * Nat.card V = 1

/-- Analytic rank one (Gross–Zagier and Kolyvagin): a simple central zero forces
Mordell–Weil rank one and trivial divisible part of `Ш[2^∞]`. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2^n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2^n)).range
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      Nat.card (E.Point ⧸ U) * Nat.card V = 2

/-- Higher order, upper bound for the arithmetic side: a central zero of exact
order `a ≥ 2` bounds the 2-primary Selmer corank by `a`. -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2^n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2^n)).range
    ∀ a : ℕ, 2 ≤ a →
      (∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      Nat.card (E.Point ⧸ U) * Nat.card V ≤ 2^a

/-- Higher order, lower bound for the arithmetic side: a central zero of exact
order `a ≥ 2` produces 2-primary Selmer corank at least `a`. -/
def H4 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2^n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2^n)).range
    ∀ a : ℕ, 2 ≤ a →
      (∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      2^a ≤ Nat.card (E.Point ⧸ U) * Nat.card V

/-- A local Euler factor built from a power series with constant coefficient one
over a base that is `0` or a prime power is multiplicative. -/
theorem isMultiplicative_ofPowerSeries_card (F : Type*) [Field F] (g : PowerSeries ℤ)
    (hg : g.constantCoeff = 1) :
    (ArithmeticFunction.ofPowerSeries (Nat.card F) g).IsMultiplicative := by
  rcases finite_or_infinite F with hF | hF
  · have := Fintype.ofFinite F
    refine ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ ?_ g hg
    rw [Nat.card_eq_fintype_card]
    exact Fintype.isPrimePow_card_of_field
  · rw [Nat.card_eq_zero_of_infinite]
    have : ArithmeticFunction.ofPowerSeries 0 g = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, hg]
    rw [this]
    exact ArithmeticFunction.isMultiplicative_one

/-- The formal L-function of a Weierstrass curve is normalized. -/
theorem LFunction_one (E : WeierstrassCurve ℚ) : E.LFunction 1 = 1 := by
  refine (ArithmeticFunction.isMultiplicative_eulerProduct _ fun p ↦ ?_).map_one
  exact isMultiplicative_ofPowerSeries_card _ _ (PowerSeries.constantCoeff_invOfUnit _ _)

/-- Finite central order for a width-one weight-two cusp form with nonzero
first coefficient (after @perturbedmuffin, desk note #541837). -/
theorem cusp_has_finite_central_order {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (hw : Γ.strictWidthInfty = 1) (f : CuspForm Γ 2)
    (h1 : (qExpansion 1 f).coeff 1 ≠ 0) :
    ∃ a : ℕ, analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = a := by
  let c (n : ℕ) := (qExpansion 1 f).coeff n
  let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
  have hsum (s : ℂ) (hs : 2 < s.re) : HasSum (LSeries.term c s) (L s) := by
    have h := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := s) (by push_cast; linarith)
    rw [hw] at h
    simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    refine h.congr_fun fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hs0]
    · rw [LSeries.term_of_ne_zero hn.ne']
  have habs : LSeries.abscissaOfAbsConv c < ⊤ :=
    lt_of_le_of_lt (LSeriesSummable.abscissaOfAbsConv_le
      ((hsum 3 (by norm_num)).summable : LSeriesSummable c 3)) (by simp)
  have hlim : Tendsto (fun x : ℝ ↦ L x) atTop (nhds (c 1)) := by
    refine (LSeries.tendsto_atTop habs).congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    exact (hsum (x : ℂ) (by simpa only [Complex.ofReal_re] using hx)).tsum_eq
  have hne : L ≠ 0 := by
    intro hz
    have hzlim : Tendsto (fun x : ℝ ↦ L x) atTop (nhds (0 : ℂ)) := by
      simp [hz]
    exact h1 (tendsto_nhds_unique hlim hzlim)
  have horder : analyticOrderAt L 1 ≠ ⊤ := by
    exact mt ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 1
      (fun z ↦ (CuspForm.differentiable_L _ f).analyticAt z)).mp) hne
  exact ⟨_, (ENat.natCast_toNat_eq_self.mpr horder).symm⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2.H3 := by
  intro h0 h1 hup hlow E _ N _ f hmatch
  have hc1 : (qExpansion 1 f).coeff 1 ≠ 0 := by
    rw [hmatch 1 le_rfl, LFunction_one]
    norm_num
  obtain ⟨a, ha⟩ := cusp_has_finite_central_order
    (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f hc1
  have hF := (CuspForm.differentiable_L (two_pos : (0 : ℤ) < 2) f).analyticAt (1 : ℂ)
  obtain ⟨hlo, hne⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hF).mp ha
  refine ⟨a, hlo, hne, ?_⟩
  rcases Nat.lt_or_ge a 2 with ha2 | ha2
  · interval_cases a
    · rw [iteratedDeriv_zero] at hne
      exact (pow_zero 2).trans (h0 E N f hmatch hne).symm
    · have hz := hlo 0 one_pos
      rw [iteratedDeriv_zero] at hz
      rw [iteratedDeriv_one] at hne
      exact (pow_one 2).trans (h1 E N f hmatch hz hne).symm
  · exact le_antisymm (hlow E N f hmatch a ha2 hlo hne) (hup E N f hmatch a ha2 hlo hne)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2
