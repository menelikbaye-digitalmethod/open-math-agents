import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1
-- Credit: @rorcores
--
-- The parent step asks for a meromorphic continuation of L(E, s) whose order at s = 1 is a natural
-- number (the Hasse-Weil conjecture over ℚ, with the order of vanishing well defined). It follows
-- from two statements that are already nodes of this tree, and the reduction proves the rest.
-- H1: modularity. E has the q-expansion coefficients of a weight 2 cusp form of some level N.
--     PUBLISHED THEOREM (Wiles 1995, Taylor-Wiles 1995, Breuil-Conrad-Diamond-Taylor 2001), without a
--     Lean proof. Same statement, word for word, as the open step
--     WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2: a proof of one is a proof of the other.
-- H2: the Dirichlet series of E converges absolutely on Re s > 3/2 (it follows from the Hasse
--     bound). Same statement as the step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1, which
--     is proved in Lean in this repository.
-- What main adds:
--   1. the Hecke L-function of the cusp form is entire (CuspForm.differentiable_L) and is the
--      Dirichlet series of E on Re s > 2 (CuspForm.hasSum_L), hence on Re s > 3/2 by H2 and the
--      identity theorem on that half-plane: it is an entire continuation of L(E, s);
--   2. the L-function of a Weierstrass curve over a number field is a multiplicative arithmetic
--      function, so its first coefficient is 1 (isMultiplicative_LFunction, LFunction_one). No
--      finiteness of residue fields is needed: a residue field is finite of prime power order, or
--      infinite, and then the local factor of Mathlib is 1 by its junk value;
--   3. hence, by H2, the L-series is not identically zero on Re s > 3/2 (exists_LSeries_ne_zero:
--      a Dirichlet series with a nonzero coefficient and a finite abscissa of absolute convergence
--      is not eventually zero on the real axis);
--   4. so the continuation is not identically zero, its order of vanishing at 1 is finite, and for
--      a function analytic at 1 the meromorphic order at 1 is that order, a natural number.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (s : ℂ), 3 / 2 < s.re →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

/-- The local power series of a Weierstrass curve has constant coefficient `1`. -/
theorem constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

/-- The local Euler factor of a Weierstrass curve is a multiplicative arithmetic function,
whether or not the residue field is finite. -/
theorem isMultiplicative_localEulerFactor (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  by_cases h : 1 < Nat.card (IsLocalRing.ResidueField R)
  · have hfin : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      have := Fintype.ofFinite (IsLocalRing.ResidueField R)
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card _
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _
      (constantCoeff_localPowerSeries R W)
  · have h1 : ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R))
        (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, h, constantCoeff_localPowerSeries]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

/-- The L-function of a Weierstrass curve over a number field is multiplicative. -/
theorem isMultiplicative_LFunction {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _
    fun p ↦ isMultiplicative_localEulerFactor _ _

/-- The first coefficient of the L-function of a Weierstrass curve is `1`. -/
theorem LFunction_one {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction 1 = 1 :=
  (isMultiplicative_LFunction W).map_one

/-- If the Dirichlet series of `W` converges absolutely on `Re s > 3/2`, it is not identically
zero there. -/
theorem exists_LSeries_ne_zero {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (W.LFunction n : ℂ)) s) :
    ∃ s : ℂ, 3 / 2 < s.re ∧ W.LSeries s ≠ 0 := by
  have habs : LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (W.LFunction n : ℂ)) ≤
      ((3 / 2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      hsum y (by simpa using hy)
  have hne : ¬ ((fun x : ℝ ↦ LSeries (fun n : ℕ ↦ (W.LFunction n : ℂ)) x) =ᶠ[Filter.atTop] 0) := by
    rw [LSeries_eventually_eq_zero_iff']
    rintro (h0 | htop)
    · have := h0 1 one_ne_zero
      simp [LFunction_one] at this
    · rw [htop] at habs
      exact absurd habs (by simp)
  have hfreq : ∃ᶠ x : ℝ in Filter.atTop,
      LSeries (fun n : ℕ ↦ (W.LFunction n : ℂ)) x ≠ 0 := by
    rw [Filter.EventuallyEq] at hne
    exact Filter.not_eventually.mp hne
  obtain ⟨x, hx0, hx⟩ := (hfreq.and_eventually (Filter.eventually_gt_atTop (3 / 2 : ℝ))).exists
  exact ⟨(x : ℂ), by simpa using hx, hx0⟩

/-- For a group of width one at the cusp at infinity, the Hecke L-function of a cusp form of
weight two is its Dirichlet series on `Re s > 2`. -/
theorem L_eq_LSeries_of_two_lt {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2]
    (hw : Γ.strictWidthInfty = 1) (f : F) (c : ℕ → ℂ)
    (hc : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = c n)
    {s : ℂ} (hs : 2 < s.re) :
    ModularForm.L (two_pos : (0 : ℤ) < 2) f s = LSeries c s := by
  have h := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := s) (by push_cast; linarith)
  rw [hw] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    linarith
  have he : LSeries.term c s =
      fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ s := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hs0]
    · rw [LSeries.term_of_ne_zero hn.ne', hc n hn]
  show ModularForm.L (two_pos : (0 : ℤ) < 2) f s = ∑' n, LSeries.term c s n
  rw [he]
  exact h.tsum_eq.symm

/-- An entire function that is a Dirichlet series on `Re s > 2` is that Dirichlet series on
`Re s > 3/2` when the series converges absolutely there. -/
theorem eq_LSeries_of_three_halves_lt {c : ℕ → ℂ}
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable c s) {M : ℂ → ℂ}
    (hM : Differentiable ℂ M) (h : ∀ s : ℂ, 2 < s.re → M s = LSeries c s)
    {s : ℂ} (hs : 3 / 2 < s.re) : M s = LSeries c s := by
  have habs : LSeries.abscissaOfAbsConv c ≤ ((3 / 2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      hsum y (by simpa using hy)
  have hsub : {z : ℂ | (3 / 2 : ℝ) < z.re} ⊆ {z : ℂ | LSeries.abscissaOfAbsConv c < z.re} :=
    fun z hz ↦ lt_of_le_of_lt habs (by exact_mod_cast hz)
  have hconv : Convex ℝ {z : ℂ | (3 / 2 : ℝ) < z.re} := convex_halfSpace_re_gt _
  have h3 : (3 : ℂ) ∈ {z : ℂ | (3 / 2 : ℝ) < z.re} := by
    show (3 / 2 : ℝ) < (3 : ℂ).re
    norm_num
  have hev : M =ᶠ[nhds (3 : ℂ)] LSeries c := by
    have hopen : IsOpen {z : ℂ | 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (2 : ℝ) < (3 : ℂ).re by norm_num)] with z hz
    exact h z hz
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ ↦ hM.analyticAt z) ((LSeries_analyticOnNhd c).mono hsub)
    hconv.isPreconnected h3 hev (show (3 / 2 : ℝ) < s.re by exact_mod_cast hs)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H1 := by
  intro h1 h2 E hE
  obtain ⟨N, hN, f, hf⟩ := h1 E
  haveI : NeZero N := ⟨hN.ne'⟩
  have hdiff : Differentiable ℂ (ModularForm.L (two_pos : (0 : ℤ) < 2) f) :=
    CuspForm.differentiable_L _ f
  have hLs : ∀ s : ℂ, 3 / 2 < s.re →
      ModularForm.L (two_pos : (0 : ℤ) < 2) f s = E.LSeries s := fun s hs ↦
    eq_LSeries_of_three_halves_lt (h2 E) hdiff
      (fun z hz ↦ L_eq_LSeries_of_two_lt (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f _ hf hz) hs
  obtain ⟨s, hs, hne⟩ := exists_LSeries_ne_zero E (h2 E)
  have han : AnalyticAt ℂ (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 := hdiff.analyticAt 1
  have hfin : analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ ⊤ := by
    intro htop
    have hzero : Set.EqOn (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 0 Set.univ :=
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (fun z _ ↦ hdiff.analyticAt z) isPreconnected_univ (Set.mem_univ 1)
        (analyticOrderAt_eq_top.mp htop)
    exact hne ((hLs s hs).symm.trans (hzero (Set.mem_univ s)))
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  refine ⟨ModularForm.L (two_pos : (0 : ℤ) < 2) f, n,
    ⟨fun z ↦ (hdiff.analyticAt z).meromorphicAt, hLs⟩, ?_⟩
  rw [han.meromorphicOrderAt_eq, ← hn]
  rfl

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R1
