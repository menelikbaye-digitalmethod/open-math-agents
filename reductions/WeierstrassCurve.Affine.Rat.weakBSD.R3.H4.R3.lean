import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4
-- Credit: @mforgacs7
--
-- Modularity route for the analytic rank at least two case, with the two inequalities
-- between the Mordell-Weil rank and the analytic rank separated.
--
-- H1: absolute convergence of the elliptic Dirichlet series on Re(s) > 3/2 (the Hasse bound;
--     the same statement as the merged step weakBSD.R1.H3.R1.H1, already proved there).
-- H2: modularity: a weight-two cusp form for Gamma0(N) with the elliptic Fourier coefficients
--     (Wiles, Taylor-Wiles, Breuil-Conrad-Diamond-Taylor; same statement as weakBSD.R1.H3.R1.H2).
-- H3: rank at most the analytic rank: if the Hecke L-function of such a form has its first
--     nonzero Taylor coefficient at s = 1 in degree n >= 2, then rk E(Q) <= n.
-- H4: rank at least the analytic rank, under the same premises: n <= rk E(Q).
--
-- The given meromorphic continuation L and the entire Hecke L-function M of the form are both
-- meromorphic continuations of the elliptic L-series (M agrees with it on Re(s) > 2 by the
-- coefficient identity, hence on Re(s) > 3/2 by absolute convergence and the identity
-- theorem), so the proved HasseWeil.HasMeromorphicContinuation.unique makes them agree on a
-- punctured neighbourhood of 1. Their orders at 1 coincide, the Taylor criterion turns the
-- order of M into the derivative conditions, and H3 and H4 give the rank.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3

/-- Absolute convergence of the L-series of an elliptic curve over `ℚ` on `Re s > 3/2`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (s : ℂ), 3 / 2 < s.re →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

/-- Modularity: a weight-two cusp form for `Γ₀(N)` with the Fourier coefficients of `E`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- The Mordell-Weil rank is at most an analytic rank `n ≥ 2`, read off the Hecke L-function of
a matching cusp form. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ n : ℕ, 2 ≤ n →
      (∀ j : ℕ, j < n → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv n (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      Module.finrank ℤ E.Point ≤ n

/-- The Mordell-Weil rank is at least an analytic rank `n ≥ 2`, read off the Hecke L-function of
a matching cusp form. -/
def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ n : ℕ, 2 ≤ n →
      (∀ j : ℕ, j < n → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv n (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      n ≤ Module.finrank ℤ E.Point


/-- (1) For a group of width one at `∞`, the Hecke L-function of a weight-two cusp form is the
Dirichlet series of any sequence that agrees with its `q`-expansion coefficients for `n ≥ 1`,
on the half-plane `Re s > 2` where the modular series converges. -/
theorem hecke_eq_dirichlet_of_two_lt {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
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
  rw [← he] at h
  exact h.tsum_eq.symm

/-- (2) An entire function that equals a Dirichlet series on `Re s > 2` equals it on
`Re s > 3/2` as soon as the series converges absolutely there. -/
theorem eq_LSeries_of_summable {c : ℕ → ℂ}
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable c s) {M : ℂ → ℂ}
    (hM : Differentiable ℂ M) (h : ∀ s : ℂ, 2 < s.re → M s = LSeries c s)
    {s : ℂ} (hs : 3 / 2 < s.re) : M s = LSeries c s := by
  have habs : LSeries.abscissaOfAbsConv c ≤ ((3 / 2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      hsum y (by simpa using hy)
  have hc : AnalyticOnNhd ℂ (LSeries c) {z : ℂ | 3 / 2 < z.re} :=
    (LSeries_analyticOnNhd c).mono fun z hz ↦
      lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr hz)
  have hev : M =ᶠ[nhds (3 : ℂ)] LSeries c := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℝ) < (3 : ℂ).re by norm_num)] with z hz
    exact h z hz
  have hMa : AnalyticOnNhd ℂ M {z : ℂ | 3 / 2 < z.re} := fun z _ ↦ hM.analyticAt z
  exact hMa.eqOn_of_preconnected_of_eventuallyEq hc (convex_halfSpace_re_gt _).isPreconnected
    (show (3 / 2 : ℝ) < (3 : ℂ).re by norm_num) hev hs

/-- The order of an entire function at `1` determines its Taylor coefficients there. -/
theorem taylor_of_meromorphicOrderAt {M : ℂ → ℂ} (hM : Differentiable ℂ M) {n : ℕ}
    (h : meromorphicOrderAt M 1 = n) :
    (∀ j : ℕ, j < n → iteratedDeriv j M 1 = 0) ∧ iteratedDeriv n M 1 ≠ 0 := by
  have han : AnalyticAt ℂ M 1 := hM.analyticAt 1
  rw [han.meromorphicOrderAt_eq] at h
  have ho : analyticOrderAt M 1 = n := by
    cases hc : analyticOrderAt M 1 with
    | top => rw [hc] at h; exact absurd h (by simp)
    | coe m =>
      rw [hc] at h
      have hm' : ((m : ℤ) : WithTop ℤ) = ((n : ℤ) : WithTop ℤ) := h
      have hm : (m : ℤ) = n := WithTop.coe_inj.mp hm'
      exact_mod_cast hm
  exact (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero han).mp ho

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H4 := by
  intro h1 h2 h3 h4 E hE L n hL hn hord
  obtain ⟨N, hN, f, hc⟩ := h2 E
  have : NeZero N := ⟨hN.ne'⟩
  have hdiff : Differentiable ℂ (ModularForm.L (two_pos : (0 : ℤ) < 2) f) :=
    CuspForm.differentiable_L _ f
  have hM : HasseWeil.HasMeromorphicContinuation E (ModularForm.L (two_pos : (0 : ℤ) < 2) f) := by
    refine ⟨fun z ↦ (hdiff.analyticAt z).meromorphicAt, ?_⟩
    intro z hz
    exact eq_LSeries_of_summable (h1 E) hdiff
      (fun w hw ↦ hecke_eq_dirichlet_of_two_lt
        (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f _ hc hw) hz
  have hordM : meromorphicOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = n := by
    rw [← meromorphicOrderAt_congr (hL.unique hM 1)]
    exact hord
  obtain ⟨hlow, hne⟩ := taylor_of_meromorphicOrderAt hdiff hordM
  exact le_antisymm (h3 E N f hc n hn hlow hne) (h4 E N f hc n hn hlow hne)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3
