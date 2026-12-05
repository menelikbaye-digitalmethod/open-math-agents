import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2
import Mathlib

/-! Transfer of meromorphic continuation across finite Dirichlet convolution corrections. -/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H1
-- Credit: @Whamp

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1

open Filter
open scoped Topology

/-- The elliptic and modular coefficients agree after finite Dirichlet convolution
corrections. In particular, matching every bad Euler factor is unnecessary. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (N : ℕ) (_ : NeZero N)
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
      (g A B : ArithmeticFunction ℂ),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = g n) ∧
      (Function.support A).Finite ∧ (Function.support B).Finite ∧ A 1 = 1 ∧
      (E.LFunction : ArithmeticFunction ℂ) * A = g * B

/-- Absolute convergence of the registered elliptic Dirichlet series. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (s : ℂ), 3/2 < s.re →
    LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) s

private theorem finite_summable {f : ℕ → ℂ} (hf : (Function.support f).Finite) (s : ℂ) :
    LSeriesSummable f s := by
  apply summable_of_hasFiniteSupport
  apply hf.subset
  intro n hn
  contrapose! hn
  simp_all [Function.mem_support, LSeries.term_def]

private theorem finite_analytic {f : ℕ → ℂ} (hf : (Function.support f).Finite) (s : ℂ) :
    AnalyticAt ℂ (LSeries f) s := by
  apply LSeries_analyticOnNhd f
  have h := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := s.re-1)
    (fun z _ => finite_summable hf z)
  exact lt_of_le_of_lt h (EReal.coe_lt_coe_iff.mpr (by linarith))

/-- The normalized finite Dirichlet denominator is nonzero off a discrete set.
At its zeros the registered half-plane values can be filled in without changing
the meromorphic germ. -/
private theorem remove_denominator {F M D : ℂ → ℂ} (hM : Meromorphic M)
    (hD : ∀ s, AnalyticAt ℂ D s) (hne : ∃ z, D z ≠ 0)
    (he : ∀ s : ℂ, 3/2 < s.re → M s = F s * D s) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3/2 < s.re → L s = F s := by
  classical
  let L (s : ℂ) := if 3/2 < s.re then F s else M s / D s
  refine ⟨L, fun z => ?_, fun s hs => if_pos hs⟩
  have hA : AnalyticOnNhd ℂ D Set.univ := fun z _ => hD z
  have hz := hA.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ
  obtain ⟨w, hw⟩ := hne
  have hreg := hz.resolve_left (fun hh => hw (hh (Set.mem_univ w)))
  have hpun : ∀ᶠ u in 𝓝[≠] z, D u ≠ 0 := by
    change {u | D u ≠ 0} ∈ 𝓝[≠] z
    simpa only [Set.compl_univ, Set.union_empty] using!
      (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hreg z (Set.mem_univ z))
  apply (MeromorphicAt.meromorphicAt_congr (f := fun u => M u / D u) (g := L) ?_).mp
  · exact (hM z).div (hD z).meromorphicAt
  · filter_upwards [hpun] with u hu
    by_cases h : 3/2 < u.re
    · simpa [L,h] using (div_eq_iff hu).mpr (he u h)
    · simp [L,h]

-- The next two analytic lemmas adapt @carterleffen’s merged Rat.weakBSD.R1.H3.R1 proof.
/-- (1) For a group of width one at `∞`, the Hecke L-function of a weight-two cusp form is the
Dirichlet series of any sequence that agrees with its `q`-expansion coefficients for `n ≥ 1`,
on the half-plane `Re s > 2` where the modular series converges. -/
theorem hecke_hasSum {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2]
    (hw : Γ.strictWidthInfty = 1) (f : F) (c : ℕ → ℂ)
    (hc : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = c n)
    {s : ℂ} (hs : 2 < s.re) :
    LSeriesHasSum c s (ModularForm.L (two_pos : (0 : ℤ) < 2) f s) := by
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
  exact h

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



theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro hmod hsum E hE
  obtain ⟨N, hN, f, g, A, B, hg, hA, hB, h1, hconv⟩ := hmod E
  let F := ModularForm.L (two_pos : (0 : ℤ) < 2) f
  let M (s : ℂ) := F s * LSeries B s
  have hm (s : ℂ) : AnalyticAt ℂ M s :=
    ((CuspForm.differentiable_L (two_pos : (0 : ℤ) < 2) f).analyticAt s).mul (finite_analytic hB s)
  have hsA := finite_summable hA
  have h0 : LSeries.abscissaOfAbsConv A ≤ (0 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y _ => hsA y
  have ht := LSeries.tendsto_atTop (h0.trans_lt (EReal.coe_lt_top 0))
  have hne : ∃ z, LSeries A z ≠ 0 := by
    obtain ⟨x, hx⟩ := (ht.eventually_ne (h1 ▸ one_ne_zero)).exists
    exact ⟨x, hx⟩
  apply remove_denominator (fun z => (hm z).meromorphicAt) (finite_analytic hA) hne
  intro s hs
  let c := (E.LFunction : ArithmeticFunction ℂ) * A
  have hconvSum (z : ℂ) (hz : 3/2 < z.re) :
      LSeriesHasSum (c : ℕ → ℂ) z (E.LSeries z * LSeries A z) :=
    ArithmeticFunction.LSeriesHasSum_mul (hsum E z hz).LSeriesHasSum (hsA z).LSeriesHasSum
  have hh : M s = LSeries c s := eq_LSeries_of_summable
    (fun z hz => (hconvSum z hz).LSeriesSummable) (fun z => (hm z).differentiableAt) (by
      intro z hz
      have hf := hecke_hasSum (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f _ hg hz
      have ha := ArithmeticFunction.LSeriesHasSum_mul hf (finite_summable hB z).LSeriesHasSum
      exact ha.LSeries_eq.symm.trans (congrArg (fun k : ArithmeticFunction ℂ => LSeries k z) hconv.symm)) hs
  exact hh.trans (hconvSum s hs).LSeries_eq

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1
