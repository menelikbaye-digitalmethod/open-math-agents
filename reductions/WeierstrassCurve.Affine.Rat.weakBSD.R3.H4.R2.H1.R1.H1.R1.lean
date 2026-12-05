import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H1_R1

-- The modularity theorem supplies a matching cusp form. Hecke continuation extends its series.
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

-- Absolute convergence on the elliptic half-plane.
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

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

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1.H1 := by
  intro form conv E _
  obtain ⟨N, hN, f, hc⟩ := form E
  letI : NeZero N := ⟨hN.ne'⟩
  have hd := CuspForm.differentiable_L (two_pos : (0 : ℤ) < 2) f
  exact ⟨_, (fun z => hd.analyticAt z), fun s hs =>
    eq_LSeries_of_summable (conv E) hd (fun w hw =>
      hecke_eq_dirichlet_of_two_lt (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f _ hc hw) hs⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H1_R1
