import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3
-- Credit: @mforgacs7
--
-- Modularity route for the corrected rank r(E) = rk E(Q) + log2 #V, where V is the group of
-- infinitely 2-divisible classes of order dividing 2 in Sha(E), with the two directions of the
-- order equality separated.
--
-- H1: absolute convergence of the elliptic Dirichlet series on Re(s) > 3/2 (the Hasse bound;
--     the same statement as the merged step weakBSD.R1.H3.R1.H1, already proved there).
-- H2: modularity: a weight-two cusp form for Gamma0(N) with the elliptic Fourier coefficients
--     (Wiles, Taylor-Wiles, Breuil-Conrad-Diamond-Taylor; same statement as weakBSD.R1.H3.R1.H2).
-- H3: lower bound, analytic order >= r(E): the Taylor coefficients of the Hecke L-function
--     of any such form vanish at s = 1 below r(E).
-- H4: upper bound, analytic order <= r(E): some Taylor coefficient of order at most r(E)
--     is nonzero.
--
-- Each hypothesis follows from the target (any two meromorphic continuations have the same
-- order at 1), and the two order bounds are the two independent halves of the rank part of
-- BSD in its 2-adic Selmer-corank form. The cusp form L-function is entire, agrees with the
-- elliptic L-series on Re(s) > 2, hence on Re(s) > 3/2 by absolute convergence and the
-- identity theorem; H3 and H4 force the first nonzero Taylor coefficient to sit exactly at
-- r(E), and the Taylor criterion gives the meromorphic order.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2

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

/-- Lower bound: the Hecke L-function of such a form vanishes at `1` to order at least
`rk E(ℚ) + log₂ #V`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∀ j : ℕ, j < Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) →
      iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0

/-- Upper bound: the Hecke L-function of such a form vanishes at `1` to order at most
`rk E(ℚ) + log₂ #V`. -/
def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∃ j : ℕ, j ≤ Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) ∧
      iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0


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

/-- (4) The Taylor criterion: for an entire function, vanishing of the derivatives of order
`< a` at `1` and a nonzero derivative of order `a` say that the meromorphic order at `1` is `a`. -/
theorem meromorphicOrderAt_of_taylor {M : ℂ → ℂ} (hM : Differentiable ℂ M) {a : ℕ}
    (hlow : ∀ j : ℕ, j < a → iteratedDeriv j M 1 = 0) (hne : iteratedDeriv a M 1 ≠ 0) :
    meromorphicOrderAt M 1 = a := by
  have han : AnalyticAt ℂ M 1 := hM.analyticAt 1
  have ho : analyticOrderAt M 1 = a :=
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero han).mpr ⟨hlow, hne⟩
  rw [han.meromorphicOrderAt_eq, ho]
  rfl

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2.H3 := by
  intro h1 h2 h3 h4 E hE
  obtain ⟨N, hN, f, hc⟩ := h2 E
  have : NeZero N := ⟨hN.ne'⟩
  have hdiff : Differentiable ℂ (ModularForm.L (two_pos : (0 : ℤ) < 2) f) :=
    CuspForm.differentiable_L _ f
  intro V
  have hlow : ∀ j : ℕ, j < Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) →
      iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0 := h3 E N f hc
  have hup : ∃ j : ℕ, j ≤ Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) ∧
      iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 := h4 E N f hc
  obtain ⟨j, hj, hne⟩ := hup
  have hjr : j = Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) := by
    by_contra h
    exact hne (hlow j (lt_of_le_of_ne hj h))
  rw [hjr] at hne
  refine ⟨ModularForm.L (two_pos : (0 : ℤ) < 2) f, ⟨?_, ?_⟩,
    meromorphicOrderAt_of_taylor hdiff hlow hne⟩
  · exact fun z ↦ (hdiff.analyticAt z).meromorphicAt
  · intro z hz
    exact eq_LSeries_of_summable (h1 E) hdiff
      (fun w hw ↦ hecke_eq_dirichlet_of_two_lt
        (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f _ hc hw) hz

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2
