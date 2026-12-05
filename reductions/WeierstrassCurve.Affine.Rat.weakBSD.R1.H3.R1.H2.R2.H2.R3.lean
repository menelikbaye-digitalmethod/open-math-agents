import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2
import Mathlib

-- Credit: @perturbedmuffin

/-! Absolute convergence and equality on an unbounded set of real arguments recover
the normalized multiplicative Fourier coefficients of the modular form. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R3

open Filter LSeries
open scoped Topology

private theorem cusp_sum (N : ℕ) [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2)
    {s : ℂ} (hs : 2 < s.re) :
    HasSum (LSeries.term (fun n => (UpperHalfPlane.qExpansion 1 f).coeff n) s)
      (ModularForm.L (two_pos : (0 : ℤ) < 2) f s) := by
  have h := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := s)
    (by push_cast; linarith)
  have hw := CongruenceSubgroup.strictWidthInfty_Gamma0 N
  rw [hw] at h
  have hs₀ : s ≠ 0 := by
    intro hs₀
    rw [hs₀] at hs
    norm_num at hs
  have hterm : LSeries.term (fun n => (UpperHalfPlane.qExpansion 1 f).coeff n) s =
      (fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ s) :=
    funext fun n => LSeries.term_of_ne_zero' hs₀ _ n
  rw [hterm]
  simpa only [Complex.ofReal_one, Complex.one_cpow, one_mul] using h

private theorem coeff_eq_of_frequently_eq {f g : ℕ → ℂ}
    (hf : LSeriesSummable f 4) (hg : LSeriesSummable g 4)
    (he : ∃ᶠ x : ℝ in atTop, LSeries f x = LSeries g x) :
    ∀ n ≠ 0, f n = g n := by
  let d (n : ℕ) : ℂ := if n = 0 then 0 else f n - g n
  have hd {n : ℕ} (hn : n ≠ 0) : d n = (f - g) n := if_neg hn
  have habs : abscissaOfAbsConv d < ⊤ := by
    rw [abscissaOfAbsConv_congr hd]
    exact ((hf.sub hg).abscissaOfAbsConv_le).trans_lt (EReal.coe_lt_top _)
  have hz : ∃ᶠ x : ℝ in atTop, LSeries d x = 0 := by
    apply (he.and_eventually (eventually_ge_atTop (4 : ℝ))).mono
    rintro x ⟨h, hx⟩
    have hx' : (4 : ℂ).re ≤ (x : ℂ).re := by simpa using hx
    rw [LSeries_congr hd, LSeries_sub (hf.of_re_le_re hx') (hg.of_re_le_re hx'), h, sub_self]
  have hzero : ∀ n : ℕ, d n = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        cases n with
        | zero => rfl
        | succ n =>
            have hlim := LSeries.tendsto_cpow_mul_atTop
              (n := n) (fun m hm => ih m (Nat.lt_succ_of_le hm)) habs
            apply norm_le_zero_iff.mp
            apply le_of_tendsto_of_frequently hlim.norm
            exact hz.mono fun x hx => by simp [hx]
  intro n hn
  exact sub_eq_zero.mp ((hd hn).symm.trans (hzero n))

/-- The registered Dirichlet series converges at one real argument. -/
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) 4

/-- Analytic rational modularity in a cofinal real comparison form. -/
def H2 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∃ (N : ℕ) (hN : 0 < N),
      letI : NeZero N := ⟨hN.ne'⟩
      ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2,
        ∃ᶠ x : ℝ in atTop,
          ModularForm.L (two_pos : (0 : ℤ) < 2) f x = E.LSeries x

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2.H2 := by
  intro summable_curve modularity A B hAB
  let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
  obtain ⟨N, hN, hform⟩ := modularity A B hAB
  let _ : NeZero N := ⟨hN.ne'⟩
  obtain ⟨f, he⟩ := hform
  let a (n : ℕ) := (UpperHalfPlane.qExpansion 1 f).coeff n
  let b (n : ℕ) : ℂ := E.LFunction n
  have hmatch : ∃ᶠ x : ℝ in atTop, LSeries a x = LSeries b x := by
    apply (he.and_eventually (eventually_gt_atTop (2 : ℝ))).mono
    rintro x ⟨hx, hx'⟩
    have h := cusp_sum N f (s := (x : ℂ)) (by simpa using hx')
    exact h.tsum_eq.trans hx
  have hc : ∀ n ≠ 0, a n = b n := coeff_eq_of_frequently_eq
    (cusp_sum N f (s := 4) (by norm_num)).summable (summable_curve A B hAB) hmatch
  have hmul := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2.isMultiplicative_LFunction E
  have h1 : a 1 = 1 := (hc 1 (by decide)).trans (by
    change (E.LFunction 1 : ℂ) = 1
    exact_mod_cast hmul.map_one)
  refine ⟨N, hN, f, h1, ?_, fun p hp k _ => hc (p ^ k) (pow_ne_zero _ hp.ne_zero)⟩
  change ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n
  intro m n hmn
  rcases eq_or_ne m 0 with rfl | hm
  · have hn : n = 1 := by simpa using hmn
    subst n
    rw [zero_mul, h1, mul_one]
  rcases eq_or_ne n 0 with rfl | hn
  · have hm₁ : m = 1 := by simpa using hmn
    subst m
    rw [mul_zero, h1, one_mul]
  rw [hc _ (mul_ne_zero hm hn), hc m hm, hc n hn]
  dsimp only [b]
  exact_mod_cast hmul.map_mul_of_coprime hmn

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R3
