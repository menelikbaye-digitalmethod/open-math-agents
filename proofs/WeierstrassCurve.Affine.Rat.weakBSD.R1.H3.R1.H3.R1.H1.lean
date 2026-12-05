import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1
import Mathlib

/-!
# The Hecke L-function of a nonzero weight-two cusp form has finite order at `s = 1`

Step `H1` of the reduction `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R1`: for a nonzero
cusp form `f` of weight two on `Γ₀(N)`, the entire function `ModularForm.L f` has finite order of
vanishing at `1`, that is `analyticOrderAt (ModularForm.L f) 1` is a natural number.

Credit: @mht77

## The argument

Suppose the order is infinite. Then `ModularForm.L f` vanishes near `1`, hence everywhere, since
it is entire (`CuspForm.differentiable_L`). On `Re s > 2` it is the Dirichlet series of the
`q`-expansion coefficients `c n` of `f` (`CuspForm.hasSum_L`, in the form
`hecke_eq_dirichlet_of_two_lt` proved by @carterleffen in the reduction
`WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1`). That series converges absolutely at `s = 3`, so
by uniqueness of Dirichlet coefficients (`LSeries_eventually_eq_zero_iff'`) every `c n` with
`n ≠ 0` is zero. The coefficient `c 0` of a cusp form is zero as well, so the `q`-expansion of `f`
is zero and therefore `f = 0` (`UpperHalfPlane.qExpansion_eq_zero_iff`), a contradiction.

This is a statement about cusp forms only. It says that the L-function is not identically zero;
it gives no information on the value of the order.
-/

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1.H1 := by
  intro N _ f hf
  have hw := CongruenceSubgroup.strictWidthInfty_Gamma0 N
  have hper : (1 : ℝ) ∈
      ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods :=
    hw ▸ Subgroup.strictWidthInfty_mem_strictPeriods _
  have hdiff : Differentiable ℂ (ModularForm.L (two_pos : (0 : ℤ) < 2) f) :=
    CuspForm.differentiable_L _ f
  have hfin : analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hzero : ∀ s, ModularForm.L (two_pos : (0 : ℤ) < 2) f s = 0 := fun s ↦
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (U := Set.univ)
        (fun z _ ↦ hdiff.analyticAt z) isPreconnected_univ (Set.mem_univ 1) htop (Set.mem_univ s)
    set c : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n with hc
    have hL : ∀ s : ℂ, 2 < s.re → ModularForm.L (two_pos : (0 : ℤ) < 2) f s = LSeries c s :=
      fun s hs ↦ OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.hecke_eq_dirichlet_of_two_lt
        hw f c (fun n _ ↦ rfl) hs
    have hev : (fun x : ℝ ↦ LSeries c x) =ᶠ[Filter.atTop] 0 := by
      filter_upwards [Filter.eventually_gt_atTop 2] with x hx
      rw [← hL x (by simpa using hx)]
      exact hzero x
    rcases LSeries_eventually_eq_zero_iff'.mp hev with h0 | habs
    · apply hf
      have hq : UpperHalfPlane.qExpansion 1 f = 0 := by
        ext n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simpa using CuspFormClass.qExpansion_coeff_zero f one_pos hper
        · simpa using h0 n hn.ne'
      have : Fact (IsCusp OnePoint.infty
          ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))) :=
        ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hper⟩
      have hzf : (f : UpperHalfPlane → ℂ) = 0 :=
        (UpperHalfPlane.qExpansion_eq_zero_iff one_pos
          (SlashInvariantFormClass.periodic_comp_ofComplex f hper)
          (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f)).mp hq
      exact DFunLike.coe_injective hzf
    · have h3 := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := 3) (by norm_num)
      rw [hw] at h3
      have hsum : LSeriesSummable c 3 := by
        have he : LSeries.term c 3 =
            fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ (3 : ℂ) := by
          funext n
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          · rw [LSeries.term_of_ne_zero hn.ne']
        rw [LSeriesSummable, he]
        exact h3.summable
      have := hsum.abscissaOfAbsConv_le
      rw [habs] at this
      simp at this
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hfin
  exact ⟨a, ha.symm⟩
