import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4

/-!
# Finite vanishing order at 1 of the Hecke L-function of a rational elliptic curve

Direct proof of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H1`:
1. `ModularForm.L _ f` is entire (`CuspForm.differentiable_L`).
2. If its analytic order at `1` were `⊤`, the identity theorem makes it identically `0`, so
   `LSeries (E.LFunction ·)` is eventually `0` on `ℝ` via `hecke_eq_dirichlet_of_two_lt`.
3. By `LSeries_eventually_eq_zero_iff'`, either `E.LFunction 1 = 0` (impossible since `E.LFunction`
   is an Euler product of multiplicative local Euler factors, giving `E.LFunction 1 = 1`) or its
   abscissa of absolute convergence is `⊤` (contradicting `CuspForm.hasSum_L` at `3`).
-/

open Filter ArithmeticFunction WeierstrassCurve

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4.H1 := by
  intro E _ N _ f hc
  let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
  have hdiff : Differentiable ℂ L := CuspForm.differentiable_L _ f
  match ha : analyticOrderAt L 1 with
  | (a : ℕ) => exact ⟨a, (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hdiff.analyticAt 1)).mp ha⟩
  | ⊤ =>
    exfalso
    let c : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    have h0 : (fun x : ℝ ↦ LSeries c x) =ᶠ[atTop] 0 := by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      rw [← OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.hecke_eq_dirichlet_of_two_lt
        (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f c hc (by simpa using hx)]
      exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (fun w _ ↦ hdiff.analyticAt w) isPreconnected_univ (Set.mem_univ 1)
        (analyticOrderAt_eq_top.mp ha) (Set.mem_univ (x : ℂ))
    rcases LSeries_eventually_eq_zero_iff'.mp h0 with h | h
    · have h1 : E.LFunction 1 = 1 := (isMultiplicative_eulerProduct _ fun p ↦ by
        unfold localEulerFactor
        let R := IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)
        by_cases hq : 1 < Nat.card R
        · have := Nat.finite_of_card_ne_zero (Nat.ne_zero_of_lt hq)
          have := Fintype.ofFinite R
          exact isMultiplicative_ofPowerSeries_of_isPrimePow _
            ((Nat.card_eq_fintype_card (α := R)).symm ▸ FiniteField.isPrimePow_card R) _
            (by simp [localPowerSeries])
        · convert isMultiplicative_one
          ext n; simp [ofPowerSeries, hq, localPowerSeries, R]).map_one
      simpa [c, h1] using h 1 one_ne_zero
    · have hsum : LSeriesSummable c 3 := by
        have hs := (CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := 3) (by norm_num)).summable
        rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at hs
        exact hs.congr fun n ↦ by cases n <;> simp [LSeries.term, hc, c]
      exact (h ▸ hsum.abscissaOfAbsConv_le).not_gt (by simp)
