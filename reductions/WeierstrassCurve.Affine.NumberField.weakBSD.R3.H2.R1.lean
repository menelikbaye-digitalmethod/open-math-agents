import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2
-- Credit: @iansltx

/-!
# A one-power growth bound and a reflection sign for the lower BSD inequality

For a finite meromorphic order `m` and algebraic rank `r`, sparse bounded samples rule out
`m < r - 1`. Comparing the first nonzero Laurent coefficient with its reflection rules out
`m = r - 1`, even when `r = 0`. Both hypotheses concern the punctured germ, not the value `L 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1

open Filter Topology

/-- Reflection of the punctured germ with central sign given by the algebraic rank. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ u : ℂ → ℂ, ContinuousAt u 1 ∧ u 1 = (-1 : ℂ) ^ Module.finrank ℤ E.Point ∧
      ∀ᶠ z in 𝓝[≠] (1 : ℂ), L (2 - z) = u z * L z

/-- A single bound on infinitely many samples, with one power of slack. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
      let t := 1 / ((n : ℂ) + 1)
      ‖t ^ (1 - (Module.finrank ℤ E.Point : ℤ)) * L (1 + t)‖ ≤ C

namespace Aux

/-- Reflecting the first nonzero Laurent term multiplies it by the sign of its exponent. -/
theorem reflect_order_sign {L u : ℂ → ℂ} {m : ℤ}
    (hL : MeromorphicAt L 1) (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ))
    (hu : ContinuousAt u 1)
    (hfe : ∀ᶠ z in 𝓝[≠] (1 : ℂ), L (2 - z) = u z * L z) :
    u 1 = (-1 : ℂ) ^ m := by
  obtain ⟨g, hga, hg1, hfac⟩ := (meromorphicOrderAt_eq_int_iff hL).mp hm
  have href : Tendsto (fun z : ℂ ↦ 2 - z) (𝓝[≠] 1) (𝓝[≠] 1) := by
    simp only [Tendsto, map_subLeft_nhdsNE, show (2 : ℂ) - 1 = 1 by norm_num, le_refl]
  have hg : Tendsto g (𝓝[≠] 1) (𝓝 (g 1)) := hga.continuousAt.continuousWithinAt.tendsto
  apply mul_right_cancel₀ hg1
  apply tendsto_nhds_unique_of_eventuallyEq (hu.continuousWithinAt.tendsto.mul hg)
    (tendsto_const_nhds.mul (hg.comp href))
  filter_upwards [hfe, hfac, href.eventually hfac, self_mem_nhdsWithin] with z he hz hrz hne
  change u z * g z = (-1 : ℂ) ^ m * g (2 - z)
  change z ≠ 1 at hne
  apply mul_left_cancel₀ (zpow_ne_zero m (sub_ne_zero.mpr hne))
  rw [hrz, hz] at he
  simp only [smul_eq_mul, show 2 - z - 1 = (-1 : ℂ) * (z - 1) by ring, mul_zpow] at he
  simpa only [mul_assoc, mul_left_comm, mul_comm] using he.symm

/-- Along any punctured approach, a frequently bounded sample rules out a pole of the product. -/
theorem order_lower_along {ι : Type*} {l : Filter ι} {u : ι → ℂ} {a : ℂ} {L : ℂ → ℂ} {k : ℤ}
    (hu : Tendsto u l (𝓝[≠] a)) (hL : MeromorphicAt L a)
    (hs : ∃ C : ℝ, ∃ᶠ i in l, ‖(u i - a) ^ k * L (u i)‖ ≤ C) :
    ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt L a := by
  obtain ⟨C, hC⟩ := hs
  cases h : meromorphicOrderAt L a with
  | top => exact le_top
  | coe m =>
    apply WithTop.coe_le_coe.mpr
    by_contra! hm
    have hneg : meromorphicOrderAt (((· - a) ^ k) * L) a < 0 := by
      rw [meromorphicOrderAt_mul (by fun_prop) hL, meromorphicOrderAt_zpow_id_sub_const, h,
        ← WithTop.coe_add]
      exact_mod_cast (show k + m < 0 by omega)
    have hlim := tendsto_norm_atTop_iff_cobounded.mpr
      ((tendsto_cobounded_of_meromorphicOrderAt_neg hneg).comp hu)
    exact hC ((hlim.eventually_gt_atTop C).mono fun _ hi ↦ not_le_of_gt hi)

private theorem sample_tendsto :
    Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℂ) + 1)) atTop (𝓝[≠] (1 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
  · simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
  · have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp [hn]

theorem sparse_order_lower {L : ℂ → ℂ} {r : ℕ} {m : ℤ}
    (hL : MeromorphicAt L 1) (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ))
    (hs : ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
      let t := 1 / ((n : ℂ) + 1)
      ‖t ^ (1 - (r : ℤ)) * L (1 + t)‖ ≤ C) :
    (r : ℤ) - 1 ≤ m := by
  have h := order_lower_along (k := 1 - (r : ℤ)) sample_tendsto hL
    (by simpa only [add_sub_cancel_left] using hs)
  simpa only [hm, neg_sub, WithTop.coe_le_coe] using h

/-- The only exponent left below the rank by the sparse bound has the opposite sign. -/
theorem rank_le_of_sign {r : ℕ} {m : ℤ} (h : (r : ℤ) - 1 ≤ m)
    (hsign : (-1 : ℂ) ^ r = (-1 : ℂ) ^ m) : (r : ℤ) ≤ m := by
  by_contra! hlt
  have he : m + 1 = (r : ℤ) := by omega
  have hn : (-1 : ℂ) ≠ 0 := by norm_num
  have hmul : (-1 : ℂ) ^ m * (-1) = (-1 : ℂ) ^ m * 1 := by
    rw [← zpow_add_one₀ hn, he, zpow_natCast, hsign, mul_one]
  have : (-1 : ℂ) = 1 := mul_left_cancel₀ (zpow_ne_zero m hn) hmul
  norm_num at this

end Aux

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.H2 := by
  intro hrefl hsparse K _ _ _ E hE L hL
  obtain ⟨u, hu, hsign, hfe⟩ := @hrefl K _ _ _ E hE L hL
  cases hm : meromorphicOrderAt L 1 with
  | top => exact le_top
  | coe m =>
    apply WithTop.coe_le_coe.mpr
    exact Aux.rank_le_of_sign
      (Aux.sparse_order_lower (hL.1 1) hm (@hsparse K _ _ _ E hE L hL))
      (hsign.symm.trans (Aux.reflect_order_sign (hL.1 1) hm hu hfe))

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1
