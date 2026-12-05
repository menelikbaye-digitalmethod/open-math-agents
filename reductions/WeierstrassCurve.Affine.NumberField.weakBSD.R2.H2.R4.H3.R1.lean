import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H3.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H3
-- Credit: @LiJiaHua1024
--
-- Splits the right-hand logarithmic-derivative upper bound H3 into its purely analytic
-- finite-order residue estimate and its strictly positive finite-order arithmetic rank bound.
-- The degenerate top-order branch (meromorphicOrderAt L 1 = ⊤) and nonpositive finite-order
-- branch (m ≤ 0) are discharged directly inside main.
--
-- H1: Analytic upper bound at finite central order: whenever meromorphicOrderAt L 1 = m,
--     Re((x - 1) * logDeriv L x) ≤ m + 1/2 eventually as x → 1⁺.
-- H2: Positive finite-order arithmetic rank bound: whenever meromorphicOrderAt L 1 = m > 0,
--     m ≤ Mordell-Weil rank of E over K.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1

open Filter Topology

private theorem residue_eventually_zero_of_order_top {L : ℂ → ℂ}
    (h : meromorphicOrderAt L 1 = ⊤) :
    ∀ᶠ x : ℝ in 𝓝[>] 1, ((x : ℂ) - 1) * logDeriv L (x : ℂ) = 0 := by
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change (x : ℂ) ≠ 1
      exact_mod_cast (ne_of_gt hx)
  filter_upwards [ht.eventually (meromorphicOrderAt_eq_top_iff.«mp» h)] with x hx
  simp [logDeriv_apply, hx]

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) →
    ∀ᶠ x : ℝ in 𝓝[>] 1,
      (((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re» ≤ (m : ℝ) + 1 / 2

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, 0 < m → meromorphicOrderAt L 1 = (m : WithTop ℤ) →
    m ≤ (Module.finrank ℤ E.Point : ℤ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4.H3 := by
  intro h1 h2 K _ _ _ E _ L hL
  cases hm : meromorphicOrderAt L 1 with
  | top =>
    filter_upwards [residue_eventually_zero_of_order_top hm] with x hx
    rw [hx, Complex.«zero_re»]
    positivity
  | coe m =>
    have hle : (m : ℝ) ≤ (Module.finrank ℤ E.Point : ℝ) := by
      by_cases hpos : 0 < m
      · exact_mod_cast h2 K E L hL m hpos hm
      · have hm0 : (m : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hpos
        have hr0 : (0 : ℝ) ≤ (Module.finrank ℤ E.Point : ℝ) := Nat.cast_nonneg _
        linarith
    filter_upwards [h1 K E L hL m hm] with x hx
    linarith

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1
