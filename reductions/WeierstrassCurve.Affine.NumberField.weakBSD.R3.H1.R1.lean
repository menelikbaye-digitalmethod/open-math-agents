import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1
-- Credit: @mforgacs7

/-!
# Convergence plus far-right continuation gives the Hasse-Weil continuation

`H1` of the merged reduction `WeierstrassCurve.Affine.NumberField.weakBSD.R3` asks, for every
elliptic curve `E` over every number field `K`, for a meromorphic `L` on `ℂ` that agrees with
`E.LSeries` on the whole half-plane `3/2 < re s`. This file separates its two inputs:

- `H1`: absolute convergence of the L-series at every real `x > 3/2`. This is the Hasse bound
  `|a_v| ≤ 2 √q_v` at every residue field (of any prime-power size), a known theorem; the trivial
  bound `|a_v| ≤ q_v` only gives `x > 2`.
- `H2`: a meromorphic function on `ℂ` that agrees with `E.LSeries` only on some far-right real ray
  `x > σ`, with `σ` as large as one likes. This is the automorphy input, free of any convergence
  question on the critical strip edge.

`main` combines them: `E.LSeries` is analytic on the connected half-plane by `H1`, so
`L - E.LSeries` has infinite order there (it vanishes on a ray), hence `L = E.LSeries` wherever
`L` is analytic in the half-plane. Replacing `L` by `E.LSeries` on the half-plane then gives a
function that agrees with `L` on a punctured neighbourhood of every point, so it is meromorphic.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1

open Filter Topology

/-- Absolute convergence of the L-series at every real point `x > 3/2` (the Hasse bound). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (x : ℝ), 3 / 2 < x →
    LSeriesSummable (fun n : ℕ => ((WeierstrassCurve.LFunction E n : ℤ) : ℂ)) x

/-- A meromorphic continuation that only has to match the L-series on a far-right real ray. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

/-- A meromorphic `L` agreeing with an analytic `F` on a real ray inside the connected half-plane
`3/2 < re` agrees with `F` at every point of the half-plane where `L` is analytic. -/
lemma eq_of_ray {L F : ℂ → ℂ} (hL : Meromorphic L)
    (hF : ∀ s : ℂ, 3 / 2 < s.re → AnalyticAt ℂ F s) {σ : ℝ}
    (hσ : ∀ x : ℝ, σ < x → L x = F x) :
    ∀ s : ℂ, 3 / 2 < s.re → AnalyticAt ℂ L s → L s = F s := by
  let U : Set ℂ := {s | 3 / 2 < s.re}
  have hU : IsConnected U := (convex_halfSpace_re_gt (3 / 2)).isConnected ⟨2, by norm_num⟩
  have hLU : MeromorphicOn L U := fun x _ => hL x
  have hFU : MeromorphicOn F U := fun x hx => (hF x hx).meromorphicAt
  have hG : MeromorphicOn (L - F) U := hLU.sub hFU
  set y0 : ℝ := max σ (3 / 2) + 1 with hy0
  have hy0U : (y0 : ℂ) ∈ U := by
    show (3 / 2 : ℝ) < ((y0 : ℂ)).re
    rw [Complex.ofReal_re, hy0]
    linarith [le_max_right σ (3 / 2)]
  have hray : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] y0) (𝓝[≠] (y0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (Complex.continuous_ofReal.tendsto y0).mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall fun t ht => ?_
      exact fun h => (ne_of_gt (Set.mem_Ioi.mp ht)) (Complex.ofReal_injective h)
  have hfreq : ∃ᶠ z in 𝓝[≠] (y0 : ℂ), (L - F) z = 0 := by
    apply hray.frequently
    refine (eventually_nhdsWithin_of_forall fun t ht => ?_).frequently
    have ht' : σ < t := by
      have := Set.mem_Ioi.mp ht
      linarith [le_max_left σ (3 / 2)]
    simp [hσ t ht']
  have hy0top : meromorphicOrderAt (L - F) y0 = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr
      ((hG _ hy0U).frequently_zero_iff_eventuallyEq_zero.mp hfreq)
  have htop : ∀ u ∈ U, meromorphicOrderAt (L - F) u = ⊤ := by
    intro u hu
    by_contra hne
    exact ((hG.exists_meromorphicOrderAt_ne_top_iff_forall_mem hU).mp ⟨u, hu, hne⟩ _ hy0U)
      hy0top
  intro s hs hLs
  have hG0 : (L - F) =ᶠ[𝓝[≠] s] 0 := meromorphicOrderAt_eq_top_iff.mp (htop s hs)
  have hlim : Tendsto (L - F) (𝓝[≠] s) (𝓝 ((L - F) s)) :=
    (hLs.sub (hF s hs)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto (L - F) (𝓝[≠] s) (𝓝 0) := by
    refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
    filter_upwards [hG0] with z hz
    exact hz.symm
  have h0 := tendsto_nhds_unique hlim hlim0
  rw [Pi.sub_apply, sub_eq_zero] at h0
  exact h0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.H1 := by
  intro h1 h2 K _ _ _ E _
  obtain ⟨L, hL, σ, hσ⟩ := h2 K E
  have hab : LSeries.abscissaOfAbsConv
      (fun n : ℕ => ((WeierstrassCurve.LFunction E n : ℤ) : ℂ)) ≤ ((3 / 2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => h1 K E y hy
  have hF : ∀ s : ℂ, 3 / 2 < s.re → AnalyticAt ℂ (WeierstrassCurve.LSeries E) s := by
    intro s hs
    have := LSeries_analyticOnNhd
      (fun n : ℕ => ((WeierstrassCurve.LFunction E n : ℤ) : ℂ)) s
      (lt_of_le_of_lt hab (EReal.coe_lt_coe_iff.mpr hs))
    exact this
  have hkey := eq_of_ray hL hF hσ
  classical
  refine ⟨fun s => if 3 / 2 < s.re then WeierstrassCurve.LSeries E s else L s, ?_, ?_⟩
  · intro x
    apply (hL x).congr
    filter_upwards [(hL x).eventually_analyticAt] with s hs
    by_cases hsU : 3 / 2 < s.re
    · simp only [hsU, if_true]
      exact hkey s hsU hs
    · simp only [hsU, if_false]
  · intro s hs
    simp only [hs, if_true]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1
