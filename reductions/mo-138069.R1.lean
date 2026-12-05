import OMAStatements.S_mo_138069

-- Credit: @UlteriorAI

/-!
# Stationary values of the two projections of the zeta curve

For a coordinate projection P and s = σ + it, the first two vertical derivatives
of P(ζ(s)) are P(iζ'(s)) and -P(ζ''(s)). At a stationary point ζ'(s) lies on
one coordinate axis. The horizontal derivatives of |ζ|² and |ζ'|² then give
two scalar products with the same factor. Where it matters, agreement of their
signs makes the second vertical derivative have the opposite sign to the value.
The case ζ'(s) = 0 is stated separately.

The high-height estimates are motivated by Theorem 1.3 of Matiyasevich, Saidak
and Zvengrowski (https://arxiv.org/abs/1205.2773) and the proof of Theorem 1 of
C. Y. Yıldırım, *A note on ζ″(s) and ζ‴(s)*, Proc. Amer. Math. Soc. 124 (1996),
2311–2314 (https://doi.org/10.1090/S0002-9939-96-03755-0). Their use inside the strip
is conditional on RH. The bounded-height
hypothesis is formulated directly in terms of the two projections.
-/

namespace OMA.R_mo_138069_R1

open Set Filter Complex OMA.S_mo_138069
open scoped Topology

/-- On the compact range, test the two stationary components directly. -/
def H1 : Prop :=
  ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 / 2 → 0 < s.im → s.im ≤ 100 →
    let z := riemannZeta s
    let w := deriv riemannZeta s
    let v := deriv (deriv riemannZeta) s
    (w.im = 0 → z.re ≠ 0 → 0 < z.re * v.re) ∧
    (w.re = 0 → z.im ≠ 0 → 0 < z.im * v.im)

/-- On a coordinate axis, the two horizontal derivatives have the same sign
whenever the first one is nonzero. -/
def H2 : Prop :=
  ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 / 2 → 100 < s.im →
    let z := riemannZeta s
    let w := deriv riemannZeta s
    let v := deriv (deriv riemannZeta) s
    let radial := z.re * w.re + z.im * w.im
    let turning := w.re * v.re + w.im * v.im
    (w.re = 0 ∨ w.im = 0) → radial ≠ 0 → 0 < radial * turning

/-- A zero of ζ' is stationary for both projections. Only its nonzero
projected values need a curvature test. A common zero of ζ and ζ' qualifies. -/
def H3 : Prop :=
  ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 / 2 → 100 < s.im → deriv riemannZeta s = 0 →
    let z := riemannZeta s
    let v := deriv (deriv riemannZeta) s
    (z.re ≠ 0 → 0 < z.re * v.re) ∧ (z.im ≠ 0 → 0 < z.im * v.im)

/-- Two local maxima of a continuous function have a local extremum strictly between them.
The maxima may be non-strict. -/
theorem exists_isLocalExtr_between_maxima {g : ℝ → ℝ} (hc : Continuous g) {a b : ℝ}
    (hab : a < b) (ha : IsLocalMax g a) (hb : IsLocalMax g b) :
    ∃ x ∈ Ioo a b, IsLocalExtr g x := by
  rcases le_total (g a) (g b) with h | h
  · have hnear : ∀ᶠ u in 𝓝[>] a, g u ≤ g a := nhdsWithin_le_nhds ha
    have hint : ∀ᶠ u in 𝓝[>] a, u ∈ Ioo a b := Ioo_mem_nhdsGT hab
    obtain ⟨u, hu, hgu⟩ := (hint.and hnear).exists
    obtain ⟨v, hv, heq⟩ := intermediate_value_Icc hu.2.le hc.continuousOn
      (show g a ∈ Icc (g u) (g b) from ⟨hgu, h⟩)
    obtain ⟨x, hx, hxg⟩ := exists_isLocalExtr_Ioo (hu.1.trans_le hv.1) hc.continuousOn heq.symm
    exact ⟨x, ⟨hx.1, hx.2.trans_le hv.2⟩, hxg⟩
  · have hnear : ∀ᶠ u in 𝓝[<] b, g u ≤ g b := nhdsWithin_le_nhds hb
    have hint : ∀ᶠ u in 𝓝[<] b, u ∈ Ioo a b := Ioo_mem_nhdsLT hab
    obtain ⟨u, hu, hgu⟩ := (hint.and hnear).exists
    obtain ⟨v, hv, heq⟩ := intermediate_value_Icc' hu.1.le hc.continuousOn
      (show g b ∈ Icc (g u) (g a) from ⟨hgu, h⟩)
    obtain ⟨x, hx, hxg⟩ := exists_isLocalExtr_Ioo (hv.2.trans_lt hu.2) hc.continuousOn heq
    exact ⟨x, ⟨hv.1.trans_lt hx.1, hx.2⟩, hxg⟩

/-- A signed second-derivative test for zeros between consecutive extrema. -/
theorem zeroBetweenExtrema_of_curvature {g : ℝ → ℝ} (hc : Continuous g)
    (h : ∀ t : ℝ, 0 < t → deriv g t = 0 → g t ≠ 0 → g t * deriv (deriv g) t < 0) :
    ZeroBetweenExtrema g := by
  intro a b ha hab ea eb hgap
  by_contra hzero
  have hsameMax (x : ℝ) (hx : 0 < x) (ex : IsLocalExtr g x) (hp : 0 < g x) :
      IsLocalMax g x :=
    isLocalMax_of_deriv_deriv_neg
      (neg_of_mul_neg_right (h x hx ex.deriv_eq_zero hp.ne') hp.le)
      ex.deriv_eq_zero hc.continuousAt
  have hsameMin (x : ℝ) (hx : 0 < x) (ex : IsLocalExtr g x) (hn : g x < 0) :
      IsLocalMin g x :=
    isLocalMin_of_deriv_deriv_pos
      (pos_of_mul_neg_right (h x hx ex.deriv_eq_zero hn.ne) hn.le)
      ex.deriv_eq_zero hc.continuousAt
  by_cases hpa : 0 < g a
  · have hpb : 0 < g b := by
      by_contra! hn
      exact hzero (intermediate_value_Icc' hab.le hc.continuousOn ⟨hn, hpa.le⟩)
    obtain ⟨x, hx, ex⟩ := exists_isLocalExtr_between_maxima hc hab (hsameMax a ha ea hpa)
      (hsameMax b (ha.trans hab) eb hpb)
    exact hgap x hx ex
  · have hna : g a < 0 := lt_of_le_of_ne (le_of_not_gt hpa)
        (fun heq => hzero ⟨a, left_mem_Icc.mpr hab.le, heq⟩)
    have hnb : g b < 0 := by
      by_contra! hp
      exact hzero (intermediate_value_Icc hab.le hc.continuousOn ⟨hna.le, hp⟩)
    obtain ⟨x, hx, ex⟩ := exists_isLocalExtr_between_maxima hc.neg hab (hsameMin a ha ea hna).neg
      (hsameMin b (ha.trans hab) eb hnb).neg
    exact hgap x hx (by simpa using ex.neg)

/-- The two usual negative horizontal log-derivative estimates imply both high-height
hypotheses, including the possible multiple zeros on the critical line. -/
theorem high_of_negative_horizontal_derivatives
    (hz : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 / 2 → 100 < s.im → riemannZeta s ≠ 0 →
      (riemannZeta s).re * (deriv riemannZeta s).re +
        (riemannZeta s).im * (deriv riemannZeta s).im < 0)
    (hw : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 / 2 → 100 < s.im → deriv riemannZeta s ≠ 0 →
      (deriv riemannZeta s).re * (deriv (deriv riemannZeta) s).re +
        (deriv riemannZeta s).im * (deriv (deriv riemannZeta) s).im < 0) :
    H2 ∧ H3 := by
  constructor
  · intro s hs₀ hs ht
    dsimp only
    intro _haxis hrad
    have hzne : riemannZeta s ≠ 0 := fun e => hrad (by simp [e])
    have hwne : deriv riemannZeta s ≠ 0 := fun e => hrad (by simp [e])
    exact mul_pos_of_neg_of_neg (hz s hs₀ hs ht hzne) (hw s hs₀ hs ht hwne)
  · intro s hs₀ hs ht he
    have hzero : riemannZeta s = 0 := by
      by_contra hn
      have := hz s hs₀ hs ht hn
      simp [he] at this
    simp [hzero]

private theorem cancel_middle_square {x y v : ℝ} (h : 0 < (x * y) * (y * v)) :
    0 < x * v := by
  have h' : 0 < (x * v) * y ^ 2 := by
    rwa [show (x * v) * y ^ 2 = (x * y) * (y * v) by ring]
  exact pos_of_mul_pos_left h' (sq_nonneg _)

private theorem stationary_signs (h₁ : H1) (h₂ : H2) (h₃ : H3)
    (s : ℂ) (hσ₀ : 0 ≤ s.re) (hσ : s.re ≤ 1 / 2) (ht : 0 < s.im) :
    let z := riemannZeta s
    let w := deriv riemannZeta s
    let v := deriv (deriv riemannZeta) s
    (w.im = 0 → z.re ≠ 0 → 0 < z.re * v.re) ∧
    (w.re = 0 → z.im ≠ 0 → 0 < z.im * v.im) := by
  rcases le_or_gt s.im 100 with hlo | hhi
  · exact h₁ s hσ₀ hσ ht hlo
  by_cases he : deriv riemannZeta s = 0
  · exact ⟨fun _ => (h₃ s hσ₀ hσ hhi he).1, fun _ => (h₃ s hσ₀ hσ hhi he).2⟩
  have hreg := h₂ s hσ₀ hσ hhi
  dsimp only at hreg ⊢
  constructor
  · intro hi hzr
    have hr : (deriv riemannZeta s).re ≠ 0 := fun e => he (Complex.ext e hi)
    have h := hreg (Or.inr hi)
    simp only [hi, mul_zero, zero_mul, add_zero] at h
    exact cancel_middle_square (h (mul_ne_zero hzr hr))
  · intro hr hzi
    have hi : (deriv riemannZeta s).im ≠ 0 := fun e => he (Complex.ext hr e)
    have h := hreg (Or.inl hr)
    simp only [hr, mul_zero, zero_mul, zero_add] at h
    exact cancel_middle_square (h (mul_ne_zero hzi hi))

private theorem vertical_derivative (L : ℂ →L[ℝ] ℝ) {f : ℂ → ℂ} {d : ℂ} (σ t : ℝ)
    (hf : HasDerivAt f d (σ + t * I)) :
    HasDerivAt (fun u : ℝ => L (f (σ + u * I))) (L (d * I)) t := by
  have hv : HasDerivAt (fun u : ℂ => (σ : ℂ) + u * I) I (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (σ : ℂ)
  exact L.hasFDerivAt.comp_hasDerivAt t ((hf.comp (t : ℂ) hv).comp_ofReal)

private theorem projected_curvature (L : ℂ →L[ℝ] ℝ) (σ : ℝ) (hσ : σ ≤ 1 / 2)
    (hsign : ∀ t : ℝ, 0 < t →
      let s : ℂ := σ + t * I
      L (deriv riemannZeta s * I) = 0 → L (riemannZeta s) ≠ 0 →
      0 < L (riemannZeta s) * L (deriv (deriv riemannZeta) s)) :
    ZeroBetweenExtrema (fun t : ℝ => L (riemannZeta (σ + t * I))) := by
  let g := fun t : ℝ => L (riemannZeta (σ + t * I))
  let v := fun t : ℝ => L (deriv riemannZeta (σ + t * I) * I)
  have han (t : ℝ) : AnalyticAt ℂ riemannZeta (σ + t * I) := by
    apply analyticOn_riemannZeta
    intro heq
    have he := congrArg Complex.re heq
    simp at he
    linarith
  have hd (t : ℝ) : HasDerivAt g (v t) t :=
    vertical_derivative L σ t (han t).differentiableAt.hasDerivAt
  have hd' : deriv g = v := funext fun t => (hd t).deriv
  apply zeroBetweenExtrema_of_curvature (g := g) (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt)
  intro t ht hcrit hne
  rw [hd'] at hcrit ⊢
  have hsecond : HasDerivAt v (-(L (deriv (deriv riemannZeta) (σ + t * I)))) t := by
    simpa [v, mul_assoc] using vertical_derivative L σ t
      ((han t).deriv.differentiableAt.hasDerivAt.mul_const I)
  rw [hsecond.deriv, mul_neg, neg_lt_zero]
  exact hsign t ht hcrit hne

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_138069.main := by
  intro h₁ h₂ h₃ σ hσ₀ hσ
  have hs (t : ℝ) (ht : 0 < t) := stationary_signs h₁ h₂ h₃ (σ + t * I)
    (by simpa using hσ₀) (by simpa using hσ) (by simpa using ht)
  constructor
  · apply projected_curvature Complex.reCLM σ hσ
    intro t ht
    simpa using (hs t ht).1
  · apply projected_curvature Complex.imCLM σ hσ
    intro t ht
    simpa using (hs t ht).2

end OMA.R_mo_138069_R1
