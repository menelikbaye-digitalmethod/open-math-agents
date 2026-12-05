import Mathlib

/-!
# The mixing exponent of the exclusion process in a random environment

Lacoin and Yang, conjecture (42) under assumptions (3) and (26) in the published version of
https://arxiv.org/abs/2102.02606 (https://doi.org/10.1214/23-AAP1967).
The finite-state transition matrix is the exponential of the generator.
The equilibrium weights are the exponential of the negative potential,
written as products using (12)–(14) of the published version.
-/

namespace OMA.S_arxiv_2102_02606

open Filter MeasureTheory
open scoped Topology BigOperators

abbrev Configuration (N k : ℕ) := {occupied : Finset (Fin N) // occupied.card = k}

noncomputable def jumpRate {N k : ℕ} (ω : Fin N → ℝ) (η ξ : Configuration N k) : ℝ :=
  ∑ x ∈ η.val, ∑ y : Fin N,
    if y ∉ η.val ∧ ξ.val = insert y (η.val.erase x) then
      if x.val + 1 = y.val then ω x
      else if y.val + 1 = x.val then 1 - ω x
      else 0
    else 0

noncomputable def generator {N k : ℕ} (ω : Fin N → ℝ) :
    Matrix (Configuration N k) (Configuration N k) ℝ :=
  fun η ξ => if η = ξ then -(∑ ζ, jumpRate ω η ζ) else jumpRate ω η ξ

/-- An extension used to express the product over bonds preceding a site.
Only values within the segment enter the product. -/
noncomputable def siteRate {N : ℕ} (ω : Fin N → ℝ) (i : ℕ) : ℝ :=
  if h : i < N then ω ⟨i, h⟩ else 1 / 2

noncomputable def equilibriumWeight {N k : ℕ} (ω : Fin N → ℝ)
    (η : Configuration N k) : ℝ :=
  ∏ x ∈ η.val, ∏ i ∈ Finset.range x.val, siteRate ω i / (1 - siteRate ω (i + 1))

noncomputable def equilibrium {N k : ℕ} (ω : Fin N → ℝ) (η : Configuration N k) : ℝ :=
  equilibriumWeight ω η / ∑ ξ : Configuration N k, equilibriumWeight ω ξ

noncomputable def mixingTime {N : ℕ} (k : ℕ) (ω : Fin N → ℝ) : ℝ :=
  let Q : Matrix (Configuration N k) (Configuration N k) ℝ := generator ω
  sInf {t : ℝ | 0 ≤ t ∧
    let P := NormedSpace.exp (t • Q)
    ∀ η, (∑ ξ, |P η ξ - equilibrium ω ξ|) / 2 ≤ (1 / 4 : ℝ)}

noncomputable def rateRatio (p : ℝ) : ℝ := (1 - p) / p

theorem main : ∀ (μ : Measure ℝ) (α trapExponent : ℝ) (k : ℕ → ℕ) (β : ℝ),
    IsProbabilityMeasure μ → 0 < α →
    (∀ᵐ p ∂μ, p ∈ Set.Icc α (1 - α)) →
    (∫ p, Real.log (rateRatio p) ∂μ) < 0 →
    0 < trapExponent → (∫ p, Real.rpow (rateRatio p) trapExponent ∂μ) = 1 →
    (∀ᶠ N in atTop, 1 ≤ k N ∧ 2 * k N ≤ N) →
    Tendsto (fun N : ℕ => Real.log (k N) / Real.log N) atTop (𝓝 β) →
    let exponent := max 1 (max (1 / trapExponent) (β + 1 / (2 * trapExponent)))
    ∀ ε : ℝ, 0 < ε →
      Tendsto
        (fun N : ℕ => (Measure.pi (fun _ : Fin N => μ))
          {ω | |Real.log (mixingTime (k N) ω) / Real.log N - exponent| < ε})
        atTop (𝓝 1) := by
  sorry

end OMA.S_arxiv_2102_02606
