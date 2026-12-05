import Mathlib

/-!
# Nonzero meromorphic sections of holomorphic vector bundles over the complex plane

Source: https://mathoverflow.net/questions/374847
Credit: @hbghlyj

This states item 1 of the question for positive rank. The bundle is presented by
holomorphic transition functions on an open cover. Nonzeroness is tested on a
punctured neighborhood so that the value assigned at a pole is immaterial.
-/

open scoped Topology

namespace OMA.S_mo_374847

/-- Transition maps take coordinates in chart `j` to coordinates in chart `i`.
The identity and cocycle conditions on overlaps make these maps invertible. -/
structure HolomorphicBundleAtlas (ι : Type*) (r : ℕ) where
  chart : ι → Set ℂ
  isOpen_chart : ∀ i, IsOpen (chart i)
  covers : ∀ z : ℂ, ∃ i, z ∈ chart i
  transition : ι → ι → ℂ → ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))
  analytic_transition : ∀ i j, AnalyticOnNhd ℂ (transition i j) (chart i ∩ chart j)
  transition_self : ∀ i z, z ∈ chart i → ∀ v, transition i i z v = v
  transition_comp : ∀ i j k z, z ∈ chart i → z ∈ chart j → z ∈ chart k →
    ∀ v, transition i j z (transition j k z v) = transition i k z v

theorem main :
    ∀ (ι : Type*) (r : ℕ), 0 < r → ∀ B : HolomorphicBundleAtlas ι r,
      ∃ s : ι → ℂ → (Fin r → ℂ),
        (∀ i, MeromorphicOn (s i) (B.chart i)) ∧
        (∀ i j z, z ∈ B.chart i → z ∈ B.chart j →
          s i z = B.transition i j z (s j z)) ∧
        (∃ i z, z ∈ B.chart i ∧ ¬ (∀ᶠ w in 𝓝[≠] z, s i w = 0)) := by
  sorry

end OMA.S_mo_374847
