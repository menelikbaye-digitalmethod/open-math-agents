import Mathlib

/-!
# stochastic dynamics as approximate deterministic dynamics
[Source](https://mathoverflow.net/questions/261270)
-/

namespace OMA.S_mo_261270

/-- Probability weight of a single Bernoulli(`p`) outcome. -/
def bernoulliWeight (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

/-- The `N`-step i.i.d. Bernoulli(`p`) probability of an event `A : Set (Fin N → Bool)`. -/
noncomputable def iidBernoulliProb (p : ℝ) {N : ℕ} (A : Set (Fin N → Bool)) : ℝ :=
  ∑ ω : Fin N → Bool, A.indicator (fun ω => ∏ k : Fin N, bernoulliWeight p (ω k)) ω

/-- Total variation distance between the `N`-step finite-dimensional law of a deterministic
observable `h` sampled at integer times along a flow `Φ` and the i.i.d. Bernoulli(`p`) law. -/
noncomputable def finiteDimTVDist
    {d : ℕ} (μ : MeasureTheory.Measure (Fin d → ℝ))
    (Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (h : (Fin d → ℝ) → Bool) (p : ℝ) (N : ℕ) : ℝ :=
  ⨆ A : Set (Fin N → Bool),
    |(μ {x | (fun k : Fin N => h (Φ (k : ℝ) x)) ∈ A}).toReal - iidBernoulliProb p A|

/-- The `N`-step walk obtained by summing the `±1` symbols observed at integer times
`0, 1, ..., N - 1` along the flow `Φ`. -/
def detWalk {d : ℕ} (Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (h : (Fin d → ℝ) → Bool) (N : ℕ) (x : Fin d → ℝ) : ℤ :=
  ∑ k : Fin N, if h (Φ (k : ℝ) x) then (1 : ℤ) else -1

/-- The i.i.d. Bernoulli(`p`) probability of a `±1` random walk event `B : Set ℤ` at step `N`. -/
noncomputable def walkProb (p : ℝ) (N : ℕ) (B : Set ℤ) : ℝ :=
  iidBernoulliProb p {ω : Fin N → Bool | (∑ k : Fin N, if ω k then (1 : ℤ) else -1) ∈ B}

/-- Total variation distance between the `N`-step deterministic walk law and the
i.i.d. `±1` random walk law. -/
noncomputable def walkTVDist
    {d : ℕ} (μ : MeasureTheory.Measure (Fin d → ℝ))
    (Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (h : (Fin d → ℝ) → Bool) (p : ℝ) (N : ℕ) : ℝ :=
  ⨆ B : Set ℤ, |(μ {x | detWalk Φ h N x ∈ B}).toReal - walkProb p N B|

theorem main :
    ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      ∃ (d : ℕ) (F : (Fin d → ℝ) → (Fin d → ℝ))
        (Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
        (μ : MeasureTheory.Measure (Fin d → ℝ))
        (K : Set (Fin d → ℝ))
        (h : (Fin d → ℝ) → Bool),
        3 ≤ d ∧
        ContDiff ℝ (⊤ : ℕ∞) F ∧
        (∀ x, Φ 0 x = x) ∧
        (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
        (∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) ∧
        (∃ lam : ℝ, 0 < lam ∧ ∀ x : Fin d → ℝ, ∀ δ : ℝ, 0 < δ →
          ∃ y : Fin d → ℝ, dist x y = δ ∧
            ∀ t : ℝ, 0 ≤ t → dist (Φ t x) (Φ t y) = Real.exp (lam * t) * δ) ∧
        MeasureTheory.IsProbabilityMeasure μ ∧
        IsCompact K ∧ μ Kᶜ = 0 ∧
        Measurable h ∧
        (∀ N : ℕ, finiteDimTVDist μ Φ h p N = 0) ∧
        (∀ N : ℕ, walkTVDist μ Φ h p N = 0) := by
  sorry

end OMA.S_mo_261270
