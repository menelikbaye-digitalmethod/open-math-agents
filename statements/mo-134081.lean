import Mathlib

/-!
# Would the following conjectures imply Cramer's conjecture?

Source: https://mathoverflow.net/questions/134081
Credit: @jwr404

Assuming Goldbach's conjecture, for `n ≥ 2` define the fundamental primality radius
`r₀(n) = inf {r ≤ n - 2 | n - r and n + r are prime}`, order of centrality
`k₀(n) = π(n + r₀(n)) - π(n - r₀(n))`, `ρ(n) = 2 r₀(n) / k₀(n)`, and
`σ(n) = log(ρ(n)) / log(log n)`. Let `σ₊ = limsup σ(n)`, `σ₋ = liminf σ(n)`,
`σₘ = (σ₊ + σ₋) / 2`, and `δ_{ε,x}(s) = |{1 ≤ n ≤ x | σ(n) ∈ (s - ε, s + ε)}| / x`.
The question asks whether Goldbach's conjecture, the Twin Prime conjecture, the
Symmetric Density Conjecture, and the Increasing Density Conjecture together imply
Cramér's conjecture (`p_{n+1} - p_n = O((log p_n)²)`).
-/

namespace OMA.S_mo_134081

open Filter Topology

/-- Goldbach's conjecture in the form used by the source: every `n ≥ 2` has a primality radius
`r ≤ n - 2` with `n - r` and `n + r` both prime. -/
def Goldbach : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ r : ℕ, r ≤ n - 2 ∧ (n - r).Prime ∧ (n + r).Prime

/-- The twin prime conjecture. -/
def TwinPrimes : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime}

/-- Fundamental primality radius `r₀(n) = inf {r ≤ n - 2 | (n - r, n + r) ∈ ℙ²}`. -/
noncomputable def r₀ (n : ℕ) : ℕ :=
  sInf {r : ℕ | r ≤ n - 2 ∧ (n - r).Prime ∧ (n + r).Prime}

/-- Order of centrality `k₀(n) = π(n + r₀(n)) - π(n - r₀(n))`. -/
noncomputable def k₀ (n : ℕ) : ℕ :=
  Nat.primeCounting (n + r₀ n) - Nat.primeCounting (n - r₀ n)

/-- The ratio `ρ(n) = 2 r₀(n) / k₀(n)`. -/
noncomputable def ρ (n : ℕ) : ℝ :=
  (2 * r₀ n : ℝ) / (k₀ n : ℝ)

/-- The normalized exponent `σ(n) = log(ρ(n)) / log(log n)`. -/
noncomputable def σ (n : ℕ) : ℝ :=
  Real.log (ρ n) / Real.log (Real.log (n : ℝ))

/-- The empirical density `δ_{ε,x}(s) = |{1 ≤ n ≤ x | σ(n) ∈ (s - ε, s + ε)}| / x`. -/
noncomputable def δ (ε : ℝ) (x : ℕ) (s : ℝ) : ℝ :=
  haveI := Classical.decPred (fun n : ℕ => σ n ∈ Set.Ioo (s - ε) (s + ε))
  (((Finset.Icc 1 x).filter fun n => σ n ∈ Set.Ioo (s - ε) (s + ε)).card : ℝ) / (x : ℝ)

/-- The Symmetric Density Conjecture for finite `σ₋ = liminf σ` and `σ₊ = limsup σ`. -/
def SymmetricDensityConjecture (σMinus σPlus : ℝ) : Prop :=
  let σMid := (σPlus + σMinus) / 2
  ∀ s ∈ Set.Ioo σMinus σPlus, ∃ L : ℝ → ℝ,
    (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Tendsto (fun x : ℕ => δ ε x s / δ ε x (2 * σMid - s)) atTop (nhds (L ε))) ∧
    Tendsto L (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 1)

/-- The Increasing Density Conjecture on `[σ₋, σₘ]`. -/
def IncreasingDensityConjecture (σMinus σPlus : ℝ) : Prop :=
  let σMid := (σPlus + σMinus) / 2
  ∀ s₁ s₂ : ℝ, σMinus ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ σMid → ∃ (L : ℝ → ℝ) (l : ℝ),
    (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Tendsto (fun x : ℕ => δ ε x s₁ / δ ε x s₂) atTop (nhds (L ε))) ∧
    Tendsto L (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds l) ∧ l ≤ 1

/-- Cramér's conjecture: `p_{n+1} - p_n = O((log p_n)²)`. -/
def CramerConjecture : Prop :=
  (fun n : ℕ => ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ)) =O[atTop]
    (fun n : ℕ => (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2)

theorem main :
    Goldbach →
    TwinPrimes →
    (∃ σMinus σPlus : ℝ,
      liminf (fun n : ℕ => (σ n : EReal)) atTop = σMinus ∧
      limsup (fun n : ℕ => (σ n : EReal)) atTop = σPlus ∧
      SymmetricDensityConjecture σMinus σPlus ∧
      IncreasingDensityConjecture σMinus σPlus) →
    CramerConjecture := by
  sorry

end OMA.S_mo_134081
