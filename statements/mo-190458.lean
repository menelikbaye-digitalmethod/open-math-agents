import Mathlib

/-!
# A pointwise local limit example on an infinite-dimensional integer lattice
Source: https://mathoverflow.net/questions/190458.
The question asks for an example or theorem at infinite rank. Take independent
coordinates and i.i.d. increments. The fair law on the full product admits no
atoms. For a law on the finite-support subgroup, use Bernoulli probabilities
2^(-(j+1)) for zero-based j. Their sum is finite. Counts after n increments
have the displayed independent binomial cylinder probabilities. Nonnegative
integer locations suffice because the increments have nonnegative coordinates.
-/
namespace OMA.S_mo_190458

noncomputable section
open Filter
open scoped Topology

def binMass (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  p^k * (1-p)^(n-k) * n.choose k

def cylinder (n : ℕ) (p : ℕ → ℝ) (k : ℕ → ℕ) (d : ℕ) : ℝ :=
  ∏ j ∈ Finset.range d, binMass n (p j) (k j)

/-- Decreasing cylinder probabilities have this infimum as their limit. -/
def pointMass (n : ℕ) (p : ℕ → ℝ) (k : ℕ → ℕ) : ℝ :=
  ⨅ d : ℕ, cylinder n p k d

def prob (j : ℕ) : ℝ := (1/2 : ℝ)^(j+1)
def mode (n j : ℕ) : ℕ := (n+1) / 2^(j+1)
def modalMass (n : ℕ) : ℝ := pointMass n prob (mode n)
def dim (n : ℕ) : ℕ := Nat.log 2 n / 2
def variance (n j : ℕ) : ℝ := n * prob j * (1-prob j)

def central (n : ℕ) (A : ℝ) (k : ℕ → ℕ) : Prop :=
  ∀ j < dim n, |(k j : ℝ) - n*prob j| ≤ A * Real.sqrt (variance n j)

def gaussRatio (n : ℕ) (k : ℕ → ℕ) : ℝ :=
  Real.exp (-(1/2 : ℝ) * ∑ j ∈ Finset.range (dim n),
    (((k j : ℝ) - n*prob j)^2 - ((mode n j : ℝ) - n*prob j)^2) / variance n j)

theorem main :
    (∀ n : ℕ, 0 < n → ∀ k, pointMass n (fun _ => 1/2) k = 0) ∧
    (∀ n, 0 < modalMass n) ∧
    Tendsto (fun n : ℕ => Real.log (modalMass n) / (Real.log n)^2) atTop
      (𝓝 (-(1 / (4 * Real.log 2)))) ∧
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ → ℕ, central n A k → (∀ j, dim n ≤ j → k j = mode n j) →
        |(pointMass n prob k / modalMass n) / gaussRatio n k - 1| ≤
          C / Real.sqrt (Real.sqrt n)) := by
  sorry

end
end OMA.S_mo_190458
