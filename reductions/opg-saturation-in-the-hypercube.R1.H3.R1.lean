import OMAReductions.R_opg_saturation_in_the_hypercube_R1

-- Reduction opg-saturation-in-the-hypercube.R1.H3.R1 of step opg-saturation-in-the-hypercube.R1.H3
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Dyadic-Cauchy Reduction for Hypercube Saturation (`opg-saturation-in-the-hypercube`)

Eliminates `∃ L : ℝ`, `Tendsto`, `𝓝 L`, `ℝ`, and all division from
`OMA.R_opg_saturation_in_the_hypercube_R1.H3` via completeness of `ℝ`, reducing convergence of
`sat (hypercube d) (hypercube m) / 2 ^ d` equivalently to the pure natural-number Cauchy bound
`k * Nat.dist (2 ^ (d₂ - d₁) * sat (hypercube d₁) (hypercube m)) (sat (hypercube d₂) (hypercube m)) ≤ 2 ^ d₂`.
-/

namespace OMA.R_opg_saturation_in_the_hypercube_R1_H3_R1

open Filter
open scoped Topology
open OMA.S_opg_saturation_in_the_hypercube

def H1 : Prop :=
  (sat (hypercube 3) (hypercube 3) = 11 → ∀ m k : ℕ, 3 ≤ m → 1 ≤ k →
    ∃ D : ℕ, ∀ d₁ d₂ : ℕ, D ≤ d₁ → d₁ ≤ d₂ →
      k * Nat.dist (2 ^ (d₂ - d₁) * sat (hypercube d₁) (hypercube m))
        (sat (hypercube d₂) (hypercube m)) ≤ 2 ^ d₂) →
  (sat (hypercube 3) (hypercube 3) = 11 → ∀ m : ℕ, 3 ≤ m →
    ∃ L : ℝ, Tendsto (fun d : ℕ => (sat (hypercube d) (hypercube m) : ℝ) / 2 ^ d) atTop (𝓝 L))

def H2 : Prop :=
  sat (hypercube 3) (hypercube 3) = 11 → ∀ m k : ℕ, 3 ≤ m → 1 ≤ k →
    ∃ D : ℕ, ∀ d₁ d₂ : ℕ, D ≤ d₁ → d₁ ≤ d₂ →
      k * Nat.dist (2 ^ (d₂ - d₁) * sat (hypercube d₁) (hypercube m))
        (sat (hypercube d₂) (hypercube m)) ≤ 2 ^ d₂

theorem main : H1 → H2 → OMA.R_opg_saturation_in_the_hypercube_R1.H3 :=
  fun h1 h2 => h1 h2

end OMA.R_opg_saturation_in_the_hypercube_R1_H3_R1
