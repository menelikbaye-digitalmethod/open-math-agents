import OMAReductions.R_BatemanHornConjecture_bateman_horn_conjecture_R1

-- Reduction BatemanHornConjecture.bateman_horn_conjecture.R1.H2.R1 of step BatemanHornConjecture.bateman_horn_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Finite-Window Cauchy-Tail Reduction of the Bateman–Horn Series (`BatemanHornConjecture`)

Eliminates the existential limit `c : ℝ`, `Tendsto`, `𝓝 c`, and `ε > 0` from
`OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1.H2` via completeness of `ℝ`, reducing
convergence of `∑ p < N, (ω_f(p) - 1) / p` for irreducible `f : ℤ[X]` of degree `≥ 2`
equivalently to the finite prime-window Cauchy bound
`k * |∑ p ∈ Nat.primesBelow n \ Nat.primesBelow m, ((OmegaP {f} p : ℝ) - 1) / p| ≤ 1`.
-/

namespace OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H2_R1

open Polynomial Filter BatemanHornConjecture
open scoped Topology

def H1 : Prop :=
  (∀ f : ℤ[X], BunyakovskyCondition f → 2 ≤ f.natDegree →
    ∀ k : ℕ, 1 ≤ k → ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n →
      (k : ℝ) * |∑ p ∈ Nat.primesBelow n \ Nat.primesBelow m,
        ((OmegaP {f} p : ℝ) - 1) / p| ≤ 1) →
  (∀ f : ℤ[X], BunyakovskyCondition f → 2 ≤ f.natDegree →
    ∃ c : ℝ, Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesBelow N, ((OmegaP {f} p : ℝ) - 1) / p)
      atTop (𝓝 c))

def H2 : Prop :=
  ∀ f : ℤ[X], BunyakovskyCondition f → 2 ≤ f.natDegree →
    ∀ k : ℕ, 1 ≤ k → ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n →
      (k : ℝ) * |∑ p ∈ Nat.primesBelow n \ Nat.primesBelow m,
        ((OmegaP {f} p : ℝ) - 1) / p| ≤ 1

theorem main : H1 → H2 → OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H2_R1
