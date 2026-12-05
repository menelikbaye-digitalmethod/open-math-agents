import Mathlib

/-! # Mass balance for finite toppling sequences
Source: https://arxiv.org/abs/2609.31843, Lemma 2.1, equation (5).
Authors: Tobias Johnson, Matthew Junge, Josh Meisel.
The particle-count equation is stated for finite sequences of left jumps,
right jumps and sleep instructions. The separate characterization of sleeping
particles in the lemma is not included.
-/
namespace OMA.S_arxiv_2609_31843

inductive Instruction where
  | left | right | sleep
  deriving DecidableEq

def applyInstruction (σ : ℤ → ℤ) (p : ℤ × Instruction) : ℤ → ℤ :=
  fun v => σ v +
    (if p.2 = .right ∧ v = p.1 + 1 then 1 else 0) +
    (if p.2 = .left ∧ v = p.1 - 1 then 1 else 0) -
    (if p.2 ≠ .sleep ∧ v = p.1 then 1 else 0)

def evolve (σ : ℤ → ℤ) : List (ℤ × Instruction) → ℤ → ℤ
  | [] => σ
  | p :: ps => evolve (applyInstruction σ p) ps

theorem main : ∀ (σ : ℤ → ℤ) (steps : List (ℤ × Instruction)) (v : ℤ),
    evolve σ steps v = σ v +
      (steps.count (v - 1, .right) : ℤ) +
      (steps.count (v + 1, .left) : ℤ) -
      (steps.count (v, .left) : ℤ) -
      (steps.count (v, .right) : ℤ) := by
  sorry

end OMA.S_arxiv_2609_31843