import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Abel
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The rank-one quadratic covariance equation and its iteration
Source: https://mathoverflow.net/questions/287956 (CC BY-SA). Credit: @davidNbreslauer.

The author clarifies S=ssᵀ in comment 712675. Robert Israel's comment 712677 rules
out nonzero positive-semidefinite covariance solutions. The original also asks which
root its third iteration selects. This statement classifies all real symmetric roots
and the exact basin and selected limit for every real symmetric starting matrix,
including aᵀs=0, the repeated-root threshold, and the frequently used zero start.
-/

section
namespace OMA.S_mo_287956
open Matrix Filter Topology

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def outer {n : ℕ} (a : Vec n) : Mat n := Matrix.vecMulVec a a

def Solvent {n : ℕ} (a s : Vec n) (C : Mat n) : Prop :=
  C.IsSymm ∧ C * outer s * C + C + outer a = 0

def step {n : ℕ} (a s : Vec n) (C : Mat n) : Mat n :=
  -outer a - C * outer s * C

def orbit {n : ℕ} (a s : Vec n) (C : Mat n) : ℕ → Mat n
  | 0 => C
  | k+1 => step a s (orbit a s C k)

def scalar (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => 1 + q * (scalar q k)^2

noncomputable def smallRoot (q : ℝ) : ℝ := 2 / (1 + Real.sqrt (1 - 4*q))

end OMA.S_mo_287956
end

section
namespace OMA.S_mo_287956
open Matrix

def trajectory (q x : ℝ) : ℕ → ℝ
  | 0 => x
  | k+1 => q+(trajectory q x k)^2

noncomputable def high (q : ℝ) : ℝ := (1+Real.sqrt (1-4*q))/2
noncomputable def low (q : ℝ) : ℝ := (1-Real.sqrt (1-4*q))/2

def state {n : ℕ} (s : Vec n) (C : Mat n) : ℝ := -((C *ᵥ s) ⬝ᵥ s)

end OMA.S_mo_287956
end

namespace OMA.S_mo_287956
open Matrix Filter Topology

theorem main : ∀ (n : ℕ) (a s : Vec n) (C : Mat n),
    let b := a ⬝ᵥ s
    let q := b^2
    let x := state s C
    ((Solvent a s C ∧ C.PosSemidef) ↔ a = 0 ∧ C = 0) ∧
    (b ≠ 0 → (Solvent a s C ↔ 4*q ≤ 1 ∧
      (C = (-(low q / q)) • outer a ∨ C = (-(high q / q)) • outer a))) ∧
    (b = 0 → (Solvent a s C ↔
      C = -outer a ∨ ∃ v : Vec n, v ⬝ᵥ s = -1 ∧ C = -outer a - outer v)) ∧
    (C.IsSymm → ((∃ B : Mat n, Tendsto (orbit a s C) atTop (𝓝 B)) ↔
      4*q ≤ 1 ∧ |x| ≤ high q)) ∧
    (C.IsSymm → b ≠ 0 → 4*q ≤ 1 → |x| ≤ high q →
      let z := if |x| = high q then high q else low q
      Tendsto (orbit a s C) atTop (𝓝 ((-z/q) • outer a))) ∧
    (C.IsSymm → b = 0 → |x| < 1 → Tendsto (orbit a s C) atTop (𝓝 (-outer a))) ∧
    (C.IsSymm → b = 0 → |x| = 1 → ∀ k : ℕ,
      orbit a s C (k+1) = -outer a - outer (C *ᵥ s)) ∧
    (4*q ≤ 1 → Tendsto (orbit a s 0) atTop (𝓝 ((-smallRoot q) • outer a))) ∧
    (1 < 4*q → ∃ i, Tendsto (fun k => orbit a s 0 k i i) atTop atBot) := by
  sorry

end OMA.S_mo_287956
