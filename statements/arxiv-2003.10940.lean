import Mathlib

/-!
# The scalar threshold and rate obstruction for Dörfler marking

Lars Diening and Christian Kreuzer, *On the Threshold Condition for
Dörfler Marking*, Theorem 10, equations (3.9)–(3.14) and the rate
estimate after (3.15). https://arxiv.org/abs/2003.10940

For any marking fraction θ and target rate s, the geometric block
weights allow the reliability threshold κ = 1/K to approach θ from
below while the distinguished element and the heaviest block have
exactly the required marking mass. For the paper's cycle growth and
squared estimator decay, the squared rate objective is unbounded.
The mesh-dependent part of the proof is represented by its cycle
cardinality bound and exact estimator identity.
-/

namespace OMA.S_arxiv_2003_10940

open Finset

theorem main : ∀ θ ε s : ℝ, 0 < θ → θ < 1 → 0 < ε → 0 < s →
    ∃ (M : ℕ) (κ α : ℝ), 0 < M ∧ 0 < κ ∧ κ < θ ∧ θ < κ + ε ∧
      0 < α ∧ α * (M : ℝ) < s ∧
      (let S := ∑ j ∈ range M, ((2 : ℝ) ^ (-s / (M : ℝ))) ^ j
       κ + (1-κ) / S = θ) ∧
      ∀ N E : ℕ → ℝ,
        (∀ l, (M : ℝ) * 2^l ≤ N l) →
        (∀ l, E l = ((2 : ℝ) ^ (-(α*(M : ℝ) + s)))^l) →
        ∀ B : ℝ, ∃ l, B < (N l)^(2*s) * E l := by
  sorry

end OMA.S_arxiv_2003_10940
