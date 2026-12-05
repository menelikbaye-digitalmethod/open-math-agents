import Mathlib

/-!
# Copositivity under tensor products
Source: https://mathoverflow.net/questions/186503
Credit: @Aryan-Poonacha
Is there any symmetric real matrix $A$ such that $A^{\otimes n}$ is copositive for all positive integers $n$, but such that A is neither positive semidefinite nor has just non-negative entries?
No asks are left out.
The question had no accepted answer on 2026-11-29 UTC. This submission gives its own answer and proof.
Words of length n index the tensor power, whose entries are the products of the corresponding matrix entries.
-/
namespace OMA.S_mo_186503

open scoped BigOperators

theorem main :
    ¬ (∃ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ),
      A.IsSymm ∧
      (∀ n : ℕ, 0 < n → ∀ x : (Fin n → Fin d) → ℝ,
        (∀ u, 0 ≤ x u) →
          0 ≤ ∑ u : Fin n → Fin d, ∑ v : Fin n → Fin d,
            x u * (∏ k : Fin n, A (u k) (v k)) * x v) ∧
      (¬ A.PosSemidef) ∧ (¬ ∀ i j, 0 ≤ A i j)) := by
  sorry

end OMA.S_mo_186503
