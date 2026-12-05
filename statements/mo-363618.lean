import Mathlib

/-!
# Positive kernel vectors of weighted oriented graphs

Source: https://mathoverflow.net/questions/363618
Credit: @marcusbuffett

The concrete question asks whether the oriented graph and the rank determine the existence of a strictly positive kernel vector. Edges are exactly the positive matrix entries. Directed reachability includes a path of length zero.
-/

namespace OMA.S_mo_363618

def positiveKernel {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ M.mulVec x = 0

theorem main : ∀ (n : ℕ), 0 < n → ∀ A B : Matrix (Fin n) (Fin n) ℝ,
    A.transpose = -A → B.transpose = -B →
    (∀ i j, Relation.ReflTransGen (fun s t => 0 < A s t) i j) →
    (∀ i j, 0 < A i j ↔ 0 < B i j) → A.rank = B.rank →
    (positiveKernel A ↔ positiveKernel B) := by sorry

end OMA.S_mo_363618
