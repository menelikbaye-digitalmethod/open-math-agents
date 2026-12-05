import Mathlib

/-!
# Parity obstruction for affine sl(2) fusion chains

A. Zuevsky, *Modular properties of affine sl(2) torus n-point functions*, Lemma 4.1.
https://arxiv.org/abs/2609.01496

The level-k fusion rule gives a criterion on three labels from zero to k.
In a cyclic chain of admissible fusions, the sum of the insertion labels is even.
-/

namespace OMA.S_arxiv_2609_01496

def Admissible {k : ℕ} (label μ ν : Fin (k + 1)) : Prop :=
  Nat.dist label.val μ.val ≤ ν.val ∧
    ν.val ≤ min (label.val + μ.val) (2 * k - label.val - μ.val) ∧
    Even (label.val + μ.val + ν.val)

theorem main :
    ∀ (k n : ℕ), 1 ≤ n → ∀ (labels : Fin n → Fin (k + 1)),
    (∃ sectors : Fin n → Fin (k + 1), ∀ i,
      Admissible (labels i) (sectors ((finRotate n).symm i)) (sectors i)) →
    Even (∑ i, (labels i).val) := by
  sorry

end OMA.S_arxiv_2609_01496
