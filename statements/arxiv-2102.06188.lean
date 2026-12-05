import Mathlib

/-!
# Relative closure of positive roots in type A

Christophe Breuil, Florian Herzig, Yongquan Hu, Stefano Morra, and Benjamin Schraen,
*Conjectures and results on modular representations of GL_n(K) for a p-adic field K*,
Lemma 2.3.1.2. https://arxiv.org/abs/2102.06188

Represent the positive root e_i − e_j of GL_n by i < j. A standard parabolic
is specified by consecutive blocks, encoded by a monotone block label. Its
positive Levi roots are the pairs in a single block, and its Weyl group
consists of the permutations preserving the block labels.
-/

namespace OMA.S_arxiv_2102_06188

def RootClosed {n : ℕ} (X : Fin n → Fin n → Prop) : Prop :=
  ∀ ⦃i j k⦄, i < j → j < k → X i j → X j k → X i k

theorem main : ∀ {n : ℕ} (block : Fin n → ℕ), Monotone block →
    ∀ (X : Fin n → Fin n → Prop),
      (∀ ⦃i j⦄, i < j → block i = block j → X i j) →
      RootClosed (fun i j => X i j ∧ block i ≠ block j) →
      (∀ (w : Equiv.Perm (Fin n)), (∀ t, block (w t) = block t) →
        ∀ ⦃i j⦄, i < j → X i j → block i ≠ block j → X (w i) (w j)) →
      RootClosed X := by
  sorry

end OMA.S_arxiv_2102_06188
