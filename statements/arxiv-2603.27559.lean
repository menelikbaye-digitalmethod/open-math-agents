import Mathlib

/-!
# Two-fold isomorphic graph pairs and unstable graphs of every order from six

Source: https://arxiv.org/abs/2603.27559, Section 5 and concluding remarks (Russell Mizzi).
Credit: @marcusbuffett
-/

namespace OMA.S_arxiv_2603_27559

/-- The two vertex bijections may act differently on the two endpoints of an arc. -/
def TwoFold {V : Type} (G H : SimpleGraph V) (α β : V ≃ V) : Prop :=
  ∀ u v, G.Adj u v ↔ H.Adj (α u) (β v)

/-- A graph is unstable exactly when it has a two-fold automorphism with distinct maps
(Theorem 2.1 of the source). -/
def Unstable {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ α β : V ≃ V, α ≠ β ∧ TwoFold G G α β

/-- The seed gives a pair at order six, and pins give connected pairs at every larger order. -/
theorem main :
    ∀ n : ℕ, 6 ≤ n →
      ∃ (V : Type) (f : Fintype V) (G H U : SimpleGraph V),
        @Fintype.card V f = n ∧
        (∃ α β : V ≃ V, TwoFold G H α β) ∧
        ¬ Nonempty (G ≃g H) ∧ (6 < n → G.Connected ∧ H.Connected) ∧ Unstable U := by
  sorry

end OMA.S_arxiv_2603_27559
