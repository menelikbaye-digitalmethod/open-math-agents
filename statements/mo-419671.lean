import Mathlib

/-!
# Are the countable (rayless) trees with wqo labels wqo?

Source: https://mathoverflow.net/questions/419671

The question, quoted: Let Q be a countable well-quasi-ordered set. Is the class of rayless,
countable, rooted trees with vertices labeled by elements of Q well-quasi-ordered with respect to
order-preserving and label-preserving injection?

The answer stated here is no: the claim fails for some countable well-quasi-ordered `Q`. This is
the only ask of the question, so no ask is left out.

Definitions, as the question gives them. Label-preserving means `ℓ(x) ≤ ℓ(f(x))` for every vertex
`x`. A tree is rayless if it contains no one-way infinite path. A quasi-ordering is a
well-quasi-ordering if every sequence `x_0, x_1, ...` has indices `i < k` with `x_i ≤ x_k`. So
the class of trees is well-quasi-ordered when every sequence of such trees has indices `i < j`
and an order-preserving and label-preserving injection from the `i`-th tree to the `j`-th.

Reading. A quasi-ordered set is a type with a `Preorder`. Countable includes finite. The order
of a rooted tree is the tree order: `x` is below `y` when `x` lies on the path from the root to
`y`. Order-preserving is read in its weakest form, `x` below `y` implies `f x` below `f y`; this
gives the injections the most room, so it makes the negative answer strongest.

The question had no accepted answer when read (2026-11-29 UTC); it had no answer at all. The
answer and the proof here are this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_419671

/-- The tree order of a tree `G` rooted at `o`: `x` lies on a path from the root `o` to `y`. -/
def below {V : Type} (G : SimpleGraph V) (o x y : V) : Prop :=
  ∃ p : G.Walk o y, p.IsPath ∧ x ∈ p.support

theorem main :
    ¬ (∀ (Q : Type) [Preorder Q] [Countable Q],
      (∀ s : ℕ → Q, ∃ i k : ℕ, i < k ∧ s i ≤ s k) →
      ∀ (V : ℕ → Type) (G : (n : ℕ) → SimpleGraph (V n)) (root : (n : ℕ) → V n)
        (label : (n : ℕ) → V n → Q),
        (∀ n, Countable (V n)) → (∀ n, (G n).IsTree) →
        (∀ n, ¬ ∃ p : ℕ → V n, Function.Injective p ∧ ∀ t, (G n).Adj (p t) (p (t + 1))) →
        ∃ i j : ℕ, i < j ∧ ∃ f : V i → V j, Function.Injective f ∧
          (∀ x y, below (G i) (root i) x y → below (G j) (root j) (f x) (f y)) ∧
          ∀ x, label i x ≤ label j (f x)) := by
  sorry

end OMA.S_mo_419671
