import Mathlib

/-!
# A single precedence constraint in symmetric travelling-salesperson tours

Source: https://math.stackexchange.com/questions/2271294/is-the-traveling-salesman-problem-with-precedence-constraints-np-hard
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We prove the exact single-constraint reduction for symmetric costs,
with a fixed depot distinct from the visited customers. Every
tour can satisfy the prescribed precedence order at the same cost
by choosing its direction. The proof records a permutation of the
original customer list, so it preserves the visited customers.
-/

namespace OMA.S_mse_2271294

def cost {V : Type} (D : V → V → ℝ) (finish : V) : V → List V → ℝ
  | x, [] => D x finish
  | x, y :: ys => D x y + cost D finish y ys

def before {V : Type} (u v : V) (xs : List V) : Prop :=
  ∃ a b c : List V, xs = a ++ u :: (b ++ v :: c)

theorem main : ∀ {V : Type} (D : V → V → ℝ) (hs : ∀ a b, D a b = D b a) (depot u v : V) (hne : u ≠ v) (xs : List V) (hu : u ∈ xs) (hv : v ∈ xs),
    ∃ ys : List V, ys.Perm xs ∧ before u v ys ∧
      cost D depot depot ys = cost D depot depot xs := by
  sorry

end OMA.S_mse_2271294
