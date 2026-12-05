import Mathlib

/-!
# Bounded flip-width and bounded merge-width

Source: Jan Dreier and Szymon Toruńczyk, *Merge-width and First-Order
Model Checking*, Conjecture 1.17 (equivalence of conditions 1 and 2),
Definitions 3.1–3.2 and §7.3, https://arxiv.org/abs/2502.18065.

A partition is represented by a map from vertices to block labels,
with empty fibers ignored. A flip game on a finite graph has finite
branching, so a winning strategy has a finite round bound for each
starting vertex.
-/

namespace OMA.S_arxiv_2502_18065

def Within {V : Type} (H : SimpleGraph V) (r : ℕ) (v w : V) : Prop :=
  ∃ p : H.Walk v w, p.length ≤ r

/-- A flip changes adjacency on all distinct pairs in the same chosen
pair of blocks, with at most `k` nonempty blocks. -/
def IsFlip {V : Type} (G H : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (P : V → V) (flip : V → V → Bool),
    (Set.range P).ncard ≤ k ∧
    ∀ v w, v ≠ w →
      (H.Adj v w ↔ if flip (P v) (P w) then ¬ G.Adj v w else G.Adj v w)

/-- The runner moves in the previous graph and is caught if isolated
in the new flip. Every announced graph is a flip of the original. -/
def WinsIn {V : Type} (G : SimpleGraph V) (r k : ℕ) :
    ℕ → SimpleGraph V → V → Prop
  | 0, _, _ => False
  | t + 1, previous, v =>
    ∃ next : SimpleGraph V, IsFlip G next k ∧
      ∀ w, Within previous r v w →
        (∀ z, ¬ next.Adj w z) ∨ WinsIn G r k t next w

def HasFlipWidth {V : Type} (G : SimpleGraph V) (r k : ℕ) : Prop :=
  ∀ v, ∃ t, WinsIn G r k t G v

/-- The adjacency of unresolved pairs depends only on their two blocks. -/
def UniformUnresolved {V : Type} (G R : SimpleGraph V) (P : V → V) : Prop :=
  ∃ defaultAdj : V → V → Bool,
    ∀ v w, v ≠ w → ¬ R.Adj v w → (G.Adj v w ↔ defaultAdj (P v) (P w) = true)

/-- The graph of resolved pairs is monotone. At each transition the
width counts old blocks reachable using the new resolved pairs. -/
def HasMergeWidth {V : Type} (G : SimpleGraph V) (r k : ℕ) : Prop :=
  ∃ (t : ℕ) (P : Fin (t + 1) → V → V) (R : Fin (t + 1) → SimpleGraph V),
    Function.Injective (P 0) ∧
    (∀ v w, P (Fin.last t) v = P (Fin.last t) w) ∧
    (∀ i, UniformUnresolved G (R i) (P i)) ∧
    ∀ i : Fin t,
      R i.castSucc ≤ R i.succ ∧
      (∀ v w, P i.castSucc v = P i.castSucc w → P i.succ v = P i.succ w) ∧
      ∀ v, (P i.castSucc '' {w | Within (R i.succ) r v w}).ncard ≤ k

theorem main :
    ∀ C : (n : ℕ) → SimpleGraph (Fin (n + 1)) → Prop,
      (∀ r : ℕ, ∃ k : ℕ, ∀ n G, C n G → HasFlipWidth G r k) ↔
        (∀ r : ℕ, ∃ k : ℕ, ∀ n G, C n G → HasMergeWidth G r k) := by
  sorry

end OMA.S_arxiv_2502_18065
