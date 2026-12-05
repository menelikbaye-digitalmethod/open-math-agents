import Mathlib

/-!
# Flip-width is invariant under complementation

Szymon Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, Example 5.8.
https://arxiv.org/abs/2302.00352

A flip of width k labels the vertices by at most k parts and toggles
adjacency between selected pairs of parts. At each round the runner moves
along a walk of length at most r in the previous graph and is caught at
an isolated vertex in the announced graph. For a finite graph, the
least winning width is unchanged by taking its complement, including
when the runner has unbounded radius.
-/

namespace OMA.S_arxiv_2302_00352

def IsFlip {V : Type} (G H : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (part : V → Fin k) (toggle : Fin k → Fin k → Prop),
    Std.Symm toggle ∧
      ∀ v w, v ≠ w → (H.Adj v w ↔ (G.Adj v w ↔ ¬ toggle (part v) (part w)))

inductive Wins {V : Type} (legal : SimpleGraph V → Prop) (r : ℕ∞) :
    SimpleGraph V → V → Prop
  | move (G : SimpleGraph V) (v : V) (H : SimpleGraph V) (hH : legal H)
      (next : ∀ w, (∃ p : G.Walk v w, (p.length : ℕ∞) ≤ r) →
        (∃ u, H.Adj w u) → Wins legal r H w) : Wins legal r G v

noncomputable def flipWidth {V : Type} (G : SimpleGraph V) (r : ℕ∞) : ℕ :=
  sInf {k | ∀ v, Wins (fun H ↦ IsFlip G H k) r G v}

theorem main : ∀ (V : Type) [Finite V] (G : SimpleGraph V) (r : ℕ∞),
    flipWidth Gᶜ r = flipWidth G r := by
  sorry

end OMA.S_arxiv_2302_00352
