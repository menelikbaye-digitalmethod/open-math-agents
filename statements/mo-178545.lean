import Mathlib

/-!
# Duration and critical group order in chip-firing games

Source: https://mathoverflow.net/questions/178545
Credit: @edjez. Sam Hopkins proposed the path–star comparison in the source discussion.
-/

namespace OMA.S_mo_178545

open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Firing sends one chip to each neighbor and subtracts the degree at the fired vertex. -/
noncomputable def fire (G : SimpleGraph V) (x : V → ℤ) (v u : V) : ℤ :=
  x u - (if u = v then (G.degree v : ℤ) else 0) + (if G.Adj v u then 1 else 0)

/-- A finite sequence of legal, single-vertex firings. -/
inductive Plays (G : SimpleGraph V) : (V → ℤ) → ℕ → (V → ℤ) → Prop
  | nil (x) : Plays G x 0 x
  | cons {x y l} (v : V) (legal : (G.degree v : ℤ) ≤ x v)
      (tail : Plays G (fire G x v) l y) : Plays G x (l+1) y

/-- Lengths of legal plays from any nonnegative placement of exactly `k` chips. -/
def lengths (G : SimpleGraph V) (k : ℕ) : Set ℕ :=
  {l | ∃ x y, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = (k : ℤ) ∧ Plays G x l y}

/-- The spanning-tree count equals the order of the critical group of a connected graph. -/
noncomputable def criticalOrder (G : SimpleGraph V) : ℕ :=
  Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree}

/-- Two trees of equal size and critical order exhibit different exact maximal durations.
Taking `k` arbitrarily large also rules out any finite duration bound in terms of order alone. -/
theorem main : ∀ k : ℕ,
    let P := SimpleGraph.pathGraph (k + 2)
    let S := SimpleGraph.starGraph (0 : Fin (k + 2))
    criticalOrder P = 1 ∧ criticalOrder S = 1 ∧
      IsGreatest (lengths P k) ((k + 2).choose 3) ∧ IsGreatest (lengths S k) k := by
  sorry

end OMA.S_mo_178545
