import Mathlib

/-!
# Balance and vertex partitions of signed graphs

Joel Foisy, *A spatial version of Tutte’s conflict graph*,
Harary’s balance criterion as stated in Section 4.
https://arxiv.org/abs/2207.06244

A signed graph is balanced when the product of the edge signs on
every cycle is positive. Equivalently, vertices can be assigned
two labels so that an edge is positive exactly when its endpoints
have the same label. The two signs are the units of the integers.
-/

namespace OMA.S_arxiv_2207_06244

open SimpleGraph
open scoped Sym2

def walkSign {V : Type*} {G : SimpleGraph V} {u v : V}
    (sign : Sym2 V → ℤˣ) (p : G.Walk u v) : ℤˣ :=
  (p.edges.map sign).prod

theorem main : ∀ {V : Type*} (G : SimpleGraph V) (sign : Sym2 V → ℤˣ),
    (∀ (v : V) (c : G.Walk v v), c.IsCycle → walkSign sign c = 1) ↔
      ∃ label : V → ℤˣ, ∀ (u v : V), G.Adj u v → sign s(u, v) = label u * label v := by
  sorry

end OMA.S_arxiv_2207_06244
