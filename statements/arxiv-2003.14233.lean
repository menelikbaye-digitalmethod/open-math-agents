import Mathlib

/-!
# Sequential criterion for bounding the Grundy number by the b-chromatic number

Source: https://arxiv.org/abs/2003.14233

Manouchehr Zaker, *A Note Concerning the Grundy and b-Chromatic Number of
Graphs*, Proposition 1 (v1). We state the equivalence for any family indexed
by `G` and two natural-valued invariants `grundy` and `bchrom`. In the paper
these invariants are the two graph coloring numbers.
-/

namespace OMA.S_arxiv_2003_14233

open Filter

theorem main : ∀ (G : Type) (grundy bchrom : G → ℕ),
    (∃ f : ℕ → ℕ, ∀ g, grundy g ≤ f (bchrom g)) ↔
    ∀ s : ℕ → G, Tendsto (fun n => grundy (s n)) atTop atTop →
      Tendsto (fun n => bchrom (s n)) atTop atTop := by sorry

end OMA.S_arxiv_2003_14233
