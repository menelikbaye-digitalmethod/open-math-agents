import Mathlib

/-!
# Optimal colorings

Source: https://mathoverflow.net/questions/466637
Credit: @petepp2

Let `G` be a (possibly infinite) graph with chromatic number `χ(G)`, a cardinal. For a proper
coloring `c` with `χ(G)` colours, let `Fib(c)` be its set of nonempty colour classes. A proper
coloring `c₀` is optimal if `|Fib(c₀) \ Fib(c)| ≤ |Fib(c) \ Fib(c₀)|` for every proper coloring
`c` with `χ(G)` colours. Does every graph have an optimal coloring?

For finite graphs the answer is trivially yes; the content is in infinite chromatic numbers. A
coloring with `κ` colours is a `G.Coloring α` with `#α = κ`. We state the positive answer.
-/

namespace OMA.S_mo_466637

open Cardinal

/-- The chromatic number of `G` as a cardinal. -/
noncomputable def chi {V : Type} (G : SimpleGraph V) : Cardinal :=
  sInf {κ | ∃ (α : Type) (_ : G.Coloring α), #α = κ}

/-- The nonempty colour classes of `c`. -/
def Fib {V α : Type} {G : SimpleGraph V} (c : G.Coloring α) : Set (Set V) :=
  {s | s.Nonempty ∧ ∃ a : α, s = c ⁻¹' {a}}

/-- MathOverflow 466637: every graph has an optimal coloring. -/
theorem main : ∀ (V : Type) (G : SimpleGraph V), ∃ (α : Type) (c₀ : G.Coloring α),
    #α = chi G ∧ ∀ (β : Type) (c : G.Coloring β), #β = chi G →
      #↥(Fib c₀ \ Fib c) ≤ #↥(Fib c \ Fib c₀) := by
  sorry

end OMA.S_mo_466637
