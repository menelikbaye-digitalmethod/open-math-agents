import Mathlib

/-!
# Existence of certain graph gadget related to coloring odd hole free graph

Source: https://mathoverflow.net/questions/211209 (joro, 10 July 2015)
Credit: @sobrien032

> Let $G$ be simple $k$-chromatic connected graph with two
> vertices $u,v$.
>
> Is it possible $G$ to satisfy:
>
> 1. All induced $uv$ paths have odd order (even number of
> edges).
>
> 2. In all proper $k$ colorings, $u$ and $v$ have distinct colors
>
> 3. (optional) $G$ doesn't contain induced $C_{2n+1}$ for $n>1$

`main` asserts existence with conditions 1 and 2, and existence with all three.

Conventions:
* A witness is a connected `SimpleGraph` on a vertex type, with two distinct
  vertices and chromatic number exactly the natural number `k`. The question
  gives no bound on the graph's order and states no finiteness hypothesis.
  The existential quantifier allows any `k`, including the motivating case `k = 3`.
* A proper `k`-coloring is a Mathlib `Coloring (Fin k)`. The exact chromatic
  number ensures that such colorings exist and use every color.
* An induced path is a Mathlib walk that is both a path and chordless in `G`.
  Its length counts edges, so odd order means even length.
* The optional condition forbids induced copies of Mathlib's cycle graph
  on `2 * n + 1` vertices for all natural `n > 1`, starting with length five.

The conditional edge-replacement discussion, the complexity remarks, and the
reported small search motivate the existence question and are outside its claim.
-/

namespace OMA.S_mo_211209

/-- The two required gadget conditions, together with the hypotheses on the graph. -/
def IsGadget {V : Type*} (G : SimpleGraph V) (k : ℕ) (u v : V) : Prop :=
  G.Connected ∧ u ≠ v ∧ G.chromaticNumber = k ∧
    (∀ p : G.Walk u v, p.IsPath → p.IsChordless → Even p.length) ∧
    (∀ c : G.Coloring (Fin k), c u ≠ c v)

/-- Absence of induced odd cycles of length at least five. -/
def OddHoleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ n : ℕ, 1 < n → ¬ (SimpleGraph.cycleGraph (2 * n + 1)).IsIndContained G

/-- A gadget exists in each of the two versions of the question. -/
theorem main :
    (∃ (k : ℕ) (V : Type) (G : SimpleGraph V) (u v : V), IsGadget G k u v) ∧
    (∃ (k : ℕ) (V : Type) (G : SimpleGraph V) (u v : V), IsGadget G k u v ∧ OddHoleFree G) := by
  sorry

end OMA.S_mo_211209
