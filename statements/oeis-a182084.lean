import Mathlib

/-!
# OEIS A182084: a(n) = 3n - n/p, p the smallest prime dividing n

Source: https://oeis.org/A182084
Credit: Sudharsan Rajendiran

A182084(n) = 3n - n/p for `n ≥ 2`, where `p` is the smallest prime factor of `n`. The entry
records the conjecture (see J. Sheehan, An extremal problem in finite graph theory, 1975) that
`a(n)` is the minimal number of nodes in any non-bipartite regular graph of degree `n`,
diameter 2 and girth 4.

Hypothesis added: we state it for `n ≥ 3`. For `n = 2` (the entry's offset) there is no such
graph at all (a 2-regular graph of diameter 2 is `C4` or `C5`; the first is bipartite, the second
has girth 5), so the literal claim fails trivially there.

Conventions: a graph on `N` nodes is a `SimpleGraph (Fin N)`; regular of degree `n` is
`IsRegularOfDegree n`; non-bipartite is not 2-colorable; diameter and girth are Mathlib's
`SimpleGraph.diam` and `SimpleGraph.girth` (`diam = 2` forces connectivity, `girth = 4` forces a
4-cycle and no triangle).
-/

namespace OMA.S_oeis_a182084

/-- A182084(n) = 3n - n/p with `p` the smallest prime factor of `n`. -/
def a (n : ℕ) : ℕ := 3 * n - n / n.minFac

/-- There is a non-bipartite `n`-regular graph on `N` nodes with diameter 2 and girth 4. -/
def Admissible (n N : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree n ∧ ¬ G.Colorable 2 ∧ G.diam = 2 ∧ G.girth = 4

theorem main : ∀ n : ℕ, 3 ≤ n → IsLeast {N : ℕ | Admissible n N} (a n) := by
  sorry

end OMA.S_oeis_a182084
