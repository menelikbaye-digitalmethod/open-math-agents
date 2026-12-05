import Mathlib

/-!
# OEIS A094087: domination number of the Cartesian product of two n-cycles

Source: https://oeis.org/A094087
Credit: Sudharsan Rajendiran

A094087(n) (offset 1) is the domination number of the torus grid graph `C_n × C_n`, the Cartesian
product of two `n`-cycles. Richard Bean (Sep 08 2006) conjectured that `a(5n-1) = 5n^2 - n` and
`a(5n+1) = 5n^2 + 4n - 1` for `n ≥ 1` (Assadian proved that both formulas are upper bounds). We
state both formulas as a conjunction.

Conventions: the vertices are `ZMod m × ZMod m`; two vertices are adjacent when they agree in one
coordinate and differ by `± 1` in the other (for `m ≥ 3` this is exactly `C_m × C_m`; the
conjecture only involves `m ≥ 4`). A dominating set is a finite set `D` of vertices such that every
vertex is in `D` or adjacent to a vertex of `D`; `a m` is the least size of a dominating set
(the whole vertex set dominates, so the set of sizes is nonempty).
-/

namespace OMA.S_oeis_a094087

/-- Adjacency in the torus grid graph `C_m × C_m`. -/
def Adj {m : ℕ} (u v : ZMod m × ZMod m) : Prop :=
  (u.1 = v.1 ∧ (u.2 = v.2 + 1 ∨ u.2 = v.2 - 1)) ∨ (u.2 = v.2 ∧ (u.1 = v.1 + 1 ∨ u.1 = v.1 - 1))

/-- A094087(m): the domination number of `C_m × C_m`. -/
noncomputable def a (m : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset (ZMod m × ZMod m), D.card = k ∧
    ∀ v : ZMod m × ZMod m, ∃ d ∈ D, d = v ∨ Adj d v}

theorem main :
    ∀ n : ℕ, 1 ≤ n → a (5 * n - 1) = 5 * n ^ 2 - n ∧ a (5 * n + 1) = 5 * n ^ 2 + 4 * n - 1 := by
  sorry

end OMA.S_oeis_a094087
