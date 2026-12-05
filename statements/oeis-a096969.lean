import Mathlib

/-!
# A096969: numberings of the n X n grid by 1, 2, ..., n^2 with successive integers in adjacent cells

Source: https://oeis.org/A096969

A096969(n) (offset 1) is the number of ways to number the cells of an `n × n` square grid with
`1, 2, 3, …, n²` so that successive integers are in horizontally or vertically adjacent cells,
i.e. the number of directed Hamiltonian paths in the `n × n` grid graph
(1, 8, 40, 552, 8648, 458696, …).

Conjecture (Nicolas Bělohoubek, Jun 12 2022):
*Limit_{n->oo} log_(n+1)!(a(n+1)) - log_n!(a(n)) = c, where 0.09 < c < 0.11.*

Conventions:
* `log_m!(x)` is the logarithm of `x` to base `m!`, `Real.logb`.
* A numbering is a bijection `f : Fin (n²) ≃ Fin n × Fin n` (number `i + 1` goes to cell `f i`);
  cells are adjacent when they agree in one coordinate and differ by one in the other.
* The conjecture is stated as written: the limit exists and lies strictly between 0.09 and 0.11.
  The values of `a` at small `n` (where `logb` to base `1! = 1` is degenerate) do not matter.

What is known: the terms are known up to n = 15 or so; no limit statement of this kind is known.
-/

namespace OMA.S_oeis_a096969

open Filter Topology

/-- Two cells of the `n × n` grid are horizontally or vertically adjacent. -/
def GridAdj (n : ℕ) (p q : Fin n × Fin n) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

instance (n : ℕ) : DecidableRel (GridAdj n) := fun _ _ => by unfold GridAdj; infer_instance

/-- A096969(n): numberings of the `n × n` grid by `1, …, n²` (here `0, …, n² - 1`) in which
successive numbers occupy adjacent cells. -/
def a (n : ℕ) : ℕ :=
  Fintype.card {f : Fin (n ^ 2) ≃ Fin n × Fin n //
    ∀ i j : Fin (n ^ 2), j.val = i.val + 1 → GridAdj n (f i) (f j)}

theorem main : ∃ c : ℝ, 0.09 < c ∧ c < 0.11 ∧
    Tendsto (fun n : ℕ => Real.logb ((n + 1).factorial : ℝ) (a (n + 1)) -
      Real.logb (n.factorial : ℝ) (a n)) atTop (𝓝 c) := by
  sorry

end OMA.S_oeis_a096969
