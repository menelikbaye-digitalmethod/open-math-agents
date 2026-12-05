import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# A274261: Exhaustion numbers for the greedy prime offset sequence A135311

Source: https://oeis.org/A274261
Credit: @scipher888

Conjecture: Every prime `p` has a unique forbidden residue modulo `p` in the greedy prime
offset sequence `A135311`, i.e., a unique residue class `r ∈ ZMod p` that never occurs as
`A135311(n) mod p`.
-/

namespace OMA.S_oeis_a274261

/-- The greedy prime offset sequence `A135311` (0-indexed: `0, 2, 6, 8, 12, ...`).
Starting with `a(0) = 0`, each `a(n + 1)` is the least natural number `k > a(n)` such that
for every prime `p`, the residues of `a(0), ..., a(n), k` modulo `p` omit at least one
residue class in `ZMod p`. -/
noncomputable def a135311 : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    sInf {k : ℕ | a135311 n < k ∧
      ∀ p : ℕ, Nat.Prime p →
        ∃ r : ZMod p, (∀ i : Fin (n + 1), (a135311 i.1 : ZMod p) ≠ r) ∧ (k : ZMod p) ≠ r}

theorem main :
    ∀ p : ℕ, Nat.Prime p → ∃! r : ZMod p, ∀ n : ℕ, (a135311 n : ZMod p) ≠ r := by
  sorry

end OMA.S_oeis_a274261
