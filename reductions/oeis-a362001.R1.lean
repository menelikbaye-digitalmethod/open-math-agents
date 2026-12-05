import OMAStatements.S_oeis_a362001
import Mathlib

/-!
# Reduction for OEIS A362001: finite range plus open tail

A362001 asks whether every `k > 327` has the decimal digits of `k ^ 2` as a
subsequence of the decimal digits of `2 ^ k`.  The OEIS entry reports the
conjecture verified only up to `10 ^ 6`, so the general case is open.

* `H1`: the finite range `328 <= k <= 350` is checked directly by computation.
* `H2` (open core): the same claim for every `k > 350`.

`main` is a case split between the bounded range and the open tail.
-/

namespace OMA.R_oeis_a362001_R1

open OMA.S_oeis_a362001

/-- The bounded cases `328 <= k <= 350` are verified computationally. -/
def H1 : Prop :=
  ∀ k ∈ Finset.Icc 328 350,
    (Nat.digits 10 (k ^ 2)).Sublist (Nat.digits 10 (2 ^ k))

/-- The open core: the claim for every `k > 350`. -/
def H2 : Prop :=
  ∀ k : ℕ, 350 < k →
    (Nat.digits 10 (k ^ 2)).Sublist (Nat.digits 10 (2 ^ k))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362001.main := by
  intro h1 h2 k hk
  by_cases h : k ≤ 350
  · exact h1 k (Finset.mem_Icc.mpr ⟨by omega, h⟩)
  · exact h2 k (by omega)

end OMA.R_oeis_a362001_R1
