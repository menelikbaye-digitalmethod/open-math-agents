import OMAStatements.S_oeis_a003001
import Mathlib

/-! # Reduction oeis-a003001.R1 - reduced numbers, low levels vs high levels

The Smeets conjecture: for every multiplicative persistence `p ≠ 2` the set
of reduced numbers (class representatives, `IsReduced`) of persistence `p`
is finite. The underlying belief is that `11` is the largest persistence
occurring at all. Split on the level:

* `H1` : levels `p ≤ 11`, `p ≠ 2` — a finite list of per-level finiteness
  claims (for `p = 0` and `p = 1` the set is even provably finite/empty;
  the remaining levels `3 ≤ p ≤ 11` are the conjectured ones).
* `H2` : no number has persistence above `11`, so for `p ≥ 12` the set is
  outright empty. -/

namespace OMA.R_oeis_a003001_R1

/-- Low levels: for `p ≤ 11`, `p ≠ 2`, finitely many reduced numbers have
persistence `p`. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≠ 2 → p ≤ 11 →
    {n : ℕ | OMA.S_oeis_a003001.IsReduced n ∧
      OMA.S_oeis_a003001.persistence n = p}.Finite

/-- The persistence bound: every number has multiplicative persistence at
most `11`. -/
def H2 : Prop :=
  ∀ n : ℕ, OMA.S_oeis_a003001.persistence n ≤ 11

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a003001.main := by
  intro h1 h2 p hp
  rcases Nat.lt_or_ge p 12 with hb | hb
  · exact h1 p hp (by omega)
  · apply Set.finite_empty.subset
    rintro n ⟨-, hnp⟩
    exact absurd hnp (by have hle := h2 n; omega)

end OMA.R_oeis_a003001_R1
