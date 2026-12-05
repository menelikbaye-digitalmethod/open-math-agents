import OMAStatements.S_oeis_a360930
import Mathlib

open OMA.S_oeis_a360930

namespace OMA.R_oeis_a360930_R1

/-- Boundary cases, verifiable by direct computation: the last exceptional odd
number is not expressible, and the finitely many odd numbers just above it are. -/
def H1 : Prop :=
  ¬ Expressible 772277 ∧
    ∀ n : ℕ, n % 2 = 1 → 772277 < n → n ≤ 772299 → Expressible n

/-- The general remaining case: every odd number above 772299 is expressible. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 2 = 1 → 772299 < n → Expressible n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360930.main := by
  rintro ⟨hbase, hsmall⟩ hlarge
  refine ⟨hbase, ?_⟩
  intro n hn hgt
  by_cases hle : n ≤ 772299
  · exact hsmall n hn hgt hle
  · exact hlarge n hn (by omega)

end OMA.R_oeis_a360930_R1
