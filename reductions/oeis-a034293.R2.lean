import OMAStatements.S_oeis_a034293

/-!
# Reduction of OEIS A034293 (2^k has no digit 2 only finitely often, the largest k is 168)

`OMA.S_oeis_a034293.main` states that `IsTerm 168` holds and that every `IsTerm k` has `k ≤ 168`, where
`IsTerm k` says that the digit 2 does not occur in the decimal expansion of 2^k. We split the
range of the exponent:

* `H1`: `IsTerm 168` (the digit 2 is missing from 2^168), and the digit 2 occurs in 2^k for
  168 < k ≤ 30000. This is a finite computation; the step proof checks it in the Lean kernel by a
  structural walk over the last 200 decimal digits of 2^k.
* `H2`: the digit 2 occurs in 2^k for every k > 30000. This is the open part of the conjecture;
  nothing beyond numerical evidence is known.
-/

namespace OMA.R_oeis_a034293_R2

/-- The verified range. -/
def H1 : Prop :=
  (¬ 2 ∈ Nat.digits 10 (2 ^ 168)) ∧
    ∀ k : ℕ, 168 < k → k ≤ 30000 → 2 ∈ Nat.digits 10 (2 ^ k)

/-- The open tail. -/
def H2 : Prop :=
  ∀ k : ℕ, 30000 < k → 2 ∈ Nat.digits 10 (2 ^ k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a034293.main := by
  intro h1 h2
  refine ⟨h1.1, fun k hv => ?_⟩
  unfold OMA.S_oeis_a034293.IsTerm at hv
  by_contra hc
  by_cases h : k ≤ 30000
  · exact hv (h1.2 k (by omega) h)
  · exact hv (h2 k (by omega))

end OMA.R_oeis_a034293_R2
