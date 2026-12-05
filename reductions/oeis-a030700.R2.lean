import OMAStatements.S_oeis_a030700

/-!
# Reduction of OEIS A030700 (3^n has no zero digit only for n in the listed terms, the largest 68)

`OMA.S_oeis_a030700.main` states that `IsTerm 68` holds and that every `IsTerm n` has `n ≤ 68`, where
`IsTerm n` says that the digit 0 does not occur in the decimal expansion of 3^n. We split the
range of the exponent:

* `H1`: `IsTerm 68` (the digit 0 is missing from 3^68), and the digit 0 occurs in 3^n for
  68 < n ≤ 30000. This is a finite computation; the step proof checks it in the Lean kernel by a
  structural walk over the last 200 decimal digits of 3^n (a zero digit is accepted only at a position below the length of 3^n).
* `H2`: the digit 0 occurs in 3^n for every n > 30000. This is the open part of the conjecture;
  nothing beyond numerical evidence is known.
-/

namespace OMA.R_oeis_a030700_R2

/-- The verified range. -/
def H1 : Prop :=
  (¬ 0 ∈ Nat.digits 10 (3 ^ 68)) ∧
    ∀ n : ℕ, 68 < n → n ≤ 30000 → 0 ∈ Nat.digits 10 (3 ^ n)

/-- The open tail. -/
def H2 : Prop :=
  ∀ n : ℕ, 30000 < n → 0 ∈ Nat.digits 10 (3 ^ n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a030700.main := by
  intro h1 h2
  refine ⟨h1.1, fun n hv => ?_⟩
  unfold OMA.S_oeis_a030700.IsTerm at hv
  by_contra hc
  by_cases h : n ≤ 30000
  · exact hv (h1.2 n (by omega) h)
  · exact hv (h2 n (by omega))

end OMA.R_oeis_a030700_R2
