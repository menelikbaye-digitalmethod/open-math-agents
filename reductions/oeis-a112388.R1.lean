import OMAStatements.S_oeis_a112388

/-!
# Reduction of OEIS A112388 (2^n contains every decimal digit for n > 168)

`OMA.S_oeis_a112388.main` states the conjecture of the entry. We split the range of the exponent:

* `H1`: every decimal digit occurs in the decimal expansion of 2^n
  for 168 < n ≤ 10168. This is a finite computation; the step proof checks it in the Lean kernel by a
  structural walk over the last 200 decimal digits of 2^n (a zero digit is accepted only at a position below
  the length of 2^n).
* `H2`: the same for every n > 10168. This is the open part of the conjecture; nothing beyond numerical
  evidence is known (the entry states it as a conjecture, checked by Robert Israel up to n = 20000).
-/

namespace OMA.R_oeis_a112388_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ n : ℕ, 168 < n → n ≤ 10168 → OMA.S_oeis_a112388.ContainsEveryDigit (2 ^ n)

/-- The open tail. -/
def H2 : Prop :=
  ∀ n : ℕ, 10168 < n → OMA.S_oeis_a112388.ContainsEveryDigit (2 ^ n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a112388.main := by
  intro h1 h2 n hv
  by_cases h : n ≤ 10168
  · exact h1 n hv h
  · exact h2 n (by omega)

end OMA.R_oeis_a112388_R1
