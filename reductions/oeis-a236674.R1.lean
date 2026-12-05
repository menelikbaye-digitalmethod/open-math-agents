import OMAStatements.S_oeis_a236674

/-!
# Reduction of OEIS A236674 (3^n contains every decimal digit for n > 106)

`OMA.S_oeis_a236674.main` states the conjecture of the entry. We split the range of the exponent:

* `H1`: the claim about the excluded exponent, and every decimal digit occurs in the decimal expansion of 3^n
  for 106 < n ≤ 10106. This is a finite computation; the step proof checks it in the Lean kernel by a
  structural walk over the last 200 decimal digits of 3^n (a zero digit is accepted only at a position below
  the length of 3^n).
* `H2`: the same for every n > 10106. This is the open part of the conjecture; nothing beyond numerical
  evidence is known (the entry states it as a conjecture).
-/

namespace OMA.R_oeis_a236674_R1

/-- The verified range. -/
def H1 : Prop :=
  (4 ∉ Nat.digits 10 (3 ^ 106)) ∧
    ∀ n : ℕ, 106 < n → n ≤ 10106 → OMA.S_oeis_a236674.AllDigits n

/-- The open tail. -/
def H2 : Prop :=
  ∀ n : ℕ, 10106 < n → OMA.S_oeis_a236674.AllDigits n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236674.main := by
  intro h1 h2
  refine ⟨h1.1, fun n hv => ?_⟩
  by_cases h : n ≤ 10106
  · exact h1.2 n hv h
  · exact h2 n (by omega)

end OMA.R_oeis_a236674_R1
