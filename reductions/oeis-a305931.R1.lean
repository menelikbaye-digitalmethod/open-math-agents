import OMAStatements.S_oeis_a305931

/-!
# Reduction of OEIS A305931 (powers of 3 with a digit 0)

`OMA.S_oeis_a305931.main` states the conjecture of the entry. We split the range of the exponent:

* `H1`: the digit 0 occurs in the decimal expansion of 3^k
  for 68 < k ≤ 50000. This is a finite computation; the step proof checks it in the Lean kernel by a
  structural walk over the last 200 decimal digits of 3^k (a zero digit is accepted only at a position below
  the length of 3^k).
* `H2`: the same for every k > 50000. This is the open part of the conjecture; nothing beyond numerical
  evidence is known (the entry states it as a conjecture).
* `H3`: the second conjecture of the entry (each count of zero digits occurs for finitely many k),
  kept as stated; it is open.
-/

namespace OMA.R_oeis_a305931_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ k : ℕ, 68 < k → k ≤ 50000 → 0 ∈ Nat.digits 10 (3 ^ k)

/-- The open tail. -/
def H2 : Prop :=
  ∀ k : ℕ, 50000 < k → 0 ∈ Nat.digits 10 (3 ^ k)

/-- The second conjecture of the entry, unchanged. -/
def H3 : Prop :=
  ∀ n : ℕ, {k : ℕ | (Nat.digits 10 (3 ^ k)).count 0 = n}.Finite

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a305931.main := by
  intro h1 h2 h3
  refine ⟨fun k hv => ?_, h3⟩
  by_cases h : k ≤ 50000
  · exact h1 k hv h
  · exact h2 k (by omega)

end OMA.R_oeis_a305931_R1
