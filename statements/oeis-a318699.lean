import Mathlib

/-!
# OEIS A318699: a parity-alternating shared-digit greedy sequence

Source: OEIS A318699, OEIS Foundation, CC BY-SA 4.0. https://oeis.org/A318699

Name: a(n) is the smallest nonnegative integer of opposite parity to n, not yet in
the sequence, that shares a digit with a(n-1); a(0) = 1.

Conjecture (from the entry): this is a permutation of the nonnegative integers.

Reading. Decimal digits are used, and zero has the single digit 0. Two numbers
share a digit when some decimal digit occurs in both. The term a(n+1) is the least
x with x not among a(0), ..., a(n), x of parity opposite to n+1, and x sharing a
digit with a(n). Such an x always exists (append digits to a(n)), so the fallback
value 0 in `next` is never used. `state n` records a(n) together with the finite
set of terms a(0), ..., a(n). Being a permutation of the nonnegative integers
means that the map n ↦ a(n) from ℕ to ℕ is a bijection.
-/

namespace OMA.S_oeis_a318699

/-- Decimal digits of `n`, with zero having the single digit 0. -/
def digits (n : ℕ) : List ℕ := if n = 0 then [0] else Nat.digits 10 n

/-- `u` and `v` have a decimal digit in common. -/
def shares (u v : ℕ) : Prop := ∃ d ∈ digits u, d ∈ digits v

/-- `x` is an admissible choice for the term of index `n`, given the set `seen`
of earlier terms and the previous term `prev`. -/
def eligible (seen : Finset ℕ) (prev n x : ℕ) : Prop :=
  x ∉ seen ∧ x % 2 ≠ n % 2 ∧ shares prev x

/-- The least admissible choice (0 if none existed, which never happens). -/
noncomputable def next (seen : Finset ℕ) (prev n : ℕ) : ℕ := by
  classical
  exact if h : ∃ x, eligible seen prev n x then Nat.find h else 0

/-- `state n = (a(n), {a(0), ..., a(n)})`. -/
noncomputable def state : ℕ → ℕ × Finset ℕ
  | 0 => (1, {1})
  | n+1 =>
    let (v, seen) := state n
    let w := next seen v (n+1)
    (w, insert w seen)

/-- The sequence A318699. -/
noncomputable def a (n : ℕ) : ℕ := (state n).1

theorem main : Function.Bijective a := by
  sorry

end OMA.S_oeis_a318699
