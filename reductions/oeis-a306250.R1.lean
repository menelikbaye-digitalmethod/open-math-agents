import OMAStatements.S_oeis_a306250

/-!
# Reduction of OEIS A306250 (every n is x(3x+1) + y(3y-1) + z(3z+2) + w(3w-2) with x, y, z, w >= 0 and xyz = 0)

`OMA.S_oeis_a306250.main` states the conjecture of the entry. We split the range:

* `H1`: every n ≤ 50000 is x(3x+1) + y(3y-1) + z(3z+2) + w(3w-2) with nonnegative integers x, y, z, w
  and xyz = 0. This is a finite computation; the step proof checks it in the Lean kernel (one witness
  tuple per n, packed into big numerals).
* `H2`: the same for every n > 50000. This is the open part of Sun's conjecture; the entry reports a
  verification for n ≤ 10^6, and no proof is known.
-/

namespace OMA.R_oeis_a306250_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 50000 → 0 < OMA.S_oeis_a306250.a n

/-- The open tail. -/
def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → 0 < OMA.S_oeis_a306250.a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306250.main := by
  intro h1 h2 n
  by_cases h : n ≤ 50000
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_oeis_a306250_R1
