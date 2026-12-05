import OMAStatements.S_oeis_a223174

/-!
# Reduction of OEIS A223174 (every odd m > 17 other than 25 and 49 is p + 8q with p, q prime)

`OMA.S_oeis_a223174.main` states the conjecture of the entry. We split the range:

* `H1`: every odd m with 17 < m, m ≠ 25, m ≠ 49 and m ≤ 2·20000 + 1 is p + 8q with p, q prime. This
  is a finite computation; the step proof checks it in the Lean kernel (one witness q per m, tested
  against a bitset prime sieve).
* `H2`: the same for every larger odd m. This is the open part of the conjecture; the entry gives no
  proof, only data, and the statement file reports a brute-force check only below m = 40000.
-/

namespace OMA.R_oeis_a223174_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 17 < m → m ≠ 25 → m ≠ 49 → m ≤ 2 * 20000 + 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q

/-- The open tail. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 17 < m → m ≠ 25 → m ≠ 49 → 2 * 20000 + 1 < m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a223174.main := by
  intro h1 h2 m hm he0 he1 he2
  by_cases h : m ≤ 2 * 20000 + 1
  · exact h1 m hm he0 he1 he2 h
  · exact h2 m hm he0 he1 he2 (by omega)

end OMA.R_oeis_a223174_R1
