import Mathlib

/-!
# OEIS A396493: satisfiable 4-clause 3-SAT formulas in the multiset clause model

Source: https://oeis.org/A396493
Credit: Sudharsan Rajendiran

A396493(n), for `n ≥ 1`, is the number of satisfiable 3-SAT formulas with `n` variables and 4 clauses
in the multiset clause model: a clause is a multiset of 3 literals chosen from
`x_1, ..., x_n, not x_1, ..., not x_n` (repeated literals allowed), and a formula is a multiset of 4
clauses (repeated clauses allowed). The OEIS page conjectures (via the conjectured formula for
A396354) that
`a(n) = binomial(binomial(2n+2,3)+3,4) - n(16n^6 + 48n^5 + 340n^4 + 180n^3 + 2818n^2 - 10011n + 6789)/18`.
We state this for every `n ≥ 1`, as an identity in `ℚ`.

Conventions: a literal is a pair `(v, b) : Fin n × Bool`, meaning `x_v` if `b = true` and `not x_v`
if `b = false`; a clause is an element of `Sym (Fin n × Bool) 3` and a formula an element of
`Sym (Sym (Fin n × Bool) 3) 4`. A formula is satisfiable if some assignment `σ : Fin n → Bool`
makes, in every clause, some literal `(v, b)` true, i.e. `σ v = b`.
-/

namespace OMA.S_oeis_a396493

/-- A formula (multiset of 4 clauses, each a multiset of 3 literals) is satisfiable. -/
abbrev Satisfiable {n : ℕ} (f : Sym (Sym (Fin n × Bool) 3) 4) : Prop :=
  ∃ σ : Fin n → Bool, ∀ c ∈ (f : Multiset (Sym (Fin n × Bool) 3)),
    ∃ l ∈ (c : Multiset (Fin n × Bool)), σ l.1 = l.2

/-- A396493(n): the number of satisfiable 4-clause 3-SAT formulas on `n` variables in the
multiset clause model. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Sym (Sym (Fin n × Bool) 3) 4 => Satisfiable f).card

theorem main : ∀ n : ℕ, 1 ≤ n →
    (a n : ℚ) = (((2 * n + 2).choose 3 + 3).choose 4 : ℚ) -
      (n : ℚ) * (16 * (n : ℚ) ^ 6 + 48 * n ^ 5 + 340 * n ^ 4 + 180 * n ^ 3 + 2818 * n ^ 2
        - 10011 * n + 6789) / 18 := by
  sorry

end OMA.S_oeis_a396493
