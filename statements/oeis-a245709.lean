import Mathlib

namespace OMA.S_oeis_a245709

noncomputable def next (p : ℕ) : ℕ :=
  sInf {q | p < q ∧ Nat.Prime q}

/-- A003961 sends each prime factor, with multiplicity, to the next prime. -/
noncomputable def shift (n : ℕ) : ℕ :=
  (n.primeFactorsList.map next).prod

/-- A245606, with zero adjoined for the convenience of indexing. -/
noncomputable def perm (n : ℕ) : ℕ :=
  if h : n ≤ 1 then n
  else if n % 2 = 0 then 1 + shift (perm (n / 2))
  else shift (1 + perm (n / 2))
termination_by n
decreasing_by all_goals exact Nat.div_lt_self (by omega) (by decide)

noncomputable def evenHalf (n : ℕ) : ℕ := perm (2*n) / 2

noncomputable def oddHalf (n : ℕ) : ℕ := (1 + perm (2*n - 1)) / 2

/-- A245605 is the inverse of A245606. Its graph is expressed relationally.
A245607 and A245707 are the halved even and rounded-up odd bisections
of A245605. A245709 lists the common fixed points of A245607 ∘ A245708
and A245707 ∘ A245608. -/
def IsCommonFixed (n : ℕ) : Prop :=
  0 < n ∧
  (∃ e, 0 < e ∧ perm e = 2 * oddHalf n ∧ e / 2 = n) ∧
  (∃ o, 0 < o ∧ perm o = 2 * evenHalf n - 1 ∧ (1 + o) / 2 = n)

/-- The bisections A245608 and A245708 agree at every term of A245709. -/
theorem main : ∀ n, IsCommonFixed n → evenHalf n = oddHalf n := by
  sorry

end OMA.S_oeis_a245709
