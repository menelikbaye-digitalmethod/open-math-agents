import Mathlib

/-!
# A349179: records for the number of divisor subsets with integral
harmonic mean

Source: https://oeis.org/A349179
Credit: @gaudinfrederic

Definition (OEIS): numbers with a record number of nonempty subsets of
divisors whose harmonic mean is an integer (the count is A339665).

Conjecture (verbatim in the comments of A349179, Chai Wah Wu):
`a(n) = A002182(n - 2)` for `n ≥ 9`, where A002182 is the highly
composite numbers (record-setters of the divisor-count function).

## Encoding

* `hm k` is A339665: the number of nonempty subsets `s` of
  `k.divisors` with integral harmonic mean, i.e. some `z : ℕ` with
  `|s| = z * ∑_{d ∈ s} d⁻¹` over `ℚ`.
* `rec_ k` says `hm` attains a strict record at `k ≥ 1`; `hcn k` is
  the A002182 predicate.
* The verbatim `a(n) = A002182(n - 2)` for `n ≥ 9` pins the whole
  increasing enumeration: the record-setters below `36` are exactly
  `a(1), …, a(8) = 1, 2, 4, 6, 12, 18, 24, 30` (so `a(9) = 36 =
  A002182(7)`), and above `36` the record-setters and the highly
  composite numbers coincide — both clauses together are equivalent
  to `a(n) = A002182(n - 2)` for all `n ≥ 9` (a set of naturals has a
  unique increasing enumeration).
-/

namespace OMA.S_oeis_a349179

/-- A339665: the number of nonempty subsets of the divisors of `k`
whose harmonic mean is an integer. -/
noncomputable def hm (k : ℕ) : ℕ :=
  Set.ncard {s : Finset ℕ | s ⊆ k.divisors ∧ s.Nonempty ∧
    ∃ z : ℕ, 0 < z ∧ (s.card : ℚ) = (z : ℚ) * ∑ d ∈ s, (d : ℚ)⁻¹}

/-- `k` is a record-setter of `hm` among positive integers. -/
def rec_ (k : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m < k → hm m < hm k

/-- The highly composite numbers predicate (A002182): the divisor
count attains a strict record at `k`. -/
def hcn (k : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m < k → m.divisors.card < k.divisors.card

/-- The conjecture of A349179: `a(n) = A002182(n - 2)` for `n ≥ 9`,
encoded as the exact record-set list below `36` together with the
coincidence of record-setters and highly composite numbers above
`36`. -/
theorem main :
    {k : ℕ | rec_ k ∧ k < 36} = {1, 2, 4, 6, 12, 18, 24, 30} ∧
      {k : ℕ | 36 ≤ k ∧ rec_ k} = {k : ℕ | 36 ≤ k ∧ hcn k} := by
  sorry

end OMA.S_oeis_a349179
