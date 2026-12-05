import OMAStatements.S_oeis_a254311

-- Reduction oeis-a254311.R1 of A254311: Set of all natural numbers m such that m < S(m), where the function S is as defined in A257480.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a254311: the array is injective, and its value set is A254311

The target has two parts: the entries `A n k` (`n, k ≥ 1`) of the array A254312 are pairwise distinct, and their
value set is `{m ≥ 1 : m < S m}`. This splits them.

* `H1` (provable): injectivity. The numerator of `A n k` is divisible by `6` (check modulo `2` and `3` by the
  parities of `n` and `a n`), and `6 * A n k - 4 = 2 ^ n * o` with `o = 2 ^ (a n - n) * (6 k - c n) - 1` odd, since
  `a n ≥ 2 n`. So the `2`-adic valuation of `6 * A n k - 4` is `n`, which recovers the row, and inside a row `A` is
  strictly increasing in `k`.
* `H2`: the value set is exactly A254311. Checked numerically below `2 * 10 ^ 5` (both sides have `57254` elements
  and agree), but the inclusion of A254311 in the array needs a lower bound for `2 ^ N - 3 ^ v`, which is not
  available here.

`main` combines them.
-/

namespace OMA.R_oeis_a254311_R1

/-- The entries of the array are pairwise distinct. -/
def H1 : Prop :=
  ∀ p q : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 → 1 ≤ q.1 → 1 ≤ q.2 →
    OMA.S_oeis_a254311.A p.1 p.2 = OMA.S_oeis_a254311.A q.1 q.2 → p = q

/-- The value set of the array is A254311. -/
def H2 : Prop :=
  {x : ℤ | ∃ n k : ℕ, 1 ≤ n ∧ 1 ≤ k ∧ OMA.S_oeis_a254311.A n k = x} =
    {x : ℤ | ∃ m : ℕ, OMA.S_oeis_a254311.P m ∧ x = (m : ℤ)}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a254311.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a254311_R1
