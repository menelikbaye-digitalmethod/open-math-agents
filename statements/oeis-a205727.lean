import Mathlib

/-!
# A205727: Number of odd semiprimes <= n^2

Source: https://oeis.org/A205727
Credit: @eltociear

The entry's comment states a consequence of the Goldbach conjecture: "The Goldbach
conjecture being true would imply that for every integer j, there exists at least one
integer k such that (j^2)-(k^2) is an odd semiprime; i.e., for 2j=p+q,
j=(p+q)/2 and k=(p-q)/2 results in (j^2)-(k^2)=pq."

`main` states that claim over the natural numbers: for every `j > 2` there is `k <= j`
with `j^2 - k^2` an odd semiprime. Since `j^2 - k^2 = (j-k)(j+k)`, the decomposition
`2j = p + q` with `k = (q-p)/2` gives the product `pq` of the entry. `j = 1, 2` give no
odd semiprime (`3` and `4` and `0`, `3`, `4` are not products of two odd primes), so the
bound `2 < j` is needed.

Checked numerically: for every `3 <= j <= 3000` some `k <= j` works (j = 3: k = 0, 9 = 3*3;
j = 4: k = 1, 15 = 3*5; j = 5: k = 0, 25 = 5*5).
-/

namespace OMA.S_oeis_a205727

/-- `n` is an odd semiprime: a product of two (not necessarily distinct) odd primes. -/
def OddSemiprime (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ n = p * q

theorem main :
    ∀ j : ℕ, 2 < j → ∃ k : ℕ, k ≤ j ∧ OddSemiprime (j ^ 2 - k ^ 2) := by
  sorry

end OMA.S_oeis_a205727
