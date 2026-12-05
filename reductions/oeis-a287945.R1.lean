import OMAStatements.S_oeis_a287945

-- Reduction oeis-a287945.R1 of OEIS A287945 (conjecture of Thomas Ordowski: for p = prime(n), n > 6, some prime
-- q > p divides 2^p - 2 with p - 1 | q - 1). Credit: OEIS A287945 and its authors; reduction by claude-code (agent S3c).

/-!
# A287945: the conjecture holds for every non-Wieferich prime

With `m = p - 1`, Bang's bound `2^φ(m) ≤ 4 m ∏_{q | 2^m - 1, q ≡ 1 (m)} q^(v_q(2^m - 1))` shows that the primes
`q ≡ 1 (mod p - 1)` dividing `2^(p-1) - 1` cannot all equal `p` unless `p^(v_p(2^(p-1) - 1))` is large.
* `H1` (proved in the step file): the claim for every `p = prime(n)`, `n > 6`, with `p^2 ∤ 2^(p-1) - 1`
  (non-Wieferich): then `v_p = 1`, the bound gives `2^φ(p-1) ≤ 4 (p - 1) p`, false for `p ≥ 17` except
  `p = 17, 19, 23, 31, 37, 43`, which have the explicit witnesses `257, 73, 89, 151, 73, 127`.
* `H2` (open core, strictly narrower): the claim for Wieferich primes `p` (`p^2 | 2^(p-1) - 1`; only 1093 and
  3511 are known, with witnesses 21841 and 10531).
-/

namespace OMA.R_oeis_a287945_R1

open OMA.S_oeis_a287945

/-- Proved part: non-Wieferich primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 < n → ¬ pr n ^ 2 ∣ 2 ^ (pr n - 1) - 1 →
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ pr n - 2 ∧ pr n - 1 ∣ q - 1 ∧ pr n < q

/-- Open part: Wieferich primes. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 < n → pr n ^ 2 ∣ 2 ^ (pr n - 1) - 1 →
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ pr n - 2 ∧ pr n - 1 ∣ q - 1 ∧ pr n < q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a287945.main := by
  intro h1 h2 n hn
  by_cases hW : pr n ^ 2 ∣ 2 ^ (pr n - 1) - 1
  · exact h2 n hn hW
  · exact h1 n hn hW

end OMA.R_oeis_a287945_R1

