import OMAStatements.S_oeis_a232398

/-!
# Reduction of OEIS A232398 (every n > 3 is p + (2^k - k) + (2^m - m) with p prime and 0 < k <= m)

`OMA.S_oeis_a232398.main` states the conjecture of the source. We split the range:

* `H1`: for 3 < n ≤ 50000, n = p + (2^k - k) + (2^m - m) with p prime and 0 < k ≤ m. This is a finite
  computation; the step proof checks it in the Lean kernel (one witness pair per n, tested against a
  bitset prime sieve).
* `H2`: the same for every n > 50000. This is the open part of the conjecture; the entry gives no
  proof, only data.
-/

namespace OMA.R_oeis_a232398_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 50000 → ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ n = p + (2 ^ k - k) + (2 ^ m - m)

/-- The open tail. -/
def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ n = p + (2 ^ k - k) + (2 ^ m - m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232398.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 50000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a232398_R1
