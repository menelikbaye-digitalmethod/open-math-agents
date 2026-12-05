import Mathlib

/-!
# OEIS A224197: least base b > p_n^2 making [p_1^2, ..., p_n^2] prime

Source: https://oeis.org/A224197
Credit: Sudharsan Rajendiran

A224197(n) is the least b > p_n^2 such that [p_1^2, p_2^2, ..., p_n^2] in base b, i.e.
p_1^2 b^(n-1) + p_2^2 b^(n-2) + ... + p_n^2, is prime, where p_j is the j-th prime. Zhi-Wei Sun
conjectured (i) that for any k and distinct a_1 < ... < a_n with a_n prime there are infinitely
many b > a_n^k with [a_1^k, ..., a_n^k] in base b prime; (ii) that s_k(m,n) <= (n+1)^k (m+n+1)^k,
where s_k(m,n) is the least b > p_n^k with [p_m^k, ..., p_n^k] in base b prime; and he remarks
that it seems that s_2(m,n) < p_{n+1} p_{m+n+1}. Here a(n) = s_2(1,n). We state the cases of this
sequence (k = 2, a_j = p_j, m = 1) for every n >= 2 (the offset), as a conjunction:
* there are infinitely many b > p_n^2 with [p_1^2, ..., p_n^2] in base b prime;
* a(n) <= (n+1)^2 (n+2)^2;
* a(n) < p_{n+1} p_{n+2}.

Conventions: p_j = `Nat.nth Nat.Prime (j - 1)`; the least base is taken with `sInf`.
-/

namespace OMA.S_oeis_a224197

/-- The j-th prime p_j (1-indexed). -/
noncomputable def p (j : ℕ) : ℕ := Nat.nth Nat.Prime (j - 1)

/-- [p_1^2, ..., p_n^2] in base b. -/
noncomputable def val (n b : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 n, p j ^ 2 * b ^ (n - j)

/-- A224197(n): the least b > p_n^2 with [p_1^2, ..., p_n^2] in base b prime. -/
noncomputable def a (n : ℕ) : ℕ := sInf {b : ℕ | p n ^ 2 < b ∧ (val n b).Prime}

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      Set.Infinite {b : ℕ | p n ^ 2 < b ∧ (val n b).Prime} ∧
        a n ≤ (n + 1) ^ 2 * (n + 2) ^ 2 ∧ a n < p (n + 1) * p (n + 2) := by
  sorry

end OMA.S_oeis_a224197
