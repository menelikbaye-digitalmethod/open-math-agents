import Mathlib

/-!
# OEIS A391939: composite k with arithmetic derivative at most the primorial base exp-function

Source: https://oeis.org/A391939
Credit: Sudharsan Rajendiran

A391939 lists the composite numbers k such that A003415(k) <= A276086(k), where A003415 is the
arithmetic derivative and A276086 is the primorial base exp-function. Antti Karttunen (Jan 15 2026)
remarks that, reflecting the comments in A373848, the sequence should contain only finitely many
terms k with A276150(k) = c, for any c >= 1, where A276150(k) is the sum of the digits of k in
the primorial base. We state this finiteness claim.

Conventions: the arithmetic derivative is `ad n = ∑ p ∈ n.primeFactors, n.factorization p * (n / p)`
(so `ad 0 = ad 1 = 0`, as in A003415). Primorial base digits are produced by repeatedly taking
`n % p` for the successive primes `p = 2, 3, 5, ...` (`Nat.nth Nat.Prime i`) and replacing `n` by
`n / p`. A276086 multiplies `p ^ (that digit)`, A276150 adds the digits. The helpers carry a fuel
argument; fuel `n` suffices because `n` at least halves at every step. Composite means
`1 < k` and `k` not prime.
-/

namespace OMA.S_oeis_a391939

/-- A003415: the arithmetic derivative of `n` (with `ad 0 = 0`). -/
def ad (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- Primorial base exp-function helper: product of `q_j ^ d_j` over the primorial base digits
`d_j` of `n` with respect to the primes `q_j = Nat.nth Nat.Prime j`, `j ≥ i`. -/
noncomputable def pe : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f + 1, i, n =>
    if n = 0 then 1
    else Nat.nth Nat.Prime i ^ (n % Nat.nth Nat.Prime i) * pe f (i + 1) (n / Nat.nth Nat.Prime i)

/-- A276086: the primorial base exp-function. -/
noncomputable def A276086 (n : ℕ) : ℕ := pe n 0 n

/-- Primorial base digit sum helper: sum of the digits `d_j` of `n` with respect to the primes
`q_j = Nat.nth Nat.Prime j`, `j ≥ i`. -/
noncomputable def ps : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, i, n =>
    if n = 0 then 0
    else n % Nat.nth Nat.Prime i + ps f (i + 1) (n / Nat.nth Nat.Prime i)

/-- A276150: the sum of the digits of `n` in the primorial base. -/
noncomputable def A276150 (n : ℕ) : ℕ := ps n 0 n

/-- `k` is a term of A391939: composite with `A003415(k) ≤ A276086(k)`. -/
def IsTerm (k : ℕ) : Prop := 1 < k ∧ ¬ k.Prime ∧ ad k ≤ A276086 k

theorem main : ∀ c : ℕ, 1 ≤ c → Set.Finite {k : ℕ | IsTerm k ∧ A276150 k = c} := by
  sorry

end OMA.S_oeis_a391939
