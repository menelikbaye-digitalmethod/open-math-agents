import OMAStatements.S_oeis_a111213

/-!
# Reduction oeis-a111213.R1 of A111213

The terms of A111213 are `2 * ⌊√p⌋ + 1` over primes `p`, i.e. they are the odd primes `q = 2k+1`
for which the interval `(k², (k+1)²)` contains a prime `p` (then `⌊√p⌋ = k`).

We split the two ingredients of the infinitude into separate steps:

* `H1`: infinitely many even `k` have `2k+1` prime. This is exactly Dirichlet's theorem for
  the residue class `1 mod 4` (a prime `q = 4m+1` gives the even `k = 2m`), a standard named
  result; it supplies arbitrarily large indices `k`.
* `H2`: the set of `k` whose interval `(k², (k+1)²)` contains no prime is finite, i.e. Legendre's
  conjecture holds eventually.

The proof of `main` removes the finite exceptional set from the infinite set of `H1` and reads off
a prime `p` in the interval; `⌊√p⌋ = k` makes `2⌊√p⌋+1 = 2k+1` prime, and `p > k² ≥ k` is
arbitrarily large.

Credit: @hafidh561
-/

namespace OMA.R_oeis_a111213_R1

/-- Infinitely many even `k` with `2k+1` prime (primes `≡ 1 (mod 4)`). -/
def H1 : Prop := {k : ℕ | Even k ∧ Nat.Prime (2 * k + 1)}.Infinite

/-- Only finitely many `k` have no prime strictly between `k²` and `(k+1)²` (eventual Legendre). -/
def H2 : Prop :=
  {k : ℕ | ∀ p : ℕ, k ^ 2 < p → p < (k + 1) ^ 2 → ¬ Nat.Prime p}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a111213.main := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro B
  have hinf : ({k : ℕ | Even k ∧ Nat.Prime (2 * k + 1)} \
      {k : ℕ | ∀ p : ℕ, k ^ 2 < p → p < (k + 1) ^ 2 → ¬ Nat.Prime p}).Infinite :=
    h1.sdiff h2
  obtain ⟨k, hk, hBk⟩ := Set.infinite_iff_exists_gt.mp hinf B
  obtain ⟨hks, hkE⟩ := hk
  obtain ⟨hkeven, hkprime⟩ := hks
  have hnotE : ¬ (∀ p : ℕ, k ^ 2 < p → p < (k + 1) ^ 2 → ¬ Nat.Prime p) := hkE
  push_neg at hnotE
  obtain ⟨p, hlo, hhi, hpprime⟩ := hnotE
  have hsqrt : k = Nat.sqrt p := by
    rw [Nat.eq_sqrt']
    exact ⟨le_of_lt hlo, hhi⟩
  refine ⟨p, ⟨hpprime, ?_⟩, ?_⟩
  · rw [← hsqrt]
    exact hkprime
  · have hk1 : 1 ≤ k := by omega
    nlinarith [hlo, Nat.le_mul_self k, hBk]

end OMA.R_oeis_a111213_R1
