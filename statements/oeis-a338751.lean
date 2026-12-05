import Mathlib

/-!
# A338751: Primes p such that (p*s) mod q and (p*s) mod r are a pair of twin primes, where q,r,s are the next primes after p.

Source: https://oeis.org/A338751
Credit: @Aryan-Poonacha

The comment of the entry (J. M. Bergot and Robert Israel, Nov 06 2020), in full:
Let g1 = q-p, g2 = r-q, g3 = s-r be the gaps between the consecutive primes p,q,r,s.
Then p*s = (q-g1)*(q+g2+g3) == -g1*(g2+g3) (mod q) and similarly p*s == -(g1+g2)*g3 (mod r).
According to Cramer's conjecture, g1*(g2+g3) < q and (g1+g2)*g3 < r for all but finitely many p:
the only exception in this sequence appears to be p=3. When g1*(g2+g3) < q and (g1+g2)*g3 < r
we have ((p*s) mod r) - ((p*s) mod q) = (r - (g1+g2)*g3) - (q - g1*(g2+g3)) = g2*(g1-g3+1).
This is 2 (allowing the possibility of twin primes) if g2 = 2 and g3 = g1.

`main` states every mathematical claim of this comment:
1. for all consecutive primes `p < q < r < s`, the identity and the two congruences;
2. Cramér's conjecture implies that the two inequalities fail for only finitely many primes `p`;
3. for all consecutive primes `p < q < r < s` satisfying the two inequalities, the chain of equalities
   for the difference of the residues, and the value 2 when `g2 = 2` and `g3 = g1`.

Formalization notes:
* Consecutive primes are indexed with `Nat.nth Nat.Prime`, starting from `Nat.nth Nat.Prime 0 = 2`.
* The gaps, the congruences and the residues are taken in `ℤ`, so that `-g1*(g2+g3)` makes sense.
  All moduli are positive primes, so `%` is the usual least nonnegative residue.
* Cramér's conjecture is taken in its standard form `p_(n+1) - p_n = O((log p_n)^2)` (Cramér, 1936),
  and the phrase According to Cramer's conjecture is read as: Cramér's conjecture implies the claim.
* Not formalized: the remark that the only exception in the sequence appears to be `p = 3`, which the
  entry states as an empirical observation.
-/

namespace OMA.S_oeis_a338751

/-- `p < q < r < s` are four consecutive primes. -/
def ConsecutivePrimes (p q r s : ℕ) : Prop :=
  ∃ n : ℕ, p = Nat.nth Nat.Prime n ∧ q = Nat.nth Nat.Prime (n + 1) ∧
    r = Nat.nth Nat.Prime (n + 2) ∧ s = Nat.nth Nat.Prime (n + 3)

/-- Cramér's conjecture: `p_(n+1) - p_n = O((log p_n)^2)`, where `p_n` is the `n`-th prime. -/
def CramerConjecture : Prop :=
  (fun n : ℕ => ((Nat.nth Nat.Prime (n + 1) : ℝ) - Nat.nth Nat.Prime n)) =O[Filter.atTop]
    fun n : ℕ => Real.log (Nat.nth Nat.Prime n) ^ 2

theorem main :
    (∀ p q r s : ℕ, ConsecutivePrimes p q r s →
      let g1 : ℤ := q - p
      let g2 : ℤ := r - q
      let g3 : ℤ := s - r
      (p : ℤ) * s = (q - g1) * (q + g2 + g3) ∧
      (p : ℤ) * s ≡ -(g1 * (g2 + g3)) [ZMOD q] ∧
      (p : ℤ) * s ≡ -((g1 + g2) * g3) [ZMOD r]) ∧
    (CramerConjecture →
      {p : ℕ | ∃ q r s : ℕ, ConsecutivePrimes p q r s ∧
        let g1 : ℤ := q - p
        let g2 : ℤ := r - q
        let g3 : ℤ := s - r
        ¬ (g1 * (g2 + g3) < q ∧ (g1 + g2) * g3 < r)}.Finite) ∧
    (∀ p q r s : ℕ, ConsecutivePrimes p q r s →
      let g1 : ℤ := q - p
      let g2 : ℤ := r - q
      let g3 : ℤ := s - r
      g1 * (g2 + g3) < q → (g1 + g2) * g3 < r →
        (p : ℤ) * s % r - (p : ℤ) * s % q = (r - (g1 + g2) * g3) - (q - g1 * (g2 + g3)) ∧
        (r - (g1 + g2) * g3) - (q - g1 * (g2 + g3)) = g2 * (g1 - g3 + 1) ∧
        (g2 = 2 → g3 = g1 → (p : ℤ) * s % r - (p : ℤ) * s % q = 2)) := by
  sorry

end OMA.S_oeis_a338751
