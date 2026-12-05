import OMAReductions.R_mo_65487_R1
import Mathlib

/-!
The parity of the divisor sum.  For an odd prime `p`, `σ(p^k) = 1 + p + ⋯ + p^k` is a sum of
`k + 1` odd numbers, so it is odd exactly when `k` is even.  By multiplicativity, for odd `N`
the divisor sum `σ(N)` is odd only when `N` is a square.  An odd `z` with `σ(2z - 1) = 3z`
has `σ(2z - 1)` odd, so `2z - 1` is a square.
-/

namespace MO65487H1

open ArithmeticFunction

theorem geom_parity (p : ℕ) (hp : Odd p) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), p ^ i) % 2 = (k + 1) % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    obtain ⟨t, ht⟩ := hp.pow (n := k + 1)
    rw [ht]
    omega

theorem isSquare_of_odd_sigma : ∀ N : ℕ, Odd N → Odd (sigma 1 N) → IsSquare N := by
  intro N
  induction N using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hN hs
    have hpodd : Odd p := (Nat.odd_pow_iff (by omega)).mp hN
    rw [sigma_one_apply_prime_pow hp] at hs
    have hpar := geom_parity p hpodd k
    obtain ⟨t, ht⟩ := hs
    have hk2 : k % 2 = 0 := by omega
    refine ⟨p ^ (k / 2), ?_⟩
    rw [← pow_add]
    congr 1
    omega
  | zero => intro h; exact absurd h (by decide)
  | one => intro _ _; exact ⟨1, rfl⟩
  | coprime a b ha hb hab iha ihb =>
    intro hN hs
    rw [isMultiplicative_sigma.map_mul_of_coprime hab] at hs
    obtain ⟨hsa, hsb⟩ := Nat.odd_mul.mp hs
    obtain ⟨hNa, hNb⟩ := Nat.odd_mul.mp hN
    exact (iha hNa hsa).mul (ihb hNb hsb)

end MO65487H1

theorem OMA.solution : OMA.R_mo_65487_R1.H1 := by
  intro z hz hzodd hsig
  have hN : Odd (2 * z - 1) := ⟨z - 1, by omega⟩
  have hs : Odd (ArithmeticFunction.sigma 1 (2 * z - 1)) := by
    rw [hsig]; exact Nat.odd_mul.mpr ⟨by decide, hzodd⟩
  obtain ⟨r, hr⟩ := MO65487H1.isSquare_of_odd_sigma _ hN hs
  exact ⟨r, by rw [hr]; ring⟩
