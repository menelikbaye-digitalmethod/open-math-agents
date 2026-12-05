import OMAReductions.R_oeis_a246907_R1_H1_R2
import Mathlib

namespace SigmaThree

open ArithmeticFunction
open scoped BigOperators

private theorem geom_factorization_three (p e : ℕ) (hp : 1 < p) :
    (∑ j ∈ Finset.range (2 * e + 1), p ^ j).factorization 3 =
      if p % 3 = 1 then (2 * e + 1).factorization 3 else 0 := by
  let n := 2 * e + 1
  have hn : n ≠ 0 := by dsimp [n]; omega
  change (∑ j ∈ Finset.range n, p ^ j).factorization 3 =
    if p % 3 = 1 then n.factorization 3 else 0
  by_cases h : p % 3 = 1
  · rw [if_pos h]
    have prime3 : Nat.Prime 3 := by decide
    let : Fact (Nat.Prime 3) := ⟨prime3⟩
    have hsub : 3 ∣ p - 1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    have hnd : ¬3 ∣ p := by
      rw [Nat.dvd_iff_mod_eq_zero, h]
      decide
    have hlt : (1 : ℕ) < p := hp
    have lift := padicValNat.pow_sub_pow (p := 3) (by decide : Odd 3) hlt hsub hnd hn
    rw [one_pow, ← geom_sum_mul_of_one_le hp.le] at lift
    rw [padicValNat.mul (geom_sum_pos (Nat.zero_le p) hn).ne'
      (Nat.sub_ne_zero_of_lt hp)] at lift
    rw [Nat.factorization_def _ prime3, Nat.factorization_def _ prime3]
    omega
  · rw [if_neg h]
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    simp only [Nat.cast_pow]
    let x : ZMod 3 := p
    change (∑ j ∈ Finset.range n, x ^ j) ≠ 0
    have hx : x = 0 ∨ x = -1 := by
      change ((p : ℕ) : ZMod 3) = 0 ∨ ((p : ℕ) : ZMod 3) = -1
      rw [← ZMod.natCast_mod p 3]
      have hr : p % 3 = 0 ∨ p % 3 = 2 := by omega
      rcases hr with hr | hr
      · left
        simp [hr]
      · right
        rw [hr]
        decide
    have hxne : x ≠ 1 := by
      rcases hx with hx | hx <;> rw [hx] <;> decide
    have hxpow : x ^ n = x := by
      rcases hx with hx | hx
      · rw [hx, zero_pow hn]
      · rw [hx]
        dsimp [n]
        rw [pow_succ, pow_mul]
        have hsq : (-1 : ZMod 3) ^ 2 = 1 := by decide
        rw [hsq, one_pow, one_mul]
    intro hz
    have hm := geom_sum_mul x n
    rw [hz, zero_mul, hxpow, eq_comm, sub_eq_zero] at hm
    exact hxne hm

theorem sigma_square_factorization_three (s : ℕ) (hs : s ≠ 0) :
    (sigma 1 (s ^ 2)).factorization 3 =
      ∑ p ∈ s.primeFactors, if p % 3 = 1 then (2 * s.factorization p + 1).factorization 3 else 0 := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hs)]
  simp only [Nat.primeFactors_pow s (by decide : (2 : ℕ) ≠ 0), Nat.factorization_pow,
    Finsupp.smul_apply, nsmul_eq_mul, mul_one]
  rw [Nat.factorization_prod_apply]
  · exact Finset.sum_congr rfl fun p hp =>
      geom_factorization_three p (s.factorization p) (Nat.prime_of_mem_primeFactors hp).one_lt
  · intro p _
    exact (geom_sum_pos (Nat.zero_le p) (Nat.succ_ne_zero _)).ne'


end SigmaThree

theorem OMA.solution : OMA.R_oeis_a246907_R1_H1_R2.H1 :=
  SigmaThree.sigma_square_factorization_three
