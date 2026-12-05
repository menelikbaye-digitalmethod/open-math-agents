import OMAStatements.S_oeis_a126016
import Mathlib

open OMA.S_oeis_a126016 in
theorem OMA.solution : type_of% @OMA.S_oeis_a126016.main := by
  intro n hn hodd p q hp hq hpq hsum
  have hs : s (p * q) = n := by
    have hco : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have h1 : ArithmeticFunction.sigma 1 (p * q) = (p + 1) * (q + 1) := by
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hco,
        ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply,
        Nat.Prime.sum_divisors hp, Nat.Prime.sum_divisors hq]
    have h2 : (p + 1) * (q + 1) = p * q + (p + q + 1) := by ring
    have hn1 : 1 ≤ n := hn.1
    unfold s
    rw [h1, h2]
    omega
  refine ⟨Nat.mul_pos hp.pos hq.pos, ?_⟩
  intro k
  cases k with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    have := hp.two_le
    have := hq.two_le
    nlinarith
  | succ k =>
    rw [Function.iterate_succ_apply, hs]
    exact hn.2 k
