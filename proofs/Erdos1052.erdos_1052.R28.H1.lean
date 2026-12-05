import OMAReductions.R_Erdos1052_erdos_1052_R28
import Mathlib

-- Step Erdos1052.erdos_1052.R28.H1: the modulo-3 law for numbers with prod (1 + p ^ v_p(n)) = 2 n
-- prime to 3, and the forced prime p = 7 (mod 12) with odd exponent.
-- Credit: @faddat

/-!
Every `q = p ^ v_p(n)` divides `n` and every `1 + q` divides `2 n`, so neither is divisible by 3:
`q = 1` and `1 + q = 2 (mod 3)`. Hence `n = 1`, `2 ^ ω(n) = 2 n = 2 (mod 3)`, `ω(n)` is odd and
`v_2(n)` is even. If no odd prime factor had `q = 3 (mod 4)`, the 2-adic valuation of
`(1 + 2 ^ a) ∏_{p odd} (1 + q) = 2 n` would give `ω(n) - 1 = a + 1`, an even number equal to an
odd one. A `q = 3 (mod 4)` forces an odd exponent, `p = 3 (mod 4)` and (from `q = 1 (mod 3)`)
`p = 1 (mod 3)`.
-/

namespace OMA.E1052R28H1

theorem oddpow (p j m : ℕ) (hm : 2 ≤ m) (h : p ^ 2 % m = 1) : p ^ (2 * j + 1) % m = p % m := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h, one_pow,
    Nat.one_mod_eq_one.mpr (by omega), one_mul, Nat.mod_mod]

theorem evenpow (p j m : ℕ) (h : p ^ 2 % m = 1) : p ^ (2 * j) % m = 1 % m := by
  rw [pow_mul, Nat.pow_mod, h, one_pow]

theorem sq_mod4 (p : ℕ) (hp : p % 2 = 1) : p ^ 2 % 4 = 1 := by
  have : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rw [Nat.pow_mod]
  rcases this with h | h <;> rw [h] <;> norm_num

theorem sq_mod3 (p : ℕ) (hp : p % 3 ≠ 0) : p ^ 2 % 3 = 1 := by
  have : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rw [Nat.pow_mod]
  rcases this with h | h <;> rw [h] <;> norm_num

theorem v2_of_mod4 (x : ℕ) (hx : x % 4 = 2) : x.factorization 2 = 1 := by
  have hx' : x = 2 * (x / 2) := by omega
  rw [hx', Nat.factorization_mul two_ne_zero (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by omega)]

end OMA.E1052R28H1

open OMA.E1052R28H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R28.H1 := by
  intro n hn ha hprod hsig h3
  set a := n.factorization 2 with hadef
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hqdvd : ∀ p ∈ n.primeFactors, p ^ n.factorization p ∣ n := fun p _ => Nat.ordProj_dvd n p
  have h1dvd : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ∣ 2 * n := by
    intro p hp; rw [← hsig]; exact Finset.dvd_prod_of_mem _ hp
  have hq3 : ∀ p ∈ n.primeFactors, (p ^ n.factorization p) % 3 = 1 := by
    intro p hp
    have e1 : ¬ 3 ∣ p ^ n.factorization p := fun h => h3 (h.trans (hqdvd p hp))
    have e2 : ¬ 3 ∣ 1 + p ^ n.factorization p := by
      intro h
      have := h.trans (h1dvd p hp)
      omega
    omega
  have hn3 : n % 3 = 1 := by
    rw [← hprod, Finset.prod_nat_mod, Finset.prod_congr rfl hq3, Finset.prod_const_one]
    norm_num
  have hw3 : 2 ^ n.primeFactors.card % 3 = 2 := by
    have e : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) % 3 = 2 := by
      rw [hsig, Nat.mul_mod, hn3]
    rw [Finset.prod_nat_mod, Finset.prod_congr rfl (fun p hp => by
      rw [Nat.add_mod, hq3 p hp] : ∀ p ∈ n.primeFactors, (1 + p ^ n.factorization p) % 3 = 2),
      Finset.prod_const] at e
    exact e
  have hodd : Odd n.primeFactors.card := by
    rcases Nat.even_or_odd n.primeFactors.card with ⟨j, hj⟩ | h
    · exfalso
      rw [hj, ← two_mul, evenpow 2 j 3 (by norm_num)] at hw3
      norm_num at hw3
    · exact h
  have hev : Even a := by
    have := hq3 2 h2mem
    rw [← hadef] at this
    rcases Nat.even_or_odd a with h | ⟨j, hj⟩
    · exact h
    · exfalso
      rw [hj, oddpow 2 j 3 (by norm_num) (by norm_num)] at this
      norm_num at this
  have hcardO : (n.primeFactors.erase 2).card + 1 = n.primeFactors.card :=
    Finset.card_erase_add_one h2mem
  have hevO : Even (n.primeFactors.erase 2).card := by
    obtain ⟨j, hj⟩ := hodd
    exact ⟨j, by omega⟩
  refine ⟨hev, fun p hp => ⟨hq3 p hp, by rw [Nat.add_mod, hq3 p hp]⟩, hn3, hw3, hodd, hevO, ?_⟩
  -- the forced prime
  have hpodd : ∀ p ∈ n.primeFactors.erase 2, p % 2 = 1 := by
    intro p hp
    have hp' := Finset.mem_of_mem_erase hp
    have hne := Finset.ne_of_mem_erase hp
    have := (Nat.prime_of_mem_primeFactors hp').eq_one_or_self_of_dvd 2
    rcases Nat.even_or_odd p with ⟨j, hj⟩ | ⟨j, hj⟩
    · exfalso
      have h2 := this ⟨j, by omega⟩
      omega
    · omega
  have hp3 : ∀ p ∈ n.primeFactors.erase 2, p % 3 ≠ 0 := by
    intro p hp h
    have hp' := Finset.mem_of_mem_erase hp
    exact h3 ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors hp'))
  by_contra hno
  push_neg at hno
  have hq4 : ∀ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) % 4 = 2 := by
    intro p hp
    have hsq4 := sq_mod4 p (hpodd p hp)
    rcases Nat.even_or_odd (n.factorization p) with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [hj, ← two_mul, Nat.add_mod, evenpow p j 4 hsq4]
    · have hq3' := hq3 p (Finset.mem_of_mem_erase hp)
      rw [hj, oddpow p j 3 (by norm_num) (sq_mod3 p (hp3 p hp))] at hq3'
      have h7 : p % 12 ≠ 7 := fun h => hno p hp h ⟨j, hj⟩
      rw [hj, Nat.add_mod, oddpow p j 4 (by norm_num) hsq4]
      have := hpodd p hp
      omega
  have hsplit : (1 + 2 ^ a) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      2 * n := by
    rw [← hsig, ← Finset.mul_prod_erase _ _ h2mem]
  have hv := congrArg (fun x => x.factorization 2) hsplit
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun p _ => by omega),
    Nat.factorization_mul two_ne_zero hn.ne', Finsupp.add_apply, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_prod fun p _ => by omega,
    Finsupp.coe_finset_sum, Finset.sum_apply, Finset.sum_congr rfl fun p hp => v2_of_mod4 _ (hq4 p hp),
    Finset.sum_const, smul_eq_mul, mul_one] at hv
  have hodd2 : (1 + 2 ^ a).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [hb, pow_succ]
    omega
  rw [hodd2, ← hadef] at hv
  obtain ⟨j, hj⟩ := hev
  obtain ⟨i, hi⟩ := hevO
  omega
