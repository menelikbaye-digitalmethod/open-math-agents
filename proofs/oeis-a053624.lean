import OMAStatements.S_oeis_a053624
import Mathlib

open OMA.S_oeis_a053624

theorem OMA.solution : type_of% @OMA.S_oeis_a053624.main := by
  intro n ⟨hodd, hrec⟩ h1 h3 h9
  have C (p e : ℕ) (hp : p.Prime) : (p ^ e).divisors.card = e + 1 := by
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hodd (by decide)
  have hn2 := Nat.odd_iff.mp hodd
  by_contra h5
  have h5' : ¬ 5 ∣ n := fun h => h5 (by omega)
  have hall : ∀ {d : ℕ}, d.Prime → d ∣ n → d = 3 := by
    intro d hd hdn
    by_contra hd3
    have := Nat.odd_iff.mp (hodd.of_dvd_nat hdn)
    have hdgt : 5 < d := by have := hd.two_le; rcases eq_or_ne d 5 with rfl | h <;> omega
    have hsplit := Nat.ordProj_mul_ordCompl_eq_self n d
    have hcop := Nat.coprime_ordCompl hd hn0
    have he := hd.factorization_pos_of_dvd hn0 hdn
    generalize n.factorization d = e at hsplit hcop he
    generalize n / d ^ e = k at hsplit hcop
    have hkn : k ∣ n := ⟨d ^ e, by rw [← hsplit, mul_comm]⟩
    have := hrec (5 ^ e * k) ((Odd.pow (by decide)).mul (hodd.of_dvd_nat hkn)) (by
      rw [← hsplit]; exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hdgt (by omega)) (by
        rcases Nat.eq_zero_or_pos k with h | h <;> simp_all))
    rw [← hsplit, Nat.Coprime.card_divisors_mul (.pow_left e ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr
      fun h => h5' (h.trans hkn))), Nat.Coprime.card_divisors_mul (.pow_left e hcop), C 5 e Nat.prime_five, C d e hd] at this
    omega
  have hpow : n = 3 ^ n.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd hn0 hall
  generalize n.primeFactorsList.length = a at hpow
  subst hpow
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 3 := ⟨a - 3, by rcases a with _ | _ | _ | a <;> simp_all⟩
  have := hrec (3 ^ (b + 1) * 5 ^ 1) ((Odd.pow (by decide)).mul (by decide)) (by have : 0 < 3 ^ b := (by positivity); ring_nf; omega)
  rw [Nat.Coprime.card_divisors_mul (Nat.Coprime.pow _ _ (by norm_num)), C 3 _ Nat.prime_three, C 5 1 Nat.prime_five,
    C 3 _ Nat.prime_three] at this
  omega
