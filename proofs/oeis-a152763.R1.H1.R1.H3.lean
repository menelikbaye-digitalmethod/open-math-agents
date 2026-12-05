import OMAReductions.R_oeis_a152763_R1_H1_R1

/-!
An odd divisor count forces a positive natural number to be a square.
The multiplier is 5 modulo 8 for k ≥ 3, so its divisor count cannot equal
an odd k.
-/

open Finset

theorem square_of_odd_divisor_count {m : ℕ} (hm : m ≠ 0)
    (h : Odd m.divisors.card) : IsSquare m := by
  rw [Nat.card_divisors hm] at h
  have he (p : ℕ) (hp : p ∈ m.primeFactors) : Even (m.factorization p) := by
    by_contra hn
    have ho := Nat.not_even_iff_odd.mp hn
    have ht : 2 ∣ m.factorization p + 1 := (ho.add_odd odd_one).two_dvd
    have hpprod := Finset.dvd_prod_of_mem (fun p => m.factorization p + 1) hp
    exact (Nat.not_even_iff_odd.mpr h) ((even_iff_two_dvd).mpr (ht.trans hpprod))
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := Nat.prod_primeFactors_pow_factorization hm
    _ = _ := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_add]
      congr 1
      obtain ⟨r, hr⟩ := he p hp
      omega

theorem divisor_count_ne_odd_index {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) :
    (2 ^ (k + 1) - 3).divisors.card ≠ k := by
  intro h
  have he : (2 : ℕ) ^ (k + 1) = 8 * 2 ^ (k - 2) := by
    conv_lhs => rw [show k + 1 = 3 + (k - 2) by omega, pow_add]
    norm_num
  have hp : 0 < (2 : ℕ) ^ (k - 2) := by positivity
  obtain ⟨x, hx⟩ := square_of_odd_divisor_count (by omega) (h ▸ ho)
  have hn : (x * x) % 8 ≠ 5 := by
    rw [Nat.mul_mod]
    have hx8 := Nat.mod_lt x (by decide : 0 < 8)
    interval_cases x % 8 <;> decide
  exact hn (by omega)

theorem OMA.solution : OMA.R_oeis_a152763_R1_H1_R1.H3 := by
  intro k hk ho
  exact divisor_count_ne_odd_index hk ho
