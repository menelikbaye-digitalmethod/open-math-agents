import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R1.H2

1. Taking odd parts in the balance equation gives `(∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q`.
2. Any prime `r ∈ S` divides the LHS `((2 ^ a + 1) * σ*(c)) * ∏ (1 + p)`, yielding the trichotomy.

Credit: @DPS0340
-/

namespace ProofR2H2R3H2R2H1R1H2

private lemma sigma_two_pow {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

theorem h2 : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1.H2 := by
  intro c a hc ha5 S
  dsimp only
  intro hpS hbal
  have hodd_div : (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q := by
    have hd := Finset.prod_dvd_prod_of_dvd (s := S) (fun q : ℕ => ordCompl[2] (1 + q))
      (fun q => 1 + q) (fun q _ => Nat.ordCompl_dvd (1 + q) 2)
    have hm := hd.trans (dvd_mul_left (∏ q ∈ S, (1 + q))
      (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
    rw [hbal, show 2 * (2 ^ a * c) * (∏ q ∈ S, q) = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) by
      rw [pow_succ]; ring] at hm
    have hcop : (∏ q ∈ S, ordCompl[2] (1 + q)).Coprime 2 :=
      Nat.coprime_prod_left_iff.mpr fun q _ =>
        (Nat.prime_two.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + q ≠ 0))).symm
    exact (hcop.pow_right (a + 1)).dvd_of_dvd_mul_left hm
  refine ⟨hodd_div, fun r hr => ?_⟩
  have hdiv := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hr) (2 * (2 ^ a * c))
  change r ∣ 2 * (2 ^ a * c) * (∏ p ∈ S, p) at hdiv
  rw [← hbal, sigma_two_pow (by omega : 0 < a) hc] at hdiv
  have hprime := (hpS r hr).1
  rcases hprime.dvd_mul.mp hdiv with h | h
  · exact (hprime.dvd_mul.mp h).elim Or.inl (fun h => Or.inr (Or.inl h))
  obtain ⟨p, hps, hd⟩ := (hprime.prime.dvd_finsetProd_iff _).mp h
  refine Or.inr (Or.inr ⟨p, hps, ?_, hd⟩)
  have hn (x) (hx : x ∈ S) : x ≠ 2 := by
    rintro rfl
    exact (hpS 2 hx).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have ⟨i, hi⟩ := hprime.odd_of_ne_two (hn r hr)
  have ⟨j, hj⟩ := (hpS p hps).1.odd_of_ne_two (hn p hps)
  have hl := Nat.le_of_dvd (by omega : 0 < 1 + p) hd
  have hne : r ≠ p := by
    rintro rfl
    exact hprime.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl r)).mpr hd)
  omega

end ProofR2H2R3H2R2H1R1H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1.H2 :=
  ProofR2H2R3H2R2H1R1H2.h2
