import OMAReductions.R_oeis_a249759_R1

namespace OMA.R_oeis_a249759_R1_H3_R1
open OMA.R_oeis_a249759_R1

/- A prime divisor count forces the even integer p-1 to be a power
of two. Applying the prime-value criterion for 2^n+1 twice leaves
only simultaneous primes F_b and F_(2^b), where F is the Fermat sequence. -/
private theorem primeTau (n : ℕ) (hn : n ≠ 0) (he : 2 ∣ n)
    (h : n.divisors.card.Prime) : ∃ e : ℕ, n = 2^e := by
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he,hn⟩
  rw [Nat.card_divisors hn, ← Finset.mul_prod_erase _ _ two] at h
  have pos := Nat.prime_two.factorization_pos_of_dvd hn he
  have rest : (∏ x ∈ n.primeFactors.erase 2, (n.factorization x+1)) = 1 := by
    rcases Nat.prime_mul_iff.mp h with ⟨_,hr⟩ | ⟨_,hr⟩
    · exact hr
    · omega
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn ?_⟩
  intro d hd hdn
  by_contra ne
  have mem := Finset.mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨hd,hdn,hn⟩⟩
  have dv := Finset.dvd_prod_of_mem (fun x => n.factorization x+1) mem
  rw [rest] at dv
  have le := Nat.le_of_dvd one_pos dv
  have posd := hd.factorization_pos_of_dvd hn hdn
  change n.factorization d + 1 ≤ 1 at le
  omega

private theorem composite5 : ¬ (Nat.fermatNumber 5).Prime :=
  Nat.not_prime_of_dvd_of_lt (m := 641) (by decide +kernel) (by decide) (by decide +kernel)

private theorem composite6 : ¬ (Nat.fermatNumber 6).Prime :=
  Nat.not_prime_of_dvd_of_lt (m := 274177) (by decide +kernel) (by decide) (by decide +kernel)

private theorem composite7 : ¬ (Nat.fermatNumber 7).Prime :=
  Nat.not_prime_of_dvd_of_lt (m := 59649589127497217) (by decide +kernel) (by decide) (by decide +kernel)

private theorem composite8 : ¬ (Nat.fermatNumber 8).Prime :=
  Nat.not_prime_of_dvd_of_lt (m := 1238926361552897) (by decide +kernel) (by decide) (by decide +kernel)

private theorem composite9 : ¬ (Nat.fermatNumber 9).Prime :=
  Nat.not_prime_of_dvd_of_lt (m := 2424833) (by decide +kernel) (by decide) (by decide +kernel)

private theorem composite10 : ¬ (Nat.fermatNumber 10).Prime :=
  Nat.not_prime_of_dvd_of_lt (m := 45592577) (by decide +kernel) (by decide) (by decide +kernel)

private theorem composite11 : ¬ (Nat.fermatNumber 11).Prime :=
  Nat.not_prime_of_dvd_of_lt (m := 319489) (by decide +kernel) (by decide) (by decide +kernel)

private theorem composite12 : ¬ (Nat.fermatNumber 12).Prime :=
  Nat.not_prime_of_dvd_of_lt (m := 114689) (by decide +kernel) (by decide) (by decide +kernel)

private theorem composite16 : ¬ (Nat.fermatNumber 16).Prime :=
  Nat.not_prime_of_dvd_of_lt (m := 825753601) (by decide +kernel) (by decide) (by decide +kernel)

/-- Lucas–Lehmer for a surviving even Fermat index. -/
def H1 : Prop := ∀ b : ℕ, 13 ≤ b → b % 2 = 0 →
    (Nat.fermatNumber b).Prime → (Nat.fermatNumber (2^b)).Prime →
    LucasLehmerTest (Nat.fermatNumber b)

/-- Lucas–Lehmer for a surviving odd Fermat index. -/
def H2 : Prop := ∀ b : ℕ, 13 ≤ b → b % 2 = 1 →
    (Nat.fermatNumber b).Prime → (Nat.fermatNumber (2^b)).Prime →
    LucasLehmerTest (Nat.fermatNumber b)

theorem main : H1 → H2 → OMA.R_oeis_a249759_R1.H3 := by
  intro evenCase oddCase
  have nested (b : ℕ) (hF : (Nat.fermatNumber b).Prime)
      (hG : (Nat.fermatNumber (2^b)).Prime) : (mersenne (Nat.fermatNumber b)).Prime := by
    by_cases small : b ≤ 12
    · interval_cases b
      · norm_num [Nat.fermatNumber,mersenne]
      · norm_num [Nat.fermatNumber,mersenne]
      · norm_num [Nat.fermatNumber,mersenne]
      · exact (composite8 hG).elim
      · exact (composite16 hG).elim
      · exact (composite5 hF).elim
      · exact (composite6 hF).elim
      · exact (composite7 hF).elim
      · exact (composite8 hF).elim
      · exact (composite9 hF).elim
      · exact (composite10 hF).elim
      · exact (composite11 hF).elim
      · exact (composite12 hF).elim
    · apply lucas_lehmer_sufficiency _ hF.one_lt
      by_cases par : b % 2 = 0
      · exact evenCase b (by omega) par hF hG
      · exact oddCase b (by omega) (by omega) hF hG
  intro p hp ht
  have ne : p ≠ 2 := by rintro rfl; exact Nat.not_prime_one (by simpa using ht)
  have parity := Nat.odd_iff.mp (hp.odd_of_ne_two ne)
  have big := hp.two_le
  obtain ⟨e,he⟩ := primeTau (p-1) (by omega) ⟨p/2,by omega⟩ ht
  have pform : p = 2^e+1 := by omega
  rw [he,tau2] at ht
  rw [he,sig2]
  have enz : e ≠ 0 := by rintro rfl; simp_all
  obtain ⟨k,hk⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) enz (pform ▸ hp)
  rw [hk] at ht ⊢
  by_cases kz : k = 0
  · subst k
    decide
  · obtain ⟨b,hb⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) kz ht
    rw [hb] at ht ⊢
    exact nested b ht (by
      change (2^(2^(2^b))+1).Prime
      rwa [← hb, ← hk, ← pform])

end OMA.R_oeis_a249759_R1_H3_R1
