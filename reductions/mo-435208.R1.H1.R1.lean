import OMAReductions.R_mo_435208_R1

-- Reduction mo-435208.R1.H1.R1 of step mo-435208.R1.H1
-- Credit: @Alewawa

namespace OMA.R_mo_435208_R1_H1_R1

/-- Only finitely many primes satisfy the base-two Fermat congruence modulo their cube. -/
def H1 : Prop :=
  {p : ℕ | p.Prime ∧ p ^ 3 ∣ 2 ^ (p - 1) - 1}.Finite

/-- Every nonsquare natural number has a prime with odd multiplicity. -/
def H2 : Prop :=
  ∀ n : ℕ, ¬ IsSquare n → ∃ p : ℕ, p.Prime ∧ Odd (n.factorization p)

private theorem exponent_dvd_prime_sub_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : p ∣ 2 ^ q - 1) : q ∣ p - 1 := by
  have hp2 := OMA.R_mo_435208_R1.ne_two_of_dvd_mersenne hq hd
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 hp2.symm
  have hF : p ∣ 2 ^ (p - 1) - 1 :=
    Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hp hcop)
  have hg := Nat.dvd_gcd hd hF
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
  rcases (Nat.dvd_prime hq).1 (Nat.gcd_dvd_left q (p - 1)) with hg1 | hgq
  · rw [hg1] at hg
    norm_num at hg
    exact (hp.ne_one hg).elim
  · exact hgq ▸ Nat.gcd_dvd_right q (p - 1)

private theorem mersenne_not_square {q : ℕ} (hq : 2 ≤ q) :
    ¬ IsSquare (2 ^ q - 1 : ℕ) := by
  have h4 : 4 ∣ (2 : ℕ) ^ q := pow_dvd_pow 2 hq
  have hpos : 1 ≤ (2 : ℕ) ^ q := Nat.one_le_two_pow
  have hmod : (2 ^ q - 1 : ℕ) % 4 = 3 := by omega
  rintro ⟨a, ha⟩
  rw [ha, Nat.mul_mod] at hmod
  have ha4 : a % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h : a % 4 <;> norm_num [h] at hmod

theorem main : H1 → H2 → OMA.R_mo_435208_R1.H1 := by
  intro hfinite hodd
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  obtain ⟨B, hB⟩ := hfinite.bddAbove
  obtain ⟨q, hq_large, hq⟩ := Nat.exists_infinite_primes (max N B + 1)
  let m : ℕ := 2 ^ q - 1
  have hm : m ≠ 0 := by
    have hpow := Nat.one_lt_two_pow hq.ne_zero
    dsimp [m]
    omega
  obtain ⟨p, hp, hoddp⟩ := hodd m (mersenne_not_square hq.two_le)
  obtain ⟨k, hk⟩ := hoddp
  have hmult : 1 ≤ m.factorization p := by omega
  have hd : p ∣ m := by
    simpa only [pow_one] using (hp.pow_dvd_iff_le_factorization hm).2 hmult
  have hqp : q ∣ p - 1 := exponent_dvd_prime_sub_one hp hq hd
  have hlt : q < p := by
    have hp_pos := hp.two_le
    have hle := Nat.le_of_dvd (show 0 < p - 1 by omega) hqp
    omega
  have hncube : ¬ p ^ 3 ∣ m := by
    intro hc
    have hpB := hB (a := p) (show p ∈ {r : ℕ | r.Prime ∧ r ^ 3 ∣ 2 ^ (r - 1) - 1} from
      ⟨hp, hc.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hqp)⟩)
    omega
  have hnsq : ¬ p ^ 2 ∣ m := by
    intro hs
    have htwo := (hp.pow_dvd_iff_le_factorization hm).1 hs
    apply hncube
    apply (hp.pow_dvd_iff_le_factorization hm).2
    omega
  have hqN := hN (a := q)
    (show q ∈ {r : ℕ | r.Prime ∧ ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ r - 1 ∧
      ¬ p ^ 2 ∣ 2 ^ r - 1} from ⟨hq, p, hp, hd, hnsq⟩)
  omega

end OMA.R_mo_435208_R1_H1_R1
