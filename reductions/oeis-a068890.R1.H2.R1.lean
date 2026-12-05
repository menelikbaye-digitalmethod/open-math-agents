import OMAReductions.R_oeis_a068890_R1

/-!
The odd-base witness property descends under divisibility of positive exponents, using
`m^(n/d)` as a base for exponent `d`. Thus a finite set of admissible primes and one
missing power of each such prime bound every exponent by a single finite product.
At a power of two, bases divisible by five cannot give alternating digits. For odd
prime powers those bases must be 5 modulo 40: their last three digits are 125.
-/

namespace OMA.R_oeis_a068890_R1_H2_R1

open OMA.S_oeis_a068890 Finset

private theorem third_digit_parity {x : ℕ} (hx : 100 ≤ x) (h : DigitsAlternateParity x) :
    (x / 10) % 2 ≠ (x / 100) % 2 := by
  have hd : Nat.digits 10 x = [x % 10] ++ [(x / 10) % 10, (x / 100) % 10] ++
      Nat.digits 10 (x / 1000) := by
    rw [Nat.digits_def' (by norm_num) (by omega),
      Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) (by omega)]
    rw [show x / 10 / 10 = x / 100 by omega, show x / 100 / 10 = x / 1000 by omega]
    rfl
  have hd' := h [x % 10] _ _ _ hd
  rwa [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 10),
    Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 10)] at hd'

private theorem odd_square_mod_eight (a : ℕ) (ha : Odd a) : a ^ 2 % 8 = 1 := by
  rw [Nat.pow_mod]
  have hr : a % 8 < 8 := Nat.mod_lt _ (by decide)
  have hodd : (a % 8) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]
    exact Nat.odd_iff.mp ha
  have residues : ∀ z : Fin 8, z.val % 2 = 1 → z.val ^ 2 % 8 = 1 := by decide +kernel
  exact residues ⟨a % 8, hr⟩ hodd

private theorem decimal_125_of_parity (x : ℕ) (units : x % 2 = 1)
    (tens : (x / 10) % 2 = 0) (hundreds : (x / 100) % 2 = 1)
    (divisible : x % 125 = 0) : x % 1000 = 125 := by
  omega

private theorem suffix_125 {x : ℕ} (hx : 100 ≤ x) (ho : x % 2 = 1)
    (hd : 125 ∣ x) (h : DigitsAlternateParity x) : x % 1000 = 125 := by
  have h01 := OMA.R_oeis_a068890_R1.last_two_digits_alt (le_trans (by decide : 10 ≤ 100) hx) h
  have h12 := third_digit_parity hx h
  have tens : (x / 10) % 2 = 0 :=
    (Nat.mod_two_eq_zero_or_one _).resolve_right fun hten => h01 (ho.trans hten.symm)
  have hundreds : (x / 100) % 2 = 1 :=
    (Nat.mod_two_eq_zero_or_one _).resolve_left fun hhundred => h12 (tens.trans hhundred.symm)
  exact decimal_125_of_parity x ho tens hundreds (Nat.mod_eq_zero_of_dvd hd)

private theorem base_residue (m : ℕ) (h8 : m % 8 = 5) (h5 : m % 5 = 0) :
    m % 40 = 5 := by omega

private theorem five_base_constraint {m d : ℕ} (hm : 3 ≤ m) (ho : Odd m) (hd : 3 ≤ d)
    (h5 : 5 ∣ m) (h : DigitsAlternateParity (m ^ d)) : Odd d ∧ m % 40 = 5 := by
  let x := m ^ d
  have h125 : 125 ∣ x := (Nat.pow_dvd_pow 5 hd).trans (pow_dvd_pow_of_dvd h5 d)
  have hlarge : 125 ≤ x := Nat.le_of_dvd (pow_pos (by omega) _) h125
  have hxodd : x % 2 = 1 := Nat.odd_iff.mp ho.pow
  have hx1000 := suffix_125 (by omega : 100 ≤ x) hxodd h125 h
  have hx8 : m ^ d % 8 = 5 := by
    change x % 8 = 5
    rw [← Nat.mod_mod_of_dvd x (by decide : 8 ∣ 1000), hx1000]
  rcases Nat.even_or_odd d with he | hodd
  · obtain ⟨j, hj⟩ := he
    rw [hj, pow_add, ← pow_two, odd_square_mod_eight _ ho.pow] at hx8
    omega
  · obtain ⟨j, hj⟩ := hodd
    have hsquare : (m ^ 2) ^ j % 8 = 1 := by
      rw [Nat.pow_mod, odd_square_mod_eight _ ho, one_pow, Nat.one_mod 6]
    have hpow : m ^ d % 8 = m % 8 := by
      rw [hj, pow_succ, pow_mul, Nat.mul_mod, hsquare, one_mul, Nat.mod_mod]
    have hm8 : m % 8 = 5 := hpow.symm.trans hx8
    exact ⟨⟨j, hj⟩, base_residue m hm8 (Nat.mod_eq_zero_of_dvd h5)⟩

private theorem transfer_power {m n d : ℕ} (hm : 3 ≤ m) (ho : Odd m) (hn : n ≠ 0)
    (hd : d ∣ n) : ∃ b : ℕ, 3 ≤ b ∧ Odd b ∧ b ^ d = m ^ n := by
  obtain ⟨j, hj⟩ := hd
  have hj0 : j ≠ 0 := by
    intro hz
    exact hn (by simp [hj, hz])
  refine ⟨m ^ j, hm.trans (Nat.le_self_pow hj0 m), ho.pow, ?_⟩
  rw [← pow_mul, mul_comm j d, ← hj]

/-- Only finitely many prime exponents at least five admit an odd-base witness. -/
def H1 : Prop := Set.Finite {p : ℕ | p.Prime ∧ 5 ≤ p ∧
  ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧ m ^ p % 20 < 10 ∧
    (5 ∣ m → m % 40 = 5) ∧ DigitsAlternateParity (m ^ p)}

/-- Some power of two fails for all odd bases coprime to five. -/
def H2 : Prop := ∃ e : ℕ, 2 ≤ e ∧ ∀ m : ℕ, 3 ≤ m → Odd m → ¬ 5 ∣ m →
  ¬ DigitsAlternateParity (m ^ (2 ^ e))

/-- For each odd prime there is a power that fails for all the admissible odd bases. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → Odd p → ∃ e : ℕ, 2 ≤ e ∧
  ∀ m : ℕ, 3 ≤ m → Odd m → (5 ∣ m → m % 40 = 5) →
    ¬ DigitsAlternateParity (m ^ (p ^ e))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a068890_R1.H2 := by
  classical
  intro hprimes htwo hodd
  let T := {n : ℕ | 4 ≤ n ∧ ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧
    m ^ n % 20 < 10 ∧ DigitsAlternateParity (m ^ n)}
  change Set.Finite T
  change Set.Finite {p : ℕ | p.Prime ∧ 5 ≤ p ∧
    ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧ m ^ p % 20 < 10 ∧
      (5 ∣ m → m % 40 = 5) ∧ DigitsAlternateParity (m ^ p)} at hprimes
  let candidates := insert 2 (insert 3 hprimes.toFinset)
  have all_prime (p : ℕ) (hp : p ∈ candidates) : p.Prime := by
    rcases mem_insert.mp hp with rfl | hp
    · exact Nat.prime_two
    rcases mem_insert.mp hp with rfl | hp
    · exact Nat.prime_three
    exact (hprimes.mem_toFinset.mp hp).1
  have factors_in {n : ℕ} (hn : n ∈ T) : n.primeFactors ⊆ candidates := by
    intro p hp
    obtain ⟨hp', hd, hn0⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨_, m, hm, hom, h20, hAlt⟩ := hn
    have hlarge : 5 ≤ p ∨ p = 2 ∨ p = 3 := by
      have hp2 := hp'.two_le
      by_cases h4 : p = 4
      · subst p
        norm_num at hp'
      · omega
    rcases hlarge with hp5 | rfl | rfl
    · obtain ⟨b, hb, hbo, heq⟩ := transfer_power hm hom hn0 hd
      apply mem_insert_of_mem
      apply mem_insert_of_mem
      apply hprimes.mem_toFinset.mpr
      have hAlt' : DigitsAlternateParity (b ^ p) := by simpa only [heq] using hAlt
      exact ⟨hp', hp5, b, hb, hbo, by simpa only [heq] using h20,
        fun h5 => (five_base_constraint hb hbo (by omega) h5 hAlt').2, hAlt'⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_self _ _)
  have bounds : ∀ p : ℕ, ∃ e : ℕ, ∀ n ∈ T, p.Prime → n.factorization p ≤ e := by
    intro p
    by_cases hprime : p.Prime
    · have no_power : ∃ e : ℕ, ∀ m : ℕ, 3 ≤ m → Odd m →
          ¬ DigitsAlternateParity (m ^ (p ^ e)) := by
        by_cases hpeq : p = 2
        · subst p
          obtain ⟨e, he, hno⟩ := htwo
          refine ⟨e, fun m hm hom hAlt => hno m hm hom ?_ hAlt⟩
          intro h5
          have h4 : 4 ≤ (2 : ℕ) ^ e := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) he
          have even_pow : Even ((2 : ℕ) ^ e) := even_iff_two_dvd.mpr
            (by simpa using Nat.pow_dvd_pow 2 (show 1 ≤ e by omega))
          exact (Nat.not_even_iff_odd.mpr
            (five_base_constraint hm hom (by omega) h5 hAlt).1) even_pow
        · obtain ⟨e, he, hno⟩ := hodd p hprime (hprime.odd_of_ne_two hpeq)
          have hp3 : 3 ≤ p := by have := hprime.two_le; omega
          have hpow3 : 3 ≤ p ^ e := hp3.trans (Nat.le_self_pow (by omega) p)
          exact ⟨e, fun m hm hom hAlt => hno m hm hom
            (fun h5 => (five_base_constraint hm hom hpow3 h5 hAlt).2) hAlt⟩
      obtain ⟨e, he⟩ := no_power
      refine ⟨e, fun n hn _ => ?_⟩
      obtain ⟨hn4, m, hm, hom, _, hAlt⟩ := hn
      have hn0 : n ≠ 0 := by omega
      by_contra! hlt
      have hd := (hprime.pow_dvd_iff_le_factorization hn0).mpr hlt.le
      obtain ⟨b, hb, hbo, heq⟩ := transfer_power hm hom hn0 hd
      exact he b hb hbo (by simpa only [heq] using hAlt)
    · exact ⟨0, fun _ _ hp => (hprime hp).elim⟩
  choose cap hcap using bounds
  apply (Set.finite_le_nat (∏ p ∈ candidates, p ^ cap p)).subset
  intro n hn
  have hn0 : n ≠ 0 := by have h := hn.1; omega
  have hnprod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
  change n ≤ ∏ p ∈ candidates, p ^ cap p
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := hnprod.symm
    _ ≤ ∏ p ∈ n.primeFactors, p ^ cap p := by
      apply Finset.prod_le_prod'
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      exact Nat.pow_le_pow_right hpp.pos (hcap p n hn hpp)
    _ ≤ ∏ p ∈ candidates, p ^ cap p := by
      apply Finset.prod_le_prod_of_subset_of_one_le' (factors_in hn)
      exact fun p hp _ => Nat.one_le_pow _ _ (all_prime p hp).one_lt.le

end OMA.R_oeis_a068890_R1_H2_R1
