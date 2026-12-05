import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1
-- Proves unconditionally for any unitary perfect number n with 5 ≤ padicValNat 2 n:
-- (1) the Euler product formula ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n;
-- (2) the 2-part divisibility (1 + 2 ^ padicValNat 2 n) ∣ (n / 2 ^ padicValNat 2 n);
-- (3) when ¬ 3 ∣ n, Wall's mod-3 parity obstructions: Even (padicValNat 2 n) and
--     ∀ p ∈ n.primeFactors.erase 2, p % 3 = 2 → Even (n.factorization p).
-- Splits into 3 ∣ n (H1) vs ¬ 3 ∣ n with these parity obstructions (H2).

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1

open scoped Classical

private lemma sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

private lemma prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

private lemma sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
    Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

private lemma pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    have hne : n.factorization p ≠ 0 :=
      (Nat.Prime.factorization_pos_of_dvd hpP.1 hpP.2.2 hpP.2.1).ne'
    refine ⟨hpP.1, ?_, prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p hne) (Finset.dvd_prod_of_mem _ hp)

private lemma right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

private lemma euler_product (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hsum : ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [Finset.prod_one_add]
    symm
    apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
    · intro T hT; exact sub_mem n h.2 T (Finset.mem_powerset.mp hT)
    · intro d hd; simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono hd.1.1 h.2.ne')
    · intro T hT; exact pf_prod n T (Finset.mem_powerset.mp hT)
    · intro d hd; exact right_inv n h.2 d hd
    · intro T _; rfl
  rw [← hsum, sum_all n h.2, h.1]; ring

private lemma two_pow_add_one_dvd_odd_part {n : ℕ} (hUP : Erdos1052.IsUnitaryPerfect n)
    (hv5 : 5 ≤ padicValNat 2 n) (h32 : 32 ∣ n) :
    (1 + 2 ^ padicValNat 2 n) ∣ (n / 2 ^ padicValNat 2 n) := by
  have hne : n ≠ 0 := hUP.2.ne'
  have h2p : Nat.Prime 2 := Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨h2p⟩
  have h2dvd : 2 ∣ n := dvd_trans (by decide : 2 ∣ 32) h32
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h2p, h2dvd, hne⟩
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n h2p
  have hdvd2n : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
    rw [← euler_product n hUP, ← hfac]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hpowdvd : 2 ^ padicValNat 2 n ∣ n := by
    rw [← hfac]; exact Nat.ordProj_dvd n 2
  have h2n_eq : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    have hmul := Nat.mul_div_cancel' hpowdvd
    rw [pow_succ']
    linarith [mul_assoc 2 (2 ^ padicValNat 2 n) (n / 2 ^ padicValNat 2 n)]
  rw [h2n_eq] at hdvd2n
  have hcop : Nat.Coprime (1 + 2 ^ padicValNat 2 n) (2 ^ (padicValNat 2 n + 1)) := by
    apply Nat.Coprime.pow_right
    have h2dvd_pow : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd h2p]
    intro h2sum
    have : 2 ∣ 1 := (Nat.dvd_add_left h2dvd_pow).mp h2sum
    omega
  exact hcop.dvd_of_dvd_mul_left hdvd2n

private lemma three_dvd_one_add_pow_odd {a k : ℕ} (ha : a % 3 = 2) :
    3 ∣ 1 + a ^ (2 * k + 1) := by
  have hpow : ∀ m : ℕ, a ^ (2 * m + 1) % 3 = 2 := by
    intro m
    induction m with
    | zero => simpa using ha
    | succ m ih =>
      have hstep : a ^ (2 * (m + 1) + 1) = a ^ (2 * m + 1) * a * a := by ring
      have h1 : (a ^ (2 * m + 1) * a) % 3 = 1 := by rw [Nat.mul_mod, ih, ha]
      rw [hstep, Nat.mul_mod, h1, ha]
  have hmod : (1 + a ^ (2 * k + 1)) % 3 = 0 := by
    rw [Nat.add_mod, hpow k]
  exact Nat.dvd_of_mod_eq_zero hmod

private lemma even_exp_of_mod_three_eq_two {n p : ℕ} (hUP : Erdos1052.IsUnitaryPerfect n)
    (hnot3 : ¬ 3 ∣ n) (hp : p ∈ n.primeFactors) (hmod : p % 3 = 2) :
    Even (n.factorization p) := by
  by_contra hneven
  rw [Nat.not_even_iff_odd] at hneven
  obtain ⟨k, hk⟩ := hneven
  have h3dvd_term : 3 ∣ 1 + p ^ n.factorization p := by
    rw [hk]; exact three_dvd_one_add_pow_odd hmod
  have hdvd2n : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← euler_product n hUP]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  have h3dvd_2n : 3 ∣ 2 * n := dvd_trans h3dvd_term hdvd2n
  have h3dvd_n : 3 ∣ n := (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 2) h3dvd_2n)
  exact hnot3 h3dvd_n

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    7 ≤ n.primeFactors.card → 5 ≤ padicValNat 2 n → 32 ∣ n →
    6 ≤ (n.primeFactors.erase 2).card →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    (∃ p ∈ n.primeFactors.erase 2, p ^ 2 ∣ n) →
    3 ∣ n →
    (1 + 2 ^ padicValNat 2 n) ∣ (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    7 ≤ n.primeFactors.card → 5 ≤ padicValNat 2 n → 32 ∣ n →
    6 ≤ (n.primeFactors.erase 2).card →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    (∃ p ∈ n.primeFactors.erase 2, p ^ 2 ∣ n) →
    ¬ 3 ∣ n →
    Even (padicValNat 2 n) →
    (∀ p ∈ n.primeFactors.erase 2, p % 3 = 2 → Even (n.factorization p)) →
    (1 + 2 ^ padicValNat 2 n) ∣ (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max A1 A2, ?_⟩
  intro n hUP h7 hv5 h32 h6 hnsq hex
  have hdvd := two_pow_add_one_dvd_odd_part hUP hv5 h32
  by_cases h3 : 3 ∣ n
  · exact le_trans (hA1 n hUP h7 hv5 h32 h6 hnsq hex h3 hdvd) (le_max_left A1 A2)
  · have h2p : Nat.Prime 2 := Nat.prime_two
    have : Fact (Nat.Prime 2) := ⟨h2p⟩
    have h2mem : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨h2p, dvd_trans (by decide : 2 ∣ 32) h32, hUP.2.ne'⟩
    have heven2 : Even (padicValNat 2 n) := by
      rw [← Nat.factorization_def n h2p]
      exact even_exp_of_mod_three_eq_two hUP h3 h2mem (by decide)
    have heven_odd : ∀ p ∈ n.primeFactors.erase 2, p % 3 = 2 → Even (n.factorization p) := by
      intro p hp hmod
      exact even_exp_of_mod_three_eq_two hUP h3 (Finset.mem_of_mem_erase hp) hmod
    exact le_trans (hA2 n hUP h7 hv5 h32 h6 hnsq hex h3 heven2 heven_odd hdvd) (le_max_right A1 A2)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1
