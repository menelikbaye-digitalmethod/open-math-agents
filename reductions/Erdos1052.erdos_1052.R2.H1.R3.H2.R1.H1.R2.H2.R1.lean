import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2

/-!
# Binary-shift radical decomposition, 2-adic excess, and parity split for R2.H1.R3.H2.R1.H1.R2.H2

Reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R2.H2.R1
of step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R2.H2
Credit: @ApolloLaboratory

Let n be unitary perfect with 4 <= P.card, a = n.factorization 2, simple odd support P,
repeated odd support R, and binary-seed simple subset B = P.filter (fun p => p | 1 + 2^a).
1. Using small_two_exponent, 4 <= P.card excludes {6, 60, 90} and forces 5 <= a.
2. Because P is a set of distinct odd primes with n.factorization p = 1 and 1 + 2^a divides 2n,
   no p in B divides 1 + 2^a to the second power. Consequently
   (P.prod id).gcd (1 + 2^a) = B.prod id, and the cofactor g = (1 + 2^a) / B.prod id satisfies
   B.prod id * g = 1 + 2^a, (P.prod id).Coprime g, and g | c * prod_{q in R \ U} q^(n.factorization q).
3. Taking 2-adic valuations across the unitary divisor product yields
   a + 1 = sum_{p in P} padicValNat 2 (1 + p) + sum_{q in R} padicValNat 2 (1 + q^(n.factorization q))
   and the Subbarao-Warren support bound (P union U).card + (R \ U).card <= a + 1.
4. Splitting on the parity of a:
   - H1 (Odd a): 3 divides 1 + 2^a so 3 in P union R; moreover if 3 in P then 3 does not divide a
     and every p in P with p != 3 satisfies p % 3 = 1.
   - H2 (Even a): 6 <= a, and for every p in B the dyadic order of 2^(a / 2^v_2(a)) modulo p is
     2^(padicValNat 2 a + 1), giving 2^(padicValNat 2 a + 1) | p - 1 and padicValNat 2 (1 + p) = 1.
     Hence B contributes zero 2-adic excess:
     a + 1 = B.card + sum_{p in P \ B} padicValNat 2 (1 + p)
             + sum_{q in R} padicValNat 2 (1 + q^(n.factorization q)).
-/

open Finset

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H2_R1

theorem prime_mem_two_three_five_of_dvd_180 {p : ℕ} (hp : p.Prime) (hd : p ∣ 180) :
    p ∈ ({2, 3, 5} : Finset ℕ) := by
  have h180 : (180 : ℕ) = 2 ^ 2 * 3 ^ 2 * 5 := by decide
  rw [h180] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hp.dvd_mul.mp hd with h1 | h5
  · rcases hp.dvd_mul.mp h1 with h2 | h3
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5))

theorem five_le_two_exp {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : 4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card) :
    5 ≤ n.factorization 2 := by
  by_contra hlt
  have hcases := OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (Nat.lt_of_not_ge hlt)
  have hd180 : n ∣ 180 := by
    rcases hcases with rfl | rfl | rfl <;> decide
  have hsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆ ({2, 3, 5} : Finset ℕ) := by
    intro p hp
    have hmem : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
    exact prime_mem_two_three_five_of_dvd_180 (Nat.prime_of_mem_primeFactors hmem)
      ((Nat.dvd_of_mem_primeFactors hmem).trans hd180)
  have hcard : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ 3 :=
    (Finset.card_le_card hsub).trans (by decide : ({2, 3, 5} : Finset ℕ).card ≤ 3)
  exact absurd (hs.trans hcard) (by decide)

theorem gcd_prime_mul_of_coprime {p w x : ℕ} (hp : p.Prime) (hcop : p.Coprime w) :
    (p * w).gcd x = p.gcd x * w.gcd x := by
  by_cases hpx : p ∣ x
  · rw [Nat.gcd_eq_left hpx]
    apply Nat.dvd_antisymm
    · have hp_dvd : p ∣ (p * w).gcd x := Nat.dvd_gcd (dvd_mul_right p w) hpx
      obtain ⟨k, hk⟩ := hp_dvd
      have hpw : p * k ∣ p * w := hk ▸ Nat.gcd_dvd_left (p * w) x
      have hkw : k ∣ w := (mul_dvd_mul_iff_left hp.ne_zero).mp hpw
      have hkx : k ∣ x := (dvd_mul_left k p).trans (hk ▸ Nat.gcd_dvd_right (p * w) x)
      rw [hk]
      exact mul_dvd_mul_left p (Nat.dvd_gcd hkw hkx)
    · have hc' : p.Coprime (w.gcd x) := hcop.coprime_dvd_right (Nat.gcd_dvd_left w x)
      exact Nat.dvd_gcd (mul_dvd_mul_left p (Nat.gcd_dvd_left w x))
        (hc'.mul_dvd_of_dvd_of_dvd hpx (Nat.gcd_dvd_right w x))
  · have hpx_cop : p.Coprime x := hp.coprime_iff_not_dvd.mpr hpx
    rw [hpx_cop.gcd_eq_one, one_mul]
    apply Nat.dvd_antisymm
    · have hd_pw : (p * w).gcd x ∣ p * w := Nat.gcd_dvd_left (p * w) x
      have hd_x : (p * w).gcd x ∣ x := Nat.gcd_dvd_right (p * w) x
      have hd_cop : ((p * w).gcd x).Coprime p := (hpx_cop.coprime_dvd_right hd_x).symm
      exact Nat.dvd_gcd (hd_cop.dvd_of_dvd_mul_left hd_pw) hd_x
    · exact Nat.dvd_gcd ((Nat.gcd_dvd_left w x).trans (dvd_mul_left w p)) (Nat.gcd_dvd_right w x)

theorem gcd_prod_primes_eq_filter (P : Finset ℕ) (x : ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (P.prod id).gcd x = (P.filter (fun p => p ∣ x)).prod id := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp_prime : p.Prime := hp p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (s.prod id) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      exact hp_prime.coprime_iff_not_dvd.mpr fun hd =>
        hps (((Nat.prime_dvd_prime_iff_eq hp_prime (hs_prime q hq)).mp hd) ▸ hq)
    rw [Finset.prod_insert hps, id_eq, gcd_prime_mul_of_coprime hp_prime hcop, ih hs_prime,
        Finset.filter_insert]
    by_cases hpx : p ∣ x
    · rw [if_pos hpx, Finset.prod_insert (by simp [hps]), id_eq, Nat.gcd_eq_left hpx]
    · rw [if_neg hpx, (hp_prime.coprime_iff_not_dvd.mpr hpx).gcd_eq_one, one_mul]

theorem odd_prod_finset {s : Finset ℕ} (f : ℕ → ℕ) (h : ∀ x ∈ s, Odd (f x)) :
    Odd (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    exact (h a (Finset.mem_insert_self a t)).mul
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

theorem padicValNat_two_odd {m : ℕ} (hm : Odd m) : padicValNat 2 m = 0 :=
  padicValNat.eq_zero_of_not_dvd (by obtain ⟨k, rfl⟩ := hm; omega)

theorem padicValNat_two_prod {s : Finset ℕ} (f : ℕ → ℕ) (h0 : ∀ x ∈ s, f x ≠ 0) :
    padicValNat 2 (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat 2 (f x) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha0 : f a ≠ 0 := h0 a (Finset.mem_insert_self a t)
    have ht0 : ∀ x ∈ t, f x ≠ 0 := fun x hx => h0 x (Finset.mem_insert_of_mem hx)
    have hprod0 : (∏ x ∈ t, f x) ≠ 0 := Finset.prod_ne_zero_iff.mpr ht0
    rw [Finset.prod_insert hat, Finset.sum_insert hat, padicValNat.mul ha0 hprod0, ih ht0]

theorem one_le_padicValNat_two_one_add_odd {m : ℕ} (hm : Odd m) :
    1 ≤ padicValNat 2 (1 + m) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, rfl⟩ := hm
  exact one_le_padicValNat_of_dvd (by omega) ⟨k + 1, by ring⟩

theorem padicValNat_two_eq_one_of_mod4 {m : ℕ} (hmod : m % 4 = 1) :
    padicValNat 2 (1 + m) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : 1 ≤ padicValNat 2 (1 + m) :=
    one_le_padicValNat_two_one_add_odd ⟨m / 2, by omega⟩
  have hnot2 : ¬ 2 ^ 2 ∣ 1 + m := by omega
  have hlt2 : ¬ 2 ≤ padicValNat 2 (1 + m) := by
    intro h2
    exact hnot2 ((padicValNat_dvd_iff_le (by omega : 1 + m ≠ 0)).mpr h2)
  omega

theorem neg_one_ne_one_zmod {p : ℕ} (hp2 : 2 < p) : (-1 : ZMod p) ≠ 1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by
    have e : (1 : ZMod p) + 1 = 0 := by
      calc
        (1 : ZMod p) + 1 = -1 + 1 := by rw [h]
        _ = 0 := neg_add_cancel 1
    exact_mod_cast e
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

theorem dyadic_order_seed_prime {a p : ℕ} (ha : Even a) (ha5 : 5 ≤ a)
    (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ 1 + 2 ^ a) :
    2 ^ (padicValNat 2 a + 1) ∣ p - 1 ∧ padicValNat 2 (1 + p) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  let r := padicValNat 2 a
  have hr_dvd : 2 ^ r ∣ a := pow_padicValNat_dvd
  let u := a / 2 ^ r
  have ha_eq : a = u * 2 ^ r := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hr_dvd).symm
  have h0 : ((1 + 2 ^ a : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at h0
  have hx : ((2 : ZMod p) ^ u) ^ (2 ^ r) = -1 := by
    rw [← pow_mul, ← ha_eq]
    exact eq_neg_of_add_eq_zero_right h0
  have hord : orderOf ((2 : ZMod p) ^ u) = 2 ^ (r + 1) :=
    orderOf_eq_prime_pow
      (by rw [hx]; exact neg_one_ne_one_zmod hp_gt2)
      (by rw [pow_succ, pow_mul, hx]; norm_num)
  have hx_ne0 : (2 : ZMod p) ^ u ≠ 0 := by
    intro hz
    rw [hz, zero_pow (pow_ne_zero r (by decide))] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  have hdvd_sub : 2 ^ (r + 1) ∣ p - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hx_ne0
  have hr1 : 1 ≤ r := by
    obtain ⟨k, hk⟩ := ha
    exact one_le_padicValNat_of_dvd (by omega) ⟨k, by omega⟩
  have h4_dvd : 4 ∣ p - 1 := by
    have hpow : 2 ^ 2 ∣ 2 ^ (r + 1) := Nat.pow_dvd_pow 2 (by omega)
    exact hpow.trans hdvd_sub
  have hp_mod4 : p % 4 = 1 := by omega
  exact ⟨hdvd_sub, padicValNat_two_eq_one_of_mod4 hp_mod4⟩

theorem decomposition_and_balance {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : 4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card) :
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let B := P.filter (fun p => p ∣ 1 + 2 ^ n.factorization 2)
    let g := (1 + 2 ^ n.factorization 2) / B.prod id
    ∀ U ⊆ R, (∏ q ∈ U, q ^ n.factorization q) = c →
      5 ≤ n.factorization 2 ∧
      (P.prod id).gcd (1 + 2 ^ n.factorization 2) = B.prod id ∧
      B.prod id * g = 1 + 2 ^ n.factorization 2 ∧
      (P.prod id).Coprime g ∧
      g ∣ c * (∏ q ∈ R \ U, q ^ n.factorization q) ∧
      (P ∪ U).card + (R \ U).card ≤ n.factorization 2 + 1 ∧
      n.factorization 2 + 1 = (∑ p ∈ P, padicValNat 2 (1 + p)) +
        ∑ q ∈ R, padicValNat 2 (1 + q ^ n.factorization q) ∧
      (1 + 2 ^ n.factorization 2) * (∏ p ∈ P, (1 + p)) *
        (∏ q ∈ R, (1 + q ^ n.factorization q)) = 2 * n := by
  classical
  intro P R B g U hU hc
  have ha5 : 5 ≤ n.factorization 2 := five_le_two_exp hn hs
  obtain ⟨hnpos, hsum0⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum0
  have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hnpos.ne'
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hdisjPR : Disjoint P R := Finset.disjoint_left.mpr fun p hp hr =>
    (Finset.mem_filter.mp hr).2.2 (Finset.mem_filter.mp hp).2.2
  have hunionPR : P ∪ R = n.primeFactors.erase 2 := by
    ext p
    simp only [P, R, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    by_cases h : n.factorization p = 1 <;> tauto
  have hP_prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ n.factorization p = 1 := fun p hp => by
    obtain ⟨hm, h2, h1⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hm, h2, h1⟩
  have hR_prime : ∀ q ∈ R, q.Prime ∧ q ≠ 2 := fun q hq => by
    obtain ⟨hm, h2, _⟩ := Finset.mem_filter.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors hm, h2⟩
  have hP_pow : ∏ p ∈ P, p ^ n.factorization p = P.prod id :=
    Finset.prod_congr rfl fun p hp => by simp [(hP_prime p hp).2.2]
  have hP_shift : ∏ p ∈ P, (1 + p ^ n.factorization p) = ∏ p ∈ P, (1 + p) :=
    Finset.prod_congr rfl fun p hp => by simp [(hP_prime p hp).2.2]
  have hR_split : ∏ q ∈ R, q ^ n.factorization q = c * ∏ q ∈ R \ U, q ^ n.factorization q := by
    rw [← Finset.prod_sdiff hU, hc, mul_comm]
  have hn_eq : n = 2 ^ n.factorization 2 * P.prod id * (c * ∏ q ∈ R \ U, q ^ n.factorization q) := by
    have e1 := (Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem).symm
    rw [hself, ← hunionPR, Finset.prod_union hdisjPR, hP_pow, hR_split] at e1
    simpa only [mul_assoc] using e1
  have hbal : (1 + 2 ^ n.factorization 2) * (∏ p ∈ P, (1 + p)) *
      (∏ q ∈ R, (1 + q ^ n.factorization q)) = 2 * n := by
    have e1 := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
    rw [← hunionPR, Finset.prod_union hdisjPR, hP_shift] at e1
    simpa only [mul_assoc] using e1.trans hsum0
  have hb_eq : (P.prod id).gcd (1 + 2 ^ n.factorization 2) = B.prod id :=
    gcd_prod_primes_eq_filter P (1 + 2 ^ n.factorization 2) fun p hp => (hP_prime p hp).1
  have hB_dvd : B.prod id ∣ 1 + 2 ^ n.factorization 2 :=
    hb_eq ▸ Nat.gcd_dvd_right (P.prod id) (1 + 2 ^ n.factorization 2)
  have hBg : B.prod id * g = 1 + 2 ^ n.factorization 2 := Nat.mul_div_cancel' hB_dvd
  have hseed_dvd_2n : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hbal]
    exact ⟨(∏ p ∈ P, (1 + p)) * (∏ q ∈ R, (1 + q ^ n.factorization q)), by ring⟩
  have hP_cop_g : (P.prod id).Coprime g := by
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    obtain ⟨hpp, hp2, hp1⟩ := hP_prime p hp
    dsimp only [id]
    rw [hpp.coprime_iff_not_dvd]
    intro hpg
    have hp_seed : p ∣ 1 + 2 ^ n.factorization 2 := by
      rw [← hBg]
      exact dvd_mul_of_dvd_right hpg _
    have hpB : p ∈ B := Finset.mem_filter.mpr ⟨hp, hp_seed⟩
    have hp_Bprod : p ∣ B.prod id := Finset.dvd_prod_of_mem id hpB
    have hsq_seed : p ^ 2 ∣ 1 + 2 ^ n.factorization 2 := by
      rw [sq, ← hBg]
      exact mul_dvd_mul hp_Bprod hpg
    have hsq_2n : p ^ 2 ∣ 2 * n := hsq_seed.trans hseed_dvd_2n
    have hcop2 : (p ^ 2).Coprime 2 :=
      ((hpp.coprime_iff_not_dvd.mpr fun hd =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp hd)).pow_left 2)
    have hsq_n : p ^ 2 ∣ n := hcop2.dvd_of_dvd_mul_left hsq_2n
    have hle2 : 2 ≤ n.factorization p := (hpp.pow_dvd_iff_le_factorization hnpos.ne').mp hsq_n
    omega
  have hg_dvd : g ∣ c * ∏ q ∈ R \ U, q ^ n.factorization q := by
    have hg_2n : g ∣ 2 * n := (show g ∣ 1 + 2 ^ n.factorization 2 from ⟨B.prod id, by rw [mul_comm, hBg]⟩).trans hseed_dvd_2n
    have h2n_eq : 2 * n = (2 ^ (n.factorization 2 + 1) * P.prod id) *
        (c * ∏ q ∈ R \ U, q ^ n.factorization q) := by
      conv_lhs => rw [hn_eq]
      rw [pow_succ]
      ring
    rw [h2n_eq] at hg_2n
    have hodd_seed : Odd (1 + 2 ^ n.factorization 2) := by
      refine ⟨2 ^ (n.factorization 2 - 1), ?_⟩
      have hpos_a : n.factorization 2 = (n.factorization 2 - 1) + 1 := by omega
      conv_lhs => rw [hpos_a, pow_succ]
      ring
    have hodd_g : Odd g := by
      rw [← hBg] at hodd_seed
      exact (Nat.odd_mul.mp hodd_seed).2
    have hg_cop2 : g.Coprime (2 ^ (n.factorization 2 + 1)) :=
      (Nat.coprime_two_right.mpr hodd_g).pow_right _
    have hg_cop : g.Coprime (2 ^ (n.factorization 2 + 1) * P.prod id) :=
      hg_cop2.mul_right hP_cop_g.symm
    exact hg_cop.dvd_of_dvd_mul_left hg_2n
  have hval_eq : n.factorization 2 + 1 = (∑ p ∈ P, padicValNat 2 (1 + p)) +
      ∑ q ∈ R, padicValNat 2 (1 + q ^ n.factorization q) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hodd_P : Odd (P.prod id) :=
      odd_prod_finset id fun p hp => (hP_prime p hp).1.odd_of_ne_two (hP_prime p hp).2.1
    have hodd_R : Odd (∏ q ∈ R, q ^ n.factorization q) :=
      odd_prod_finset (fun q => q ^ n.factorization q) fun q hq =>
        ((hR_prime q hq).1.odd_of_ne_two (hR_prime q hq).2).pow
    have hodd_rhs : Odd (P.prod id * ∏ q ∈ R, q ^ n.factorization q) := hodd_P.mul hodd_R
    have h2n_odd : 2 * n = 2 ^ (n.factorization 2 + 1) *
        (P.prod id * ∏ q ∈ R, q ^ n.factorization q) := by
      conv_lhs => rw [hn_eq]
      rw [← hR_split, pow_succ]
      ring
    have hrhs_val : padicValNat 2 (2 * n) = n.factorization 2 + 1 := by
      rw [h2n_odd, padicValNat.mul (pow_ne_zero _ (by decide)) hodd_rhs.pos.ne',
          padicValNat.prime_pow, padicValNat_two_odd hodd_rhs, add_zero]
    have hodd_seed : Odd (1 + 2 ^ n.factorization 2) := by
      refine ⟨2 ^ (n.factorization 2 - 1), ?_⟩
      have hpos_a : n.factorization 2 = (n.factorization 2 - 1) + 1 := by omega
      conv_lhs => rw [hpos_a, pow_succ]
      ring
    have hP_ne0 : (∏ p ∈ P, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
    have hR_ne0 : (∏ q ∈ R, (1 + q ^ n.factorization q)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q _ => by omega
    have hlhs_val : padicValNat 2 ((1 + 2 ^ n.factorization 2) * (∏ p ∈ P, (1 + p)) *
        (∏ q ∈ R, (1 + q ^ n.factorization q))) =
        (∑ p ∈ P, padicValNat 2 (1 + p)) +
          ∑ q ∈ R, padicValNat 2 (1 + q ^ n.factorization q) := by
      rw [padicValNat.mul (mul_ne_zero hodd_seed.pos.ne' hP_ne0) hR_ne0,
          padicValNat.mul hodd_seed.pos.ne' hP_ne0,
          padicValNat_two_odd hodd_seed, zero_add,
          padicValNat_two_prod (fun p => 1 + p) (fun _ _ => by omega),
          padicValNat_two_prod (fun q => 1 + q ^ n.factorization q) (fun _ _ => by omega)]
    rw [hbal] at hlhs_val
    exact hrhs_val.symm.trans hlhs_val
  have hcard_le : (P ∪ U).card + (R \ U).card ≤ n.factorization 2 + 1 := by
    have hP_sum : P.card ≤ ∑ p ∈ P, padicValNat 2 (1 + p) := by
      calc
        P.card = ∑ _p ∈ P, 1 := by simp
        _ ≤ ∑ p ∈ P, padicValNat 2 (1 + p) := Finset.sum_le_sum fun p hp =>
            one_le_padicValNat_two_one_add_odd ((hP_prime p hp).1.odd_of_ne_two (hP_prime p hp).2.1)
    have hR_sum : R.card ≤ ∑ q ∈ R, padicValNat 2 (1 + q ^ n.factorization q) := by
      calc
        R.card = ∑ _q ∈ R, 1 := by simp
        _ ≤ ∑ q ∈ R, padicValNat 2 (1 + q ^ n.factorization q) := Finset.sum_le_sum fun q hq =>
            one_le_padicValNat_two_one_add_odd (((hR_prime q hq).1.odd_of_ne_two (hR_prime q hq).2).pow)
    have hdisjPU : Disjoint P U := hdisjPR.mono_right hU
    have hPU_card : (P ∪ U).card = P.card + U.card := Finset.card_union_of_disjoint hdisjPU
    have hRU_card : (R \ U).card + U.card = R.card := Finset.card_sdiff_add_card_eq_card hU
    have hsum_cards : (P ∪ U).card + (R \ U).card = P.card + R.card := by
      rw [hPU_card, add_assoc, add_comm U.card, hRU_card]
    rw [hsum_cards, hval_eq]
    exact Nat.add_le_add hP_sum hR_sum
  exact ⟨ha5, hb_eq, hBg, hP_cop_g, hg_dvd, hcard_le, hval_eq, hbal⟩

theorem odd_branch_three_props {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha_odd : Odd (n.factorization 2))
    (hbal : (1 + 2 ^ n.factorization 2) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) *
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + q ^ n.factorization q)) = 2 * n) :
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    3 ∈ P ∪ R ∧ (3 ∈ P → ¬ 3 ∣ n.factorization 2 ∧ ∀ p ∈ P, p ≠ 3 → p % 3 = 1) := by
  classical
  intro P R
  have h3_seed : 3 ∣ 1 + 2 ^ n.factorization 2 := by
    have hd := Odd.nat_add_dvd_pow_add_pow 2 1 ha_odd
    simpa [add_comm] using hd
  have hseed_2n : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hbal]
    exact ⟨(∏ p ∈ P, (1 + p)) * (∏ q ∈ R, (1 + q ^ n.factorization q)), by ring⟩
  have h3_2n : 3 ∣ 2 * n := h3_seed.trans hseed_2n
  have h3_n : 3 ∣ n := (Nat.prime_three.dvd_mul.mp h3_2n).resolve_left (by decide)
  have h3_pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_n, hn.2.ne'⟩
  have h3_PR : 3 ∈ P ∪ R := by
    by_cases he1 : n.factorization 3 = 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h3_pf, by decide, he1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h3_pf, by decide, he1⟩)
  refine ⟨h3_PR, fun h3P => ?_⟩
  have hf3 : n.factorization 3 = 1 := (Finset.mem_filter.mp h3P).2.2
  have hnot_9n : ¬ 3 ^ 2 ∣ n := by
    intro h9n
    have h2le : 2 ≤ n.factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp h9n
    exact absurd (hf3 ▸ h2le) (by decide)
  have hnot_9_2n : ¬ 9 ∣ 2 * n := by
    intro h9_2n
    have hc9 : (9 : ℕ).Coprime 2 := by decide
    exact hnot_9n (hc9.dvd_of_dvd_mul_left h9_2n)
  refine ⟨?_, ?_⟩
  · intro h3a
    obtain ⟨m, hm⟩ := h3a
    have hm_odd : Odd m := (Nat.odd_mul.mp (hm ▸ ha_odd)).2
    have h9_seed : 9 ∣ 1 + 2 ^ n.factorization 2 := by
      rw [hm, pow_mul]
      have hd := Odd.nat_add_dvd_pow_add_pow (2 ^ 3) 1 hm_odd
      simpa [add_comm] using hd
    exact hnot_9_2n (h9_seed.trans hseed_2n)
  · intro p hp hp3
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp_ndvd3 : ¬ 3 ∣ p := fun hd =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp hd).symm
    by_contra hmod1
    have hmod2 : p % 3 = 2 := by omega
    have h3_1p : 3 ∣ 1 + p := ⟨(1 + p) / 3, by omega⟩
    have h1p_prod : 1 + p ∣ ∏ q ∈ P, (1 + q) := Finset.dvd_prod_of_mem (fun q => 1 + q) hp
    have h9_prod : 9 ∣ (1 + 2 ^ n.factorization 2) * (∏ q ∈ P, (1 + q)) :=
      mul_dvd_mul h3_seed (h3_1p.trans h1p_prod)
    have h9_2n : 9 ∣ 2 * n := by
      rw [← hbal]
      exact dvd_mul_of_dvd_left h9_prod _
    exact hnot_9_2n h9_2n

/-- Odd binary-exponent branch: 5 <= a, Odd a, 3 in P union R (with mod-3 exclusion on P when
3 is simple), exact binary-seed radical/cofactor factorization, and 2-adic balance. -/
def H1 : Prop :=
  ∀ c : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let B := P.filter (fun p => p ∣ 1 + 2 ^ n.factorization 2)
    let g := (1 + 2 ^ n.factorization 2) / B.prod id
    4 ≤ P.card → Odd (n.factorization 2) → 5 ≤ n.factorization 2 →
    3 ∈ P ∪ R →
    (3 ∈ P → ¬ 3 ∣ n.factorization 2 ∧ ∀ p ∈ P, p ≠ 3 → p % 3 = 1) →
    ∀ U ⊆ R, (∏ q ∈ U, q ^ n.factorization q) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → K < (P ∪ U).card →
      (∀ q ∈ R \ U, K < q ^ n.factorization q) →
      (P ∪ U).card + (R \ U).card ≤ n.factorization 2 + 1 →
      n.factorization 2 + 1 = (∑ p ∈ P, padicValNat 2 (1 + p)) +
        ∑ q ∈ R, padicValNat 2 (1 + q ^ n.factorization q) →
      B.prod id * g = 1 + 2 ^ n.factorization 2 →
      (P.prod id).Coprime g →
      g ∣ c * ∏ q ∈ R \ U, q ^ n.factorization q →
      2 * c * (B.prod id) ^ 2 < 2 ^ (P ∪ U).card

/-- Even binary-exponent branch: 6 <= a, Even a, Lucas dyadic order 2^(v_2(a) + 1) | p - 1 and
2-adic neutrality v_2(1 + p) = 1 on B, isolating all 2-adic excess outside B. -/
def H2 : Prop :=
  ∀ c : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let B := P.filter (fun p => p ∣ 1 + 2 ^ n.factorization 2)
    let g := (1 + 2 ^ n.factorization 2) / B.prod id
    4 ≤ P.card → Even (n.factorization 2) → 6 ≤ n.factorization 2 →
    (∀ p ∈ B, 2 ^ (padicValNat 2 (n.factorization 2) + 1) ∣ p - 1 ∧
      padicValNat 2 (1 + p) = 1) →
    ∀ U ⊆ R, (∏ q ∈ U, q ^ n.factorization q) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → K < (P ∪ U).card →
      (∀ q ∈ R \ U, K < q ^ n.factorization q) →
      (P ∪ U).card + (R \ U).card ≤ n.factorization 2 + 1 →
      n.factorization 2 + 1 = B.card + (∑ p ∈ P \ B, padicValNat 2 (1 + p)) +
        ∑ q ∈ R, padicValNat 2 (1 + q ^ n.factorization q) →
      B.prod id * g = 1 + 2 ^ n.factorization 2 →
      (P.prod id).Coprime g →
      g ∣ c * ∏ q ∈ R \ U, q ^ n.factorization q →
      2 * c * (B.prod id) ^ 2 < 2 ^ (P ∪ U).card

theorem six_le_of_even_five_le {a : ℕ} (he : Even a) (h5 : 5 ≤ a) : 6 ≤ a := by
  obtain ⟨k, rfl⟩ := he
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2.H2 := by
  classical
  intro hOdd hEven c
  obtain ⟨K₁, hK₁⟩ := hOdd c
  obtain ⟨K₂, hK₂⟩ := hEven c
  refine ⟨max K₁ K₂, ?_⟩
  intro n hn
  dsimp only
  intro hs U hU hc hord hne hKcard hKq
  obtain ⟨ha5, hb_eq, hBg, hP_cop_g, hg_dvd, hcard_le, hval_eq, hbal⟩ :=
    decomposition_and_balance hn hs U hU hc
  rw [hb_eq]
  rcases Nat.even_or_odd (n.factorization 2) with ha_even | ha_odd
  · have ha6 : 6 ≤ n.factorization 2 := six_le_of_even_five_le ha_even ha5
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let B := P.filter (fun p => p ∣ 1 + 2 ^ n.factorization 2)
    have hB_props : ∀ p ∈ B, 2 ^ (padicValNat 2 (n.factorization 2) + 1) ∣ p - 1 ∧
        padicValNat 2 (1 + p) = 1 := by
      intro p hpB
      obtain ⟨hpP, hdvd⟩ := Finset.mem_filter.mp hpB
      obtain ⟨hmem, hp2, _⟩ := Finset.mem_filter.mp hpP
      exact dyadic_order_seed_prime ha_even ha5 (Nat.prime_of_mem_primeFactors hmem) hp2 hdvd
    have hB_sub : B ⊆ P := Finset.filter_subset _ _
    have hB_sum : ∑ p ∈ B, padicValNat 2 (1 + p) = B.card := by
      calc
        ∑ p ∈ B, padicValNat 2 (1 + p) = ∑ _p ∈ B, 1 :=
          Finset.sum_congr rfl fun p hp => (hB_props p hp).2
        _ = B.card := by simp
    have hP_split : ∑ p ∈ P, padicValNat 2 (1 + p) =
        B.card + ∑ p ∈ P \ B, padicValNat 2 (1 + p) := by
      rw [← Finset.sum_sdiff hB_sub, hB_sum, add_comm]
    have hval_even : n.factorization 2 + 1 = B.card + (∑ p ∈ P \ B, padicValNat 2 (1 + p)) +
        ∑ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
          padicValNat 2 (1 + q ^ n.factorization q) := by
      rw [hval_eq, hP_split, add_assoc]
    exact hK₂ n hn hs ha_even ha6 hB_props U hU hc hord hne
      ((le_max_right K₁ K₂).trans_lt hKcard)
      (fun q hq => (le_max_right K₁ K₂).trans_lt (hKq q hq))
      hcard_le hval_even hBg hP_cop_g hg_dvd
  · obtain ⟨h3_PR, h3_imp⟩ := odd_branch_three_props hn ha_odd hbal
    exact hK₁ n hn hs ha_odd ha5 h3_PR h3_imp U hU hc hord hne
      ((le_max_left K₁ K₂).trans_lt hKcard)
      (fun q hq => (le_max_left K₁ K₂).trans_lt (hKq q hq))
      hcard_le hval_eq hBg hP_cop_g hg_dvd

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H2_R1
