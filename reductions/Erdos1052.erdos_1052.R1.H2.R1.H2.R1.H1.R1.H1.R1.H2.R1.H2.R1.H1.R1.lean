import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-! Fermat factors in the 19423 branch of Erdős 1052. Write a for the exponent of 2 in n.
The first two cases force high powers of explicit odd primes. In the third case a
prime from the exact Fermat number occurs in the repeated part of n. The modular
sieves exclude whole odd-multiple classes of a in all three cases. In the first
case the finite support certificate gives an explicit upper bound on another repeated odd prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1


open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

lemma odd_multiple_factor {b d m : ℕ} (hd : m % (2 * d) = d) :
    b ^ d + 1 ∣ b ^ m + 1 := by
  have he : m = d * (2 * (m / (2 * d)) + 1) := by
    have hr := Nat.div_add_mod m (2 * d)
    rw [hd] at hr
    linarith
  have hf := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 (show Odd (2 * (m / (2*d)) + 1) from ⟨_, rfl⟩)
  rwa [one_pow, ← pow_mul, ← he] at hf

/-- Every odd divisor of the unitary sum of one prime power divides the perfect number. -/
lemma component_divisor {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d.Coprime 2)
    (h : d ∣ p ^ n.factorization p + 1) : d ∣ n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  apply hd.dvd_of_dvd_mul_left
  rw [← hs]
  exact (show d ∣ 1 + p ^ n.factorization p by simpa [add_comm] using h).trans
    (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩))

lemma required_divisor {n p d q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Coprime 2)
    (hqd : q ∣ p ^ d + 1) (he : n.factorization p % (2*d) = d) : q ∣ n :=
  component_divisor hn hp hpn hq (hqd.trans (odd_multiple_factor he))

lemma prime_gap {n q : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsq : ∀ z ∈ S, 25000 ≤ z)
    (hgap : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨
      q = 3967 ∨ q = 7933 ∨ q = 19423)
    (hq : q.Prime) (hlt : q < 25000)
    (hout : q ∉ ([2,3,5,7,19,31,223,607,3967,7933,19423] : List ℕ)) : ¬ q ∣ n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hout
  intro hqn
  have h2 : q ≠ 2 := by tauto
  have hsingle : ¬ q ^ 2 ∣ n := fun h => (hsq q ((hS q).mpr ⟨hq,h2,h⟩)).not_gt hlt
  exact hout (hgap q hq hqn hsingle (by omega))

lemma excluded_residue {n p q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Coprime 2)
    (hqd : q ∣ p ^ d + 1) (hqn : ¬ q ∣ n) : n.factorization p % (2*d) ≠ d :=
  fun he => hqn (required_divisor hn hp hpn hq hqd he)

lemma power_divides {n p k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hk : k ∣ n.factorization p) : p ^ k ∣ n := by
  exact Nat.pow_dvd_of_le_of_pow_dvd
    (Nat.le_of_dvd (hp.factorization_pos_of_dvd (sum_udiv_of_isUnitaryPerfect hn).1.ne' hpn) hk)
    (Nat.ordProj_dvd n p)
lemma lift_power_of_two {e d : ℕ} (hd : 0 < d) (h : d ∣ e) (hhalf : e % (2*d) ≠ d) :
    2*d ∣ e := by
  obtain ⟨u, hu⟩ := h
  rcases Nat.even_or_odd u with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact ⟨v, by rw [hu, hv]; ring⟩
  · exfalso
    apply hhalf
    have he : e = d + 2*d*v := by rw [hu, hv]; ring
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma valuation_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (ha : padicValNat 2 n % 32 = 16)
    (hb : ∀ q ∈ ([11,8681,17,257,1409,641] : List ℕ), ¬ q ∣ n) :
    65537 ^ 16 ∣ n ∧
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) := by
  have hF : 65537 ∣ n := required_divisor hn Nat.prime_two h2
    (by decide) (d := 16) (by decide) (by rwa [Nat.factorization_def _ Nat.prime_two])
  have block (d q : ℕ) (hmem : q ∈ ([11,8681,17,257,1409,641] : List ℕ))
      (hodd : q.Coprime 2) (hdiv : q ∣ 65537 ^ d + 1) :
      n.factorization 65537 % (2*d) ≠ d := fun h => hb q hmem (required_divisor hn (show Nat.Prime 65537 by norm_num) hF hodd hdiv h)
  have h1 := block 1 11 (by decide) (by decide) (by decide)
  have h2' := block 2 8681 (by decide) (by decide) (by decide)
  have h4 := block 4 17 (by decide) (by decide) (by decide)
  have h8 := block 8 257 (by decide) (by decide) (by decide)
  have h32 := block 32 1409 (by decide) (by decide) (by decide)
  have h64 := block 64 641 (by decide) (by decide) (by decide)
  have hx2 := lift_power_of_two (by decide) (one_dvd _) h1
  have hx4 := lift_power_of_two (by decide) hx2 h2'
  have hx8 := lift_power_of_two (by decide) hx4 h4
  have hx16 := lift_power_of_two (by decide) hx8 h8
  refine ⟨power_divides hn (by norm_num) hF hx16, ?_⟩
  by_cases hm : n.factorization 65537 % 32 = 16
  · exact Or.inl hm
  · have hx32 := lift_power_of_two (by decide) hx16 hm
    have hx64 := lift_power_of_two (by decide) hx32 h32
    exact Or.inr (lift_power_of_two (by decide) hx64 h64)

-- Lucas certificate adapted from @adammcarter, Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.
theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · rw [show 67280421310721 - 1 = 67280421310720 from by norm_num]
    reduce_mod_char
  · have e : 67280421310721 - 1 = [2 ^ 8, 5 ^ 1, 47 ^ 1, 373 ^ 1, 2998279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2 = 33640210655360 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 33640210655360 = ((67280421310720 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 5 = 13456084262144 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 13456084262144 = ((8348471219631 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 47 = 1431498325760 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 1431498325760 = ((29801263682154 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 373 = 180376464640 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 180376464640 = ((65541179653181 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2998279 = 22439680 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 22439680 = ((61150258807256 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide

lemma valuation_six {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (ha : padicValNat 2 n % 128 = 64)
    (hb : ∀ q ∈ ([109,13,17,9337,2617,13709,313] : List ℕ), ¬ q ∣ n) :
    67280421310721 ^ 8 ∣ n ∧ (274177 ^ 8 ∣ n ∨ 137089 ^ 8 ∣ n) := by
  have he : n.factorization 2 % (2 * 64) = 64 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have hlarge : 67280421310721 ∣ n :=
    required_divisor hn Nat.prime_two h2 (by decide) (by decide) he
  have hsmall : 274177 ∣ n := required_divisor hn Nat.prime_two h2 (by decide) (by decide) he
  have hA : Nat.Prime 274177 := by norm_num
  have hB : Nat.Prime 137089 := by norm_num
  have block {p d q : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hodd : q.Coprime 2)
      (hqd : q ∣ p ^ d + 1) (hmem : q ∈ ([109,13,17,9337,2617,13709,313] : List ℕ)) :
      n.factorization p % (2*d) ≠ d := excluded_residue hn hp hpn hodd hqd (hb q hmem)
  constructor
  · apply power_divides hn prime_67280421310721 hlarge
    have h1 := block (d := 1) (q := 109) prime_67280421310721 hlarge (by decide) (by decide) (by decide)
    have h2' := block (d := 2) (q := 13) prime_67280421310721 hlarge (by decide) (by decide) (by decide)
    have h4 := block (d := 4) (q := 17) prime_67280421310721 hlarge (by decide) (by decide) (by decide)
    have hx2 := lift_power_of_two (by decide) (one_dvd _) h1
    have hx4 := lift_power_of_two (by decide) hx2 h2'
    exact lift_power_of_two (by decide) hx4 h4
  · by_cases hodd : n.factorization 274177 % 2 = 1
    · right
      have hmid : 137089 ∣ n := required_divisor hn hA hsmall (by decide) (d := 1) (by decide) hodd
      apply power_divides hn hB hmid
      have h1 := block (d := 1) (q := 13709) hB hmid (by decide) (by decide) (by decide)
      have h2' := block (d := 2) (q := 109) hB hmid (by decide) (by decide) (by decide)
      have h4 := block (d := 4) (q := 313) hB hmid (by decide) (by decide) (by decide)
      have hx2 := lift_power_of_two (by decide) (one_dvd _) h1
      have hx4 := lift_power_of_two (by decide) hx2 h2'
      exact lift_power_of_two (by decide) hx4 h4
    · left
      apply power_divides hn hA hsmall
      have h2' := block (d := 2) (q := 9337) hA hsmall (by decide) (by decide) (by decide)
      have h4 := block (d := 4) (q := 2617) hA hsmall (by decide) (by decide) (by decide)
      have hx2 := lift_power_of_two (by decide) (one_dvd _) hodd
      have hx4 := lift_power_of_two (by decide) hx2 h2'
      exact lift_power_of_two (by decide) hx4 h4

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

/-- The exact power of two in the exponent selects a Fermat number before the odd cofactor enters.
A prime divisor congruent to 2 modulo 3 must occur among the repeated primes. -/
lemma high_fermat_factor {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 25000 ≤ z) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (ha : 128 ∣ padicValNat 2 n) (ha0 : padicValNat 2 n ≠ 0) :
    ∃ k t z : ℕ, 7 ≤ k ∧ Odd t ∧ padicValNat 2 n = 2 ^ k * t ∧ z ∈ S ∧
      z % 3 = 2 ∧ z ∣ Nat.fermatNumber k ∧ 2 ^ (k + 2) ∣ z - 1 := by
  obtain ⟨k,t,ht,he⟩ := Nat.exists_eq_two_pow_mul_odd ha0
  have hk : 7 ≤ k := by
    by_contra! hsmall
    obtain ⟨u,hu⟩ := ht
    rw [he, hu] at ha
    interval_cases k <;> norm_num at ha <;> omega
  have hF3 : Nat.fermatNumber k % 3 = 2 := by
    obtain ⟨i,hi⟩ : ∃ i, k = i + 1 := ⟨k-1, by omega⟩
    have hpow : (2 : ℕ) ^ 2 ^ k % 3 = 1 := by
      rw [hi, pow_succ', pow_mul, Nat.pow_mod]
      norm_num
    unfold Nat.fermatNumber
    omega
  obtain ⟨z,hzp,hzF,hz3⟩ := exists_prime_mod3 _ hF3
  obtain ⟨b,hb⟩ := Nat.fermat_primeFactors_one_lt k z (by omega) hzp hzF
  have hpow : 8 ≤ (2:ℕ) ^ (k+2) := le_trans (by decide : 8 ≤ (2:ℕ)^3)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hzbig : 5 < z := by
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb; exact hzp.ne_one hb
    have hbpos : 1 ≤ b := by omega
    have := Nat.mul_le_mul_right (2^(k+2)) hbpos
    simp only [one_mul] at this
    omega
  have hroot : z ∣ 2 ^ padicValNat 2 n + 1 := by
    have hmul := ht.nat_add_dvd_pow_add_pow ((2:ℕ) ^ 2 ^ k) 1
    rw [one_pow, ← pow_mul, ← he] at hmul
    exact hzF.trans hmul
  obtain ⟨K,K',P,hP,hK,-,-,E,hm⟩ := setup7 hn hS h2
  obtain ⟨-,hrootP,hsingle,-,-,-,-,-⟩ := facts hP hK E
  have hout (p : ℕ) (h : p < 25000) : p ∉ S := fun hs => absurd (hge p hs) (not_le.mpr h)
  have hfive : 5 ∈ P := (hm 5).mpr ⟨by norm_num,by decide,h5,hout 5 (by decide)⟩
  have hzS : z ∈ S := by
    by_contra hno
    have hzp' := hrootP z hzp (by omega) hno hroot
    have heq := hsingle 3 (by decide) (by decide) (hout 3 (by decide)) z hzp' 5 hfive
      (by omega : 3 ∣ z+1) (by decide)
    omega
  exact ⟨k,t,z,hk,ht,he,hzS,hz3,hzF,⟨b, by rw [hb, Nat.add_sub_cancel, mul_comm]⟩⟩

lemma divisor_from_residue {p b d : ℕ} (h : (b : ZMod p) ^ d = -1) :
    p ∣ b ^ d + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [h, neg_add_cancel]

/-- For an odd multiple of b, a forbidden factor of 2^(b*r)+1 excludes every odd
cofactor divisible by r, including arbitrarily large ones. -/
lemma exclude_odd_cofactor {n b r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hb : 0 < b) (ha : padicValNat 2 n % (2*b) = b) (hq : q.Coprime 2)
    (hdiv : q ∣ 2 ^ (b*r) + 1) (hqn : ¬ q ∣ n) : ¬ r ∣ padicValNat 2 n / b := by
  let a := padicValNat 2 n
  have he : a = b * (2 * (a / (2*b)) + 1) := by
    have hr := Nat.div_add_mod a (2*b)
    change a % (2*b) = b at ha
    rw [ha] at hr
    linarith
  have hquot : a / b = 2 * (a / (2*b)) + 1 := by
    conv_lhs => rw [he, Nat.mul_div_cancel_left _ hb]
  have hodd : Odd (a / b) := ⟨a / (2*b), hquot⟩
  intro hr
  change r ∣ a / b at hr
  obtain ⟨u,hu⟩ := hr
  have huodd : Odd u := (Nat.odd_mul.mp (hu ▸ hodd)).2
  have hfull : a = (b*r)*u := by calc
    a = b * (a / b) := he.trans (congrArg (b * ·) hquot.symm)
    _ = (b*r)*u := by rw [hu, Nat.mul_assoc]
  have hm := huodd.nat_add_dvd_pow_add_pow ((2:ℕ)^(b*r)) 1
  rw [one_pow, ← pow_mul, ← hfull] at hm
  exact hqn (component_divisor hn Nat.prime_two h2 hq (by
    rw [Nat.factorization_def _ Nat.prime_two]
    exact hdiv.trans hm))

lemma odd_part_16 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (ha : padicValNat 2 n % 32 = 16)
    (hb : ∀ q ∈ ([193,449,5441,5953,7873,2753] : List ℕ), ¬ q ∣ n) :
    ∀ d ∈ ([3,7,17,31,41,43] : List ℕ), ¬ d ∣ padicValNat 2 n / 16 := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_odd_cofactor hn h2 (by decide : 0 < 16) ha (q := 193)
      (by decide) (divisor_from_residue (by reduce_mod_char)) (hb 193 (by decide))
  · exact exclude_odd_cofactor hn h2 (by decide : 0 < 16) ha (q := 449)
      (by decide) (divisor_from_residue (by reduce_mod_char)) (hb 449 (by decide))
  · exact exclude_odd_cofactor hn h2 (by decide : 0 < 16) ha (q := 5441)
      (by decide) (divisor_from_residue (by reduce_mod_char)) (hb 5441 (by decide))
  · exact exclude_odd_cofactor hn h2 (by decide : 0 < 16) ha (q := 5953)
      (by decide) (divisor_from_residue (by reduce_mod_char)) (hb 5953 (by decide))
  · exact exclude_odd_cofactor hn h2 (by decide : 0 < 16) ha (q := 7873)
      (by decide) (divisor_from_residue (by reduce_mod_char)) (hb 7873 (by decide))
  · exact exclude_odd_cofactor hn h2 (by decide : 0 < 16) ha (q := 2753)
      (by decide) (divisor_from_residue (by reduce_mod_char)) (hb 2753 (by decide))

lemma odd_part_64 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (ha : padicValNat 2 n % 128 = 64)
    (hb : ∀ q ∈ ([769,3329,11777,7937] : List ℕ), ¬ q ∣ n) :
    ∀ d ∈ ([3,13,23,31] : List ℕ), ¬ d ∣ padicValNat 2 n / 64 := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact exclude_odd_cofactor hn h2 (by decide : 0 < 64) ha (q := 769)
      (by decide) (divisor_from_residue (by reduce_mod_char)) (hb 769 (by decide))
  · exact exclude_odd_cofactor hn h2 (by decide : 0 < 64) ha (q := 3329)
      (by decide) (divisor_from_residue (by reduce_mod_char)) (hb 3329 (by decide))
  · exact exclude_odd_cofactor hn h2 (by decide : 0 < 64) ha (q := 11777)
      (by decide) (divisor_from_residue (by reduce_mod_char)) (hb 11777 (by decide))
  · exact exclude_odd_cofactor hn h2 (by decide : 0 < 64) ha (q := 7937)
      (by decide) (divisor_from_residue (by reduce_mod_char)) (hb 7937 (by decide))

lemma odd_part_128 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (ha : padicValNat 2 n % 256 = 128)
    (hb : ∀ q ∈ ([10753,18433,7681,19457] : List ℕ), ¬ q ∣ n) :
    ∀ d ∈ ([7,9,15,19] : List ℕ), ¬ d ∣ padicValNat 2 n / 128 := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact exclude_odd_cofactor hn h2 (by decide : 0 < 128) ha (q := 10753)
      (by decide) (divisor_from_residue (by reduce_mod_char)) (hb 10753 (by decide))
  · exact exclude_odd_cofactor hn h2 (by decide : 0 < 128) ha (q := 18433)
      (by decide) (divisor_from_residue (by reduce_mod_char)) (hb 18433 (by decide))
  · exact exclude_odd_cofactor hn h2 (by decide : 0 < 128) ha (q := 7681)
      (by decide) (divisor_from_residue (by reduce_mod_char)) (hb 7681 (by decide))
  · exact exclude_odd_cofactor hn h2 (by decide : 0 < 128) ha (q := 19457)
      (by decide) (divisor_from_residue (by reduce_mod_char)) (hb 19457 (by decide))

lemma two_repeated {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hlarge : 67280421310721 ^ 8 ∣ n) (hsmall : 274177 ^ 8 ∣ n ∨ 137089 ^ 8 ∣ n) :
    2 ≤ S.card := by
  have mem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpow : p ^ 8 ∣ n) : p ∈ S :=
    (hS p).mpr ⟨hp, hp2, Nat.pow_dvd_of_le_of_pow_dvd (by decide : 2 ≤ 8) hpow⟩
  have hL := mem prime_67280421310721 (by decide) hlarge
  rcases hsmall with h | h
  · exact Finset.one_lt_card.mpr ⟨274177, mem (by norm_num) (by decide) h, 67280421310721, hL, by decide⟩
  · exact Finset.one_lt_card.mpr ⟨137089, mem (by norm_num) (by decide) h, 67280421310721, hL, by decide⟩

lemma budget_without_fermat {S : Finset ℕ} (hmem : 65537 ∈ S)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001/5000) :
    ∏ z ∈ S.erase 65537, (1 + 5 / (z : ℚ)) ≤ 5001/5000 / (1 + 5/(65537:ℚ)) := by
  apply (le_div_iff₀ (by norm_num : (0:ℚ) < 1 + 5/65537)).mpr
  rw [mul_comm]
  have h := (Finset.mul_prod_erase S (fun z : ℕ => 1 + 5/(z:ℚ)) hmem).le.trans hthin
  norm_num only [Nat.cast_ofNat] at h ⊢
  exact h

/- The singleton exclusion uses the supplier-forest bound of @computerfreak97
(LeftToSolve note 201774). It classifies every additional simple prime through
one billion, checks the attainable divisor ratios, and bounds all larger prime
factors. The finite computation is checked by the kernel. -/
lemma no_second_source {n p d r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hpr : p ≠ r) (hr : r.Prime) (hrn : r ∣ n)
    (hrsq : ¬ r^2 ∣ n) (hc : (s^2).Coprime 2) (hsr : s ∣ 1+r)
    (hssq : ¬ s^2 ∣ n) (hdiv : s ∣ p^d + 1) :
    n.factorization p % (2*d) ≠ d := by
  intro he
  obtain ⟨hpos,hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod
  have her : n.factorization r = 1 := by
    have hle := mt (hr.pow_dvd_iff_le_factorization hpos.ne').mpr hrsq
    have hge := hr.factorization_pos_of_dvd hpos.ne' hrn
    omega
  have hds : s ∣ 1 + p ^ n.factorization p := by
    rw [add_comm]
    exact hdiv.trans (odd_multiple_factor he)
  have hs : ({p,r} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,hpos.ne'⟩, Nat.mem_primeFactors.mpr ⟨hr,hrn,hpos.ne'⟩⟩
  have hsub := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1+x^n.factorization x) hs
  rw [Finset.prod_insert (by simpa using hpr), Finset.prod_singleton, her, pow_one, hprod] at hsub
  apply hssq
  apply hc.dvd_of_dvd_mul_left
  simpa only [pow_two] using (Nat.mul_dvd_mul hds hsr).trans hsub

namespace Window1052

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (smooth_recip)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18 (prod_one_add_le_inv_one_sub)

/-- The product of the geometric series at 2, 65537 and the other primes stays
below 2.1 whenever the reciprocal sum of the other primes is at most a billionth. -/
lemma extraEuler (E : Finset ℕ) (ep : ∀ r ∈ E, r.Prime) (et : 2 ∉ E) (ez : 65537 ∉ E)
    (mass : ∑ r ∈ E, 1/(r:ℚ) ≤ 1/1000000000) :
    (∏ r ∈ insert 2 (insert 65537 E), (r:ℚ)/((r:ℚ)-1)) ≤ 21/10 := by
  have pos (r : ℕ) (hr : r∈E) : (1:ℚ)<r := by exact_mod_cast (ep r hr).one_lt
  have per (r : ℕ) (hr : r∈E) : 1/((r:ℚ)-1) ≤ 2*(1/(r:ℚ)) := by
    have h : (2:ℚ) ≤ r := by exact_mod_cast (ep r hr).two_le
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  have sum : (∑ r ∈ E, 1/((r:ℚ)-1)) ≤ 2/1000000000 := by
    have h := Finset.sum_le_sum per
    rw [←Finset.mul_sum] at h
    linarith
  have prod := prod_one_add_le_inv_one_sub E (fun r => 1/((r:ℚ)-1))
    (fun r hr => one_div_nonneg.mpr (sub_nonneg.mpr (pos r hr).le)) (by linarith)
  have up : (∏r∈E,(r:ℚ)/((r:ℚ)-1)) ≤ 1/(1-2/1000000000) := by
    calc
      _ = ∏r∈E,(1+1/((r:ℚ)-1)) := by
        apply Finset.prod_congr rfl
        intro r hr
        have h := pos r hr
        field_simp [show (r:ℚ)-1 ≠ 0 by linarith]
        ring
      _ ≤ _ := prod.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  rw [Finset.prod_insert (by simp [et] : 2 ∉ insert 65537 E), Finset.prod_insert ez]
  norm_num at up ⊢
  linarith

/-- Assign each exceptional leaf to one of its large repeated divisors. For
a fixed divisor t, the quotients (p+1)/t are distinct smooth numbers. -/
theorem additionalCharge (T E : Finset ℕ) (ep : ∀ r ∈ E, r.Prime)
    (et : 2 ∉ E) (ez : 65537 ∉ E)
    (mass : ∑ r ∈ E, 1/(r:ℚ) ≤ 1/1000000000)
    (hit : ∀ p ∈ T, ∃ t ∈ E, t ∣ p+1)
    (smooth : ∀ p ∈ T, ∀ q : ℕ, q.Prime → q ∣ p+1 → q ∈ insert 2 (insert 65537 E)) :
    ∑ p ∈ T, 2/((p:ℚ)+1) ≤ (21/5)*(1/1000000000) := by
  classical
  let f (p : ℕ) := if hp : p∈T then (hit p hp).choose else 1
  have hf (p : ℕ) (hp : p ∈ T) : f p ∈ E ∧ f p ∣ p+1 := by simpa [f,hp] using (hit p hp).choose_spec
  let N := insert 2 (insert 65537 E)
  have nprime (r : ℕ) (hr : r ∈ N) : r.Prime := by
    rcases Finset.mem_insert.mp hr with h|h
    · subst r; decide
    rcases Finset.mem_insert.mp h with h|h
    · subst r; norm_num
    · exact ep r h
  have fiber (t : ℕ) (ht : t ∈ E) :
      (∑p∈T.filter (fun p => f p=t), 2/((p:ℚ)+1)) ≤ (21/5)*(1/(t:ℚ)) := by
    let F := T.filter (fun p => f p=t)
    let v := fun p : ℕ => (p+1)/t
    have ht0 := (ep t ht).pos
    have eq (p : ℕ) (hp : p∈F) : t*v p=p+1 := by
      obtain ⟨hpT,he⟩ := Finset.mem_filter.mp hp
      have hd := (hf p hpT).2
      rw [he] at hd
      exact Nat.mul_div_cancel' hd
    have inj : Set.InjOn v F := by
      intro p hp q hq hv
      have he := congrArg (t*·) hv
      simpa [eq p hp,eq q hq] using he
    have vu (u : ℕ) (hu : u∈F.image v) : u≠0 ∧ ∀ r : ℕ, r.Prime → r∣u → r∈N := by
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
      have he := eq p hp
      constructor
      · intro h; rw [h,mul_zero] at he; omega
      · intro r hr hd
        exact smooth p (Finset.mem_filter.mp hp).1 r hr (he ▸ dvd_mul_of_dvd_right hd t)
    have sm := (smooth_recip N nprime _ vu).trans (extraEuler E ep et ez mass)
    have heq (p : ℕ) (hp : p ∈ F) : 2/((p:ℚ)+1) = (2/(t:ℚ))*(1/(v p:ℚ)) := by
      have eql : (t:ℚ)*(v p:ℚ)=(p:ℚ)+1 := by exact_mod_cast eq p hp
      rw [←eql]; ring
    change (∑p∈F, _) ≤ _
    calc
      _ = (2/(t:ℚ))*∑u∈F.image v, 1/(u:ℚ) := by
        rw [Finset.sum_image inj,Finset.mul_sum]
        exact Finset.sum_congr rfl heq
      _ ≤ (2/(t:ℚ))*(21/10) := mul_le_mul_of_nonneg_left sm (by positivity)
      _ = _ := by ring
  rw [← Finset.sum_fiberwise_of_maps_to (g:=f) (t:=E) (fun p hp => (hf p hp).1)]
  calc
    _ ≤ ∑t∈E,(21/5)*(1/(t:ℚ)) := Finset.sum_le_sum fiber
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left mass (by norm_num)



/-- The supplier-forest estimate of @computerfreak97 (note 201774). -/
theorem forestLeafBound (P I : Finset ℕ) (sub : I⊆P) (g : ℕ→ℕ)
    (members : ∀p∈P,2≤p) (child : ∀p∈I,g p∈P) (inj : Set.InjOn g I)
    (twice : ∀p∈I,2*g p≤p+1) {b : ℚ} (mass : ∑p∈P\I,2/((p:ℚ)+1)≤b) (small : b<1) :
    (∏p∈P,((p:ℚ)+1)/p)*(1-b)≤1 := by
  let wt (p : ℕ) : ℚ := ((p:ℚ)+1)/p
  let pot (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
  let cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  let charge (p : ℕ) : ℚ := 2/((p:ℚ)+1)

  have wtPot {p : ℕ} (hp : 2 ≤ p) : wt p*pot p=cap p := by
    have pos : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
    simp only [wt,pot,cap]
    field_simp
  have supplierStep {c p : ℕ} (hc : 2 ≤ c) (sup : 2*c≤p+1) : cap p≤pot c := by
    have hh : 2 ≤ p := by omega
    have pc : (1:ℚ)<c := by exact_mod_cast (show 1<c by omega)
    have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
    have h : 2*(c:ℚ)≤(p:ℚ)+1 := by exact_mod_cast sup
    apply (div_le_div_iff₀ (by linarith : 0<(p:ℚ)-1) (by linarith : 0<(c:ℚ)-1)).mpr
    nlinarith
  have oneLePot {p : ℕ} (hp : 2≤p) : 1≤pot p := by
    have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
    exact (le_div_iff₀ (by linarith : 0<(p:ℚ)-1)).mpr (by linarith)
  have capNonnegative {p : ℕ} (hp : 2≤p) : 0≤cap p := by
    have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
    unfold cap
    exact div_nonneg (by positivity) (by linarith)
  have forestBound (P I : Finset ℕ) (sub : I⊆P) (g : ℕ→ℕ)
      (members : ∀p∈P,2≤p) (child : ∀p∈I,g p∈P) (inj : Set.InjOn g I)
      (twice : ∀p∈I,2*g p≤p+1) :
      ∏p∈P,wt p ≤ ∏p∈P\I,cap p := by
    classical
    have eq : ∏p∈P,wt p*pot p = (∏p∈P,wt p)*(∏p∈P,pot p) := Finset.prod_mul_distrib
    have subProd : ∏p∈I,pot (g p) ≤ ∏p∈P,pot p := by
      rw [←Finset.prod_image inj]
      apply Finset.prod_le_prod_of_subset_of_one_le
      · intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        exact child p hp
      · intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        exact (oneLePot (members _ (child p hp))).trans' zero_le_one
      · intro p hp _
        exact oneLePot (members p hp)
    have up : ∏p∈I,cap p ≤ ∏p∈I,pot (g p) := Finset.prod_le_prod
      (fun p hp=>capNonnegative (members p (sub hp))) (fun p hp=>supplierStep (members _ (child p hp)) (twice p hp))
    have tpos : 0<∏p∈P,pot p := Finset.prod_pos (fun p hp=>zero_lt_one.trans_le (oneLePot (members p hp)))
    have lpos : 0≤∏p∈P\I,cap p := Finset.prod_nonneg (fun p hp=>capNonnegative (members _ (Finset.mem_sdiff.mp hp).1))
    apply (mul_le_mul_iff_left₀ tpos).mp
    calc
      _ = ∏p∈P,cap p := by rw [←eq];exact Finset.prod_congr rfl (fun p hp=>wtPot (members p hp))
      _ = (∏p∈P\I,cap p)*(∏p∈I,cap p) := (Finset.prod_sdiff sub).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (up.trans subProd) lpos

  have complementProduct (T : Finset ℕ) (v : ℕ→ℚ)
      (nn : ∀x∈T,0≤v x) (ub : ∀x∈T,v x≤1) :
      1-∑x∈T,v x≤∏x∈T,(1-v x) := by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih =>
      have cond := ih (fun i hi=>nn i (Finset.mem_insert_of_mem hi)) (fun i hi=>ub i (Finset.mem_insert_of_mem hi))
      have u := ub x (Finset.mem_insert_self ..)
      have n := nn x (Finset.mem_insert_self ..)
      have sum := Finset.sum_nonneg (s:=T) (fun i hi=>nn i (Finset.mem_insert_of_mem hi))
      have bound := mul_le_mul_of_nonneg_left cond (sub_nonneg.mpr u)
      rw [Finset.sum_insert hx,Finset.prod_insert hx]
      nlinarith [mul_nonneg n sum]

  have leafBound (P I : Finset ℕ) (sub : I⊆P) (g : ℕ→ℕ)
      (members : ∀p∈P,2≤p) (child : ∀p∈I,g p∈P) (inj : Set.InjOn g I)
      (twice : ∀p∈I,2*g p≤p+1) {b : ℚ} (mass : ∑p∈P\I,charge p≤b) (small : b<1) :
      (∏p∈P,wt p)*(1-b)≤1 := by
    let T:=P\I
    have hin {p} (hp : p∈T) : 2≤p := members p (Finset.mem_sdiff.mp hp).1
    have low (p) (hp:p∈T) : 0≤charge p := by unfold charge;positivity
    have high (p) (hp:p∈T) : charge p≤1 := by
      have pp : (2:ℚ)≤p := by exact_mod_cast hin hp
      exact (div_le_one (by positivity : 0<(p:ℚ)+1)).mpr (by linarith)
    have inv (p) (hp:p∈T) : cap p*(1-charge p)=1 := by
      have pp : (2:ℚ)≤p := by exact_mod_cast hin hp
      unfold cap charge
      field_simp [show (p:ℚ)-1≠0 by linarith,show (p:ℚ)+1≠0 by linarith]
      ring
    have denom := complementProduct T charge low high
    have hleft : 1-b≤∏p∈T,(1-charge p) := by change (∑p∈T,charge p)≤b at mass;linarith
    have cp : 0≤∏p∈T,cap p := Finset.prod_nonneg (fun p hp=>capNonnegative (hin hp))
    calc
      _ ≤ (∏p∈T,cap p)*(1-b) := mul_le_mul_of_nonneg_right (forestBound P I sub g members child inj twice) (by linarith)
      _ ≤ (∏p∈T,cap p)*(∏p∈T,(1-charge p)) := mul_le_mul_of_nonneg_left hleft cp
      _ = 1 := by rw [←Finset.prod_mul_distrib];exact Finset.prod_eq_one inv

  exact leafBound P I sub g members child inj twice mass small


/-- A finite selection of nonnegative terms is bounded by the geometric series. -/
lemma finiteGeom (S : Finset ℕ) {x : ℚ} (hx : 0 ≤ x) (h1 : x < 1) :
    ∑ i ∈ S, x^i ≤ 1/(1-x) := by
  let N := S.sup id + 1
  have sub : S ⊆ Finset.range N := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi))
  have ble : ∑ i ∈ S, x^i ≤ ∑ i ∈ Finset.range N, x^i :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pow_nonneg hx i)
  have identity (m : ℕ) : (∑ i ∈ Finset.range m, x^i)*(1-x) = 1-x^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,add_mul,ih,pow_succ]; ring
  apply ble.trans
  apply (le_div_iff₀ (by linarith : 0 < 1-x)).mpr
  rw [identity]
  linarith [pow_nonneg hx N]

/-- Every finite selection of distinct pairs is bounded by the product of the
two geometric series, even if the selection is not a full rectangle. -/
lemma pairGeom (F : Finset (ℕ × ℕ)) {x y : ℚ} (hx : 0≤x) (hx1 : x<1)
    (hy : 0≤y) (hy1 : y<1) :
    ∑ ij ∈ F, x^ij.1*y^ij.2 ≤ (1/(1-x))*(1/(1-y)) := by
  let A := F.image Prod.fst
  let B := F.image Prod.snd
  have hs : F ⊆ A ×ˢ B := by
    intro t ht
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht,Finset.mem_image_of_mem _ ht⟩
  have bound := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun ij : ℕ×ℕ => x^ij.1*y^ij.2)
    hs (fun ij _ _ => mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _))
  apply bound.trans
  calc
    _ = (∑ i ∈ A, x^i)*(∑ j ∈ B, y^j) := by rw [Finset.sum_product,Finset.sum_mul]; simp [Finset.mul_sum]
    _ ≤ _ := mul_le_mul (finiteGeom A hx hx1) (finiteGeom B hy hy1)
      (Finset.sum_nonneg (fun _ _ => pow_nonneg hy _)) (by positivity)

/-- Sum all shifts above a pair of lower exponent limits. A number determines
at most one point of each shifted rectangle, which is what permits this bound. -/
lemma rectangleCharge (T : Finset ℕ) (v : ℕ → ℕ × ℕ) (a b : ℕ)
    (shape : ∀ p ∈ T, p+1 = 2^(v p).1 * 65537^(v p).2)
    (minimum : ∀ p ∈ T, a ≤ (v p).1 ∧ b ≤ (v p).2) :
    ∑ p ∈ T, (2/((p:ℚ)+1)) ≤ (2/((2:ℚ)^a*65537^b))*(2*(65537/65536)) := by
  let f := fun p : ℕ => ((v p).1-a, (v p).2-b)
  have inj : Set.InjOn f T := by
    intro p hp q hq eq
    have h1 := congrArg Prod.fst eq
    have h2 := congrArg Prod.snd eq
    change (v p).1-a=(v q).1-a at h1
    change (v p).2-b=(v q).2-b at h2
    obtain ⟨hp1,hp2⟩ := minimum p hp
    obtain ⟨hq1,hq2⟩ := minimum q hq
    have e1 : (v p).1=(v q).1 := by omega
    have e2 : (v p).2=(v q).2 := by omega
    have sp := shape p hp
    rw [e1,e2,← shape q hq] at sp
    omega
  have term (p : ℕ) (hp : p ∈ T) : (2/((p:ℚ)+1)) =
      (2/((2:ℚ)^a*65537^b))*((1/2:ℚ)^(f p).1*(1/65537:ℚ)^(f p).2) := by
    have base : (p:ℚ)+1=(2:ℚ)^(v p).1*65537^(v p).2 := by exact_mod_cast shape p hp
    obtain ⟨h1,h2⟩ := minimum p hp
    have e1 : (2:ℚ)^(v p).1=2^a*2^(f p).1 := by rw [←pow_add]; congr 1; dsimp [f]; omega
    have e2 : (65537:ℚ)^(v p).2=65537^b*65537^(f p).2 := by rw [←pow_add]; congr 1; dsimp [f]; omega
    rw [base,e1,e2]
    simp only [one_div,inv_pow]
    ring
  calc
    _ = (2/((2:ℚ)^a*65537^b)) *
        ∑ ij ∈ T.image f, (1/2:ℚ)^ij.1 * (1/65537:ℚ)^ij.2 := by
      rw [Finset.sum_image inj, Finset.mul_sum]
      exact Finset.sum_congr rfl term
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := pairGeom (T.image f) (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num : (1/2:ℚ)<1)
        (by norm_num : (0:ℚ) ≤ 1/65537) (by norm_num : (1/65537:ℚ)<1)
      norm_num at h ⊢
      exact h

/-- All pure leaves beyond one billion have total charge below nine billionths. -/
theorem pureCharge (T : Finset ℕ) (big : ∀ p ∈ T, 1000000000 < p)
    (shape : ∀ p ∈ T, ∃ i j : ℕ, 1 ≤ i ∧ p+1=2^i*65537^j) :
    ∑ p ∈ T, (2/((p:ℚ)+1)) ≤ 9/1000000000 := by
  classical
  let v (p : ℕ) : ℕ × ℕ :=
    if hp : p ∈ T then ((shape p hp).choose,(shape p hp).choose_spec.choose) else (0,0)
  have hv (p : ℕ) (hp : p ∈ T) : 1 ≤ (v p).1 ∧ p+1 = 2^(v p).1 * 65537^(v p).2 := by
    dsimp only [v]
    rw [dif_pos hp]
    exact (shape p hp).choose_spec.choose_spec
  let A := T.filter (fun p => (v p).2 = 0)
  let U := T.filter (fun p => ¬ (v p).2 = 0)
  let B := U.filter (fun p => (v p).2 = 1)
  let C := U.filter (fun p => ¬ (v p).2 = 1)
  have sa : A ⊆ T := Finset.filter_subset _ _
  have su : U ⊆ T := Finset.filter_subset _ _
  have sb : B ⊆ T := (Finset.filter_subset _ _).trans su
  have sc : C ⊆ T := (Finset.filter_subset _ _).trans su
  have ba := rectangleCharge A v 30 0 (fun p hp => (hv p (sa hp)).2) (by
    intro p hp
    refine ⟨?_,Nat.zero_le _⟩
    have he := (hv p (sa hp)).2
    rw [(Finset.mem_filter.mp hp).2,pow_zero,mul_one] at he
    have hb := big p (sa hp)
    by_contra! h
    have hu : (2:ℕ)^(v p).1 ≤ 2^29 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hu
    omega)
  have bb := rectangleCharge B v 14 1 (fun p hp => (hv p (sb hp)).2) (by
    intro p hp
    have h1 := (Finset.mem_filter.mp hp).2
    change (v p).2=1 at h1
    refine ⟨?_,h1.ge⟩
    have he := (hv p (sb hp)).2
    rw [h1,pow_one] at he
    have hbig := big p (sb hp)
    by_contra! h
    have hu : (2:ℕ)^(v p).1 ≤ 2^13 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hu
    omega)
  have bc := rectangleCharge C v 1 2 (fun p hp => (hv p (sc hp)).2) (by
    intro p hp
    have h := Finset.mem_filter.mp hp
    have h' := Finset.mem_filter.mp h.1
    have h0 : (v p).2 ≠ 0 := h'.2
    have h1 : (v p).2 ≠ 1 := h.2
    exact ⟨(hv p (sc hp)).1, by omega⟩)
  have splitA : (∑ p ∈ A, (2/((p:ℚ)+1)))+(∑ p ∈ U, (2/((p:ℚ)+1)))=∑ p ∈ T, (2/((p:ℚ)+1)) :=
    Finset.sum_filter_add_sum_filter_not T _ (fun p : ℕ => 2/((p:ℚ)+1))
  have splitB : (∑ p ∈ B, (2/((p:ℚ)+1)))+(∑ p ∈ C, (2/((p:ℚ)+1)))=∑ p ∈ U, (2/((p:ℚ)+1)) :=
    Finset.sum_filter_add_sum_filter_not U _ (fun p : ℕ => 2/((p:ℚ)+1))
  rw [← splitA,← splitB]
  exact (add_le_add ba (add_le_add bb bc)).trans (by norm_num)

lemma coreRatioValue : (∏ p ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ).toFinset,
    (1+1/(p:ℚ))) = 68719476736/34360432957 := by
  change (∏ p ∈ ({3,5,7,19,31,223,607,3967,7933,19423} : Finset ℕ), (1+1/(p:ℚ))) = _
  norm_num [Finset.prod_insert]

/-- The numerical exclusion only needs containment, prime-factor closure, and the
uniqueness of the simple factor used by two successors. -/
theorem numericalExclusion (X : Finset ℕ) (sub : X ⊆ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] : List ℕ).toFinset)
    (clash : ∀ {p q r : ℕ}, p ∈ X → p ≠ q → r.Prime → r ≠ 2 → r ≠ 65537 →
      r ∣ p+1 → r ∣ q+1 → q ∉ X)
    (requiresChild : ∀ {p r : ℕ}, r ∉ X → r ∈ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] : List ℕ) → r.Prime →
      r ≠ 2 → r ≠ 65537 → r ∣ p+1 → p ∉ X) :
    ¬ ((50001007:ℚ)/50000000 ≤ ∏p∈X,(1+1/(p:ℚ)) ∧
       (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368) := by
  let candidates : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
  let weight (p : ℕ) : ℚ := 1+1/(p:ℚ)
  let ratio (X : Finset ℕ) : ℚ := ∏ p ∈ X, weight p
  have ratioDef (X : Finset ℕ) : ratio X = ∏ p ∈ X, weight p := rfl

  let upperGap : ℚ := 34360432957/34359738368
  let lowerGap : ℚ := 50001007/50000000

  let listRatio (L : List ℕ) : ℚ := L.foldr (fun p rest => weight p * rest) 1
  have listRatioNil : listRatio [] = 1 := rfl
  have listRatioCons (p : ℕ) (ps : List ℕ) : listRatio (p::ps) = weight p * listRatio ps := rfl

  have ratio_list {L : List ℕ} (nd : L.Nodup) : ratio L.toFinset = listRatio L := by
    induction L with
    | nil => simp [ratio,listRatioNil]
    | cons p ps ih =>
      obtain ⟨h,nd⟩ := List.nodup_cons.mp nd
      have hmem : p ∉ ps.toFinset := by simpa using h
      change ∏ q ∈ (p :: ps).toFinset, weight q = _
      rw [List.toFinset_cons, Finset.prod_insert hmem, ← ratioDef, ih nd, listRatioCons]

  have weight_ge_one (p : ℕ) : 1 ≤ weight p := by
    unfold weight
    have h : 0 ≤ 1/(p:ℚ) := by positivity
    linarith

  have ratio_mono {X Y : Finset ℕ} (h : X ⊆ Y) : ratio X ≤ ratio Y :=
    Finset.prod_le_prod_of_subset_of_one_le h (fun i _ => le_trans zero_le_one (weight_ge_one i))
      (fun i _ _ => weight_ge_one i)

  change ¬ (lowerGap ≤ ratio X ∧ ratio X ≤ upperGap)
  rintro ⟨hlo,hhi⟩
  have tooHigh (yes : List ℕ) (known : ∀ p ∈ yes, p ∈ X) (nd : yes.Nodup)
      (gt : upperGap < listRatio yes) : False := by
    rw [← ratio_list nd] at gt
    exact (not_lt_of_ge ((ratio_mono (show yes.toFinset ⊆ X from
      fun p hp => known p (List.mem_toFinset.mp hp))).trans hhi)) gt
  have tooLow (no available : List ℕ) (absent : ∀ p ∈ no, p ∉ X)
      (tab : candidates.toFinset \ no.toFinset = available.toFinset) (nd : available.Nodup)
      (lt : listRatio available < lowerGap) : False := by
    rw [← ratio_list nd, ← tab] at lt
    exact (not_lt_of_ge (hlo.trans (ratio_mono (show X ⊆ candidates.toFinset \ no.toFinset from
      fun p hp => Finset.mem_sdiff.mpr ⟨sub hp,fun h => absent p (List.mem_toFinset.mp h) hp⟩)))) lt
  by_cases m63463 : 63463 ∈ X
  · by_cases m131071 : 131071 ∈ X
    · exact tooHigh [63463,131071] (by simp [m63463, m131071]) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,upperGap])
    · by_cases m155383 : 155383 ∈ X
      · exact tooHigh [63463,155383] (by simp [m63463, m155383]) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,upperGap])
      · by_cases m262147 : 262147 ∈ X
        · by_cases m524287 : 524287 ∈ X
          · exact tooHigh [63463,262147,524287] (by simp [m63463, m262147, m524287]) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,upperGap])
          · have m1015423 : 1015423 ∉ X := clash (r:=7933) m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573 ∉ X := requiresChild m524287 (by decide) (by norm_num) (by decide) (by decide) (by decide)
            have m4194271 : 4194271 ∉ X := requiresChild m131071 (by decide) (by norm_num) (by decide) (by decide) (by decide)
            exact tooLow [131071,155383,524287,1015423,1048573,4194271] [63463,262147,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m131071, m155383, m524287, m1015423, m1048573, m4194271]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
        · by_cases m524287 : 524287 ∈ X
          · have m1015423 : 1015423 ∉ X := clash (r:=7933) m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
            exact tooLow [131071,155383,262147,1015423] [63463,524287,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m131071, m155383, m262147, m1015423]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
          · exact tooLow [131071,155383,262147,524287] [63463,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m131071, m155383, m262147, m524287]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
  · by_cases m131071 : 131071 ∈ X
    · by_cases m155383 : 155383 ∈ X
      · by_cases m262147 : 262147 ∈ X
        · by_cases m524287 : 524287 ∈ X
          · by_cases m1015423 : 1015423 ∈ X
            · exact tooHigh [131071,155383,262147,524287,1015423] (by simp [m131071, m155383, m262147, m524287, m1015423]) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,upperGap])
            · by_cases m1048573 : 1048573 ∈ X
              · exact tooHigh [131071,155383,262147,524287,1048573] (by simp [m131071, m155383, m262147, m524287, m1048573]) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,upperGap])
              · by_cases m4194271 : 4194271 ∈ X
                · have m8123383 : 8123383 ∉ X := requiresChild m1015423 (by decide) (by norm_num) (by decide) (by decide) (by decide)
                  have m8662657 : 8662657 ∉ X := clash (r:=19423) m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183 ∈ X
                  · have m17325313 : 17325313 ∉ X := requiresChild m8662657 (by decide) (by norm_num) (by decide) (by decide) (by decide)
                    by_cases m33554167 : 33554167 ∈ X
                    · have m67108351 : 67108351 ∉ X := clash (r:=131071) m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
                      by_cases m116916223 : 116916223 ∈ X
                      · have m116917561 : 116917561 ∉ X := clash (r:=223) m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
                        exact tooLow [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561] [131071,155383,262147,524287,4194271,16777183,33554167,116916223,277205023,536866807,554410111,636452863] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m67108351, m116917561]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
                      · exact tooLow [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223] [131071,155383,262147,524287,4194271,16777183,33554167,116917561,277205023,536866807,554410111,636452863] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m67108351, m116916223]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
                    · exact tooLow [63463,1015423,1048573,8123383,8662657,17325313,33554167] [131071,155383,262147,524287,4194271,16777183,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m33554167]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
                  · have m17325313 : 17325313 ∉ X := requiresChild m8662657 (by decide) (by norm_num) (by decide) (by decide) (by decide)
                    exact tooLow [63463,1015423,1048573,8123383,8662657,16777183,17325313] [131071,155383,262147,524287,4194271,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m16777183, m17325313]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
                · have m8123383 : 8123383 ∉ X := requiresChild m1015423 (by decide) (by norm_num) (by decide) (by decide) (by decide)
                  exact tooLow [63463,1015423,1048573,4194271,8123383] [131071,155383,262147,524287,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m63463, m1015423, m1048573, m4194271, m8123383]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
          · by_cases m1015423 : 1015423 ∈ X
            · have m1048573 : 1048573 ∉ X := requiresChild m524287 (by decide) (by norm_num) (by decide) (by decide) (by decide)
              exact tooLow [63463,524287,1048573] [131071,155383,262147,1015423,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m63463, m524287, m1048573]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
            · exact tooLow [63463,524287,1015423] [131071,155383,262147,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m63463, m524287, m1015423]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
        · exact tooLow [63463,262147] [131071,155383,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m63463, m262147]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
      · exact tooLow [63463,155383] [131071,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m63463, m155383]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
    · exact tooLow [63463,131071] [155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m63463, m131071]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])



/-- One factor of the existing product bound already limits the cardinality
of the entire set when any one repeated prime is known. -/
theorem card_at_member {S : Finset ℕ} {z : ℕ} (hz : z ∈ S)
    (admissible : ∀ p ∈ S, S.card + 3 ≤ p)
    (budget : (∏ p ∈ S, ((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097) :
    2101*S.card + 6299 ≤ 4*z := by
  let f := fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-2-S.card)
  have den (p : ℕ) (hp : p ∈ S) : 0 < (p:ℚ)-2-S.card := by
    have hh : (S.card:ℚ)+3 ≤ p := by exact_mod_cast admissible p hp
    linarith
  have unit (p : ℕ) (hp : p ∈ S) : 1 ≤ f p := by
    apply (one_le_div (den p hp)).mpr
    have hs : (0:ℚ) ≤ S.card := Nat.cast_nonneg _
    linarith
  have one : ({z} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hz
  have part := Finset.prod_le_prod_of_subset_of_one_le (f:=f) one
    (fun p hp => zero_le_one.trans (unit p (one hp))) (fun p hp _ => unit p hp)
  rw [Finset.prod_singleton] at part
  have rel : f z ≤ (2101:ℚ)/2097 := part.trans budget
  have mul := (div_le_div_iff₀ (den z hz) (by norm_num : (0:ℚ)<2097)).mp rel
  exact_mod_cast (by linarith : 2101*(S.card:ℚ)+6299 ≤ 4*z)

theorem card_fixed {S : Finset ℕ} (hz : 65537 ∈ S)
    (admissible : ∀ p ∈ S, S.card + 3 ≤ p)
    (budget : (∏ p ∈ S, ((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097) :
    S.card ≤ 121 := by
  have h := card_at_member hz admissible budget
  omega


theorem small_from_mass (T : Finset ℕ)
    (mass : (1:ℚ)/1000000000 < ∑ p ∈ T, 1/(p:ℚ)) :
    ∃ r ∈ T, r < 1000000000*T.card := by
  have nonempty : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at mass
    norm_num at mass
  have ck : (0:ℚ) < T.card := by exact_mod_cast Finset.card_pos.mpr nonempty
  by_contra! noneSmall
  have per (p : ℕ) (hp : p∈T) : 1/(p:ℚ) ≤ 1/(1000000000*(T.card:ℚ)) := by
    apply one_div_le_one_div_of_le (mul_pos (by norm_num) ck)
    exact_mod_cast noneSmall p hp
  have upper := Finset.sum_le_sum per
  simp only [Finset.sum_const,nsmul_eq_mul] at upper
  have eq : (T.card:ℚ)*(1/(1000000000*(T.card:ℚ))) = 1/1000000000 := by
    field_simp [ck.ne']
  linarith


/-- Each further repeated prime must fit alongside 65537 in the thin-product budget. -/
theorem otherPrimeFloor {S : Finset ℕ} {p : ℕ} (hz : 65537 ∈ S) (hp : p ∈ S)
    (ne : p ≠ 65537) (positive : 0 < p)
    (thin : (∏r∈S,(1+5/(r:ℚ))) ≤ 5001/5000) : 40422 ≤ p := by
  let f (r : ℕ) : ℚ := 1+5/(r:ℚ)
  have one (r : ℕ) : 1 ≤ f r := le_add_of_nonneg_right (div_nonneg (by norm_num) (Nat.cast_nonneg _))
  have incl : ({p,65537}:Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hp,hz⟩
  have part := Finset.prod_le_prod_of_subset_of_one_le (f:=f) incl
    (fun r _ => zero_le_one.trans (one r)) (fun r _ _ => one r)
  have both := part.trans thin
  rw [Finset.prod_insert (by simpa using ne),Finset.prod_singleton] at both
  change (1+5/(p:ℚ))*(1+5/65537) ≤ 5001/5000 at both
  have pos : (0:ℚ) < p := by exact_mod_cast positive
  have step := (le_div_iff₀ (by norm_num : (0:ℚ)<1+5/65537)).mpr both
  have h : 5/(p:ℚ) ≤ (5001/5000)/(1+5/65537)-1 := by linarith
  have hc := (div_le_iff₀ pos).mp h
  norm_num at hc
  have le : (327710:ℚ)*5000 ≤ 40537*p := by linarith [hc]
  have hn : 327710*5000 ≤ 40537*p := by exact_mod_cast le
  omega

/-- Under the parent budget there are at most 121 repeated odd primes. The
lower bound on the mass of the remaining primes gives an explicit upper
bound for one of them in terms of the actual cardinality. -/
theorem additionalPrimeBounds {S : Finset ℕ} (hz : 65537 ∈ S)
    (primes : ∀ p ∈ S, p.Prime)
    (thin : (∏ r ∈ S, (1+5/(r:ℚ))) ≤ 5001/5000)
    (admissible : ∀ p ∈ S, S.card+3 ≤ p)
    (budget : (∏ p ∈ S, ((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (mass : (1:ℚ)/1000000000 < ∑ p ∈ S.erase 65537, 1/(p:ℚ)) :
    2 ≤ S.card ∧ S.card ≤ 121 ∧
    ∃ p ∈ S, p ≠ 65537 ∧ 40423 ≤ p ∧ p < 1000000000*(S.card-1) ∧ p < 120000000000 := by
  obtain ⟨p,hp,bound⟩ := small_from_mass (S.erase 65537) mass
  rw [Finset.card_erase_of_mem hz] at bound
  obtain ⟨ne,inS⟩ := Finset.mem_erase.mp hp
  have card := card_fixed hz admissible budget
  have lo := otherPrimeFloor hz inS ne (primes p inS).pos thin
  have odd := (primes p inS).eq_two_or_odd
  exact ⟨by omega,card,p,inS,ne,by omega,bound,by omega⟩

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4500 in
theorem otherRepeatedMass {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) (hz : 65537 ∈ S)
    (hcore : ∀ t ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ), t ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (gap : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q^2 ∣ n → q < 49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423) :
    (1:ℚ)/1000000000 < ∑ q ∈ S.erase 65537, 1/(q:ℚ) := by
  classical
  by_contra! mass
  let E := S.erase 65537
  have eData (r : ℕ) (hr : r ∈ E) : r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n :=
    (hS r).mp (Finset.mem_erase.mp hr).2
  have et : 2 ∉ E := fun h => (eData 2 h).2.1 rfl
  have ez : 65537 ∉ E := Finset.notMem_erase _ _
  have huge (r : ℕ) (hr : r ∈ E) : 1000000000 < r := by
    have sq := (eData r hr).1
    have pos : (0:ℚ)<r := by exact_mod_cast sq.pos
    have h : 1/(r:ℚ) ≤ ∑ t ∈ E, 1/(t:ℚ) :=
      Finset.single_le_sum (f:=fun t : ℕ => 1/(t:ℚ)) (fun t _ => div_nonneg zero_le_one (Nat.cast_nonneg t)) hr
    have u := (div_le_div_iff₀ pos (by norm_num : (0:ℚ)<1000000000)).mp (h.trans mass)
    have lo : 1000000000 ≤ r := by exact_mod_cast (by linarith : (1000000000:ℚ) ≤ r)
    have ne : r ≠ 1000000000 := by rintro rfl; norm_num at sq
    omega

  let wt (p : ℕ) : ℚ := ((p:ℚ)+1)/p
  let charge (p : ℕ) : ℚ := 2/((p:ℚ)+1)

  let core : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423]
  let slots : List ℕ := [223,7933,19423]
  let candidates : List ℕ :=
    [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,
     16777183,17325313,33554167,67108351,116916223,116917561,277205023,
     536866807,554410111,636452863]
  let bases : List ℕ := slots ++ 65537 :: candidates
  let testDivisors : List ℕ :=
    [5,7,11,13,17,19,23,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,
     229,233,373,839,991,2017,2693,3079]

  let Branch (n : ℕ) : Prop :=
    Erdos1052.IsUnitaryPerfect n ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 65537 → q ≤ 1000000000 → ¬q^2 ∣ n) ∧
    (∀ t ∈ core, t ∣ n) ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → ¬q^2 ∣ n → q < 49468 → q ∈ core)

  let Simple (n q : ℕ) : Prop := q.Prime ∧ q ≠ 2 ∧ (q ≠ 65537 ∧ ¬q^2 ∣ n) ∧ q ∣ n

  have coreData : ∀ t ∈ core, t.Prime ∧ t ≠ 2 ∧ t ≠ 65537 ∧ t ≤ 19423 := by
    intro t ht
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with h|h|h|h|h|h|h|h|h|h <;> subst t <;> norm_num

  have coreSimple {n t : ℕ} (b : Branch n) (ht : t ∈ core) : Simple n t :=
    by
    obtain ⟨pr,odd,ne,small⟩ := coreData t ht
    exact ⟨pr,odd,⟨ne,b.2.1 t pr odd ne (by clear * - small; omega)⟩,b.2.2.1 t ht⟩

  have simpleExponent {n q : ℕ} (b : Branch n) (h : Simple n q) : n.factorization q = 1 := by
    obtain ⟨hq,_,⟨_,sq⟩,hd⟩ := h
    have hn := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect b.1).1.ne'
    have lo := hq.factorization_pos_of_dvd hn hd
    have hi := mt (hq.pow_dvd_iff_le_factorization hn).mpr sq
    omega

  have oddCoprime {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) : q.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm)).symm

  have successor {n p d : ℕ} (b : Branch n) (hp : Simple n p)
      (hc : d.Coprime 2) (hd : d ∣ p+1) : d ∣ n :=
    component_divisor b.1 hp.1 hp.2.2.2 hc (by simpa [simpleExponent b hp] using hd)

  have uniqueConsumer {n r p q : ℕ} (b : Branch n) (hr : r.Prime)
      (h2 : r ≠ 2) (sq : ¬r^2 ∣ n) (hp : Simple n p) (hq : Simple n q)
      (dp : r ∣ p+1) (dq : r ∣ q+1) : p = q := by
    by_contra ne
    have no := no_second_source b.1 hp.1 hp.2.2.2 ne hq.1 hq.2.2.2
      hq.2.2.1.2 ((oddCoprime hr h2).pow_left 2)
      (by rwa [add_comm]) sq (d:=1) (by simpa only [pow_one] using dp)
    exact no (by simp [simpleExponent b hp])

  /- The primes outside the core are 1 modulo 3 because 5 already supplies 3. -/
  have residue {n p : ℕ} (b : Branch n) (hp : Simple n p) (lo : 49467 < p) : p % 3 = 1 := by
    have hnd : ¬ 3 ∣ p := by
      intro hd
      have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.1).mp hd
      omega
    have hnd' : ¬ 3 ∣ p+1 := by
      intro hd
      have h := uniqueConsumer b Nat.prime_three (by decide) (b.2.1 3 Nat.prime_three (by decide) (by decide) (by decide)) hp
        (coreSimple b (show 5 ∈ core by decide)) hd (by decide)
      omega
    omega

  let subsetProducts (limit : ℕ) (L : List ℕ) : List ℕ :=
    L.foldr (fun q rest => rest ++ ((rest.map (q * ·)).filter (· ≤ limit))) [1]
  have subNil (limit : ℕ) : subsetProducts limit [] = [1] := rfl
  have subCons (limit q : ℕ) (qs : List ℕ) : subsetProducts limit (q::qs) =
      subsetProducts limit qs ++ (((subsetProducts limit qs).map (q * ·)).filter (· ≤ limit)) := rfl

  have product_mem {L : List ℕ} {T : Finset ℕ} {limit : ℕ}
      (allowed : ∀ x ∈ T, x ∈ L) (pos : ∀ x ∈ T, 0 < x) (cap : ∏ x ∈ T, x ≤ limit) :
      (∏ x ∈ T, x) ∈ subsetProducts limit L := by
    induction L generalizing T with
    | nil =>
      have ht : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => List.not_mem_nil (allowed x hx))
      simp [ht,subNil]
    | cons q qs ih =>
      rw [subCons, List.mem_append]
      by_cases hq : q ∈ T
      · right
        have allow : ∀ x ∈ T.erase q, x ∈ qs := by
          intro x hx
          exact (List.mem_cons.mp (allowed x (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
        have eq := Finset.mul_prod_erase T (fun x : ℕ => x) hq
        have le : (∏ x ∈ T.erase q, x) ≤ ∏ x ∈ T, x := by
          rw [← eq]
          exact Nat.le_mul_of_pos_left _ (pos q hq)
        refine List.mem_filter.mpr ⟨?_, by simpa using cap⟩
        exact List.mem_map.mpr ⟨_, ih allow (fun x hx => pos x (Finset.mem_erase.mp hx).2) (le.trans cap),eq⟩
      · left
        exact ih (fun x hx => (List.mem_cons.mp (allowed x hx)).resolve_left (fun e => hq (e ▸ hx))) pos cap

  let oddProducts : List ℕ :=
    [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,
     8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,63463,
     65537,19423,7933,154082659,223,233831779,226439329,116916001,58458781,
     34650409,29228833,14152249,14614751,4331329,1769059]

  have productTable : subsetProducts 500000000 bases = oddProducts := by
    have h0 : subsetProducts 500000000 [] = [1] := rfl
    have h1 : subsetProducts 500000000 [636452863] = [1] := by
      rw [subCons,h0]
      decide
    have h2 : subsetProducts 500000000 [554410111,636452863] = [1] := by
      rw [subCons,h1]
      decide
    have h3 : subsetProducts 500000000 [536866807,554410111,636452863] = [1] := by
      rw [subCons,h2]
      decide
    have h4 : subsetProducts 500000000 [277205023,536866807,554410111,636452863] = [1,277205023] := by
      rw [subCons,h3]
      decide
    have h5 : subsetProducts 500000000 [116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561] := by
      rw [subCons,h4]
      decide
    have h6 : subsetProducts 500000000 [116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223] := by
      rw [subCons,h5]
      decide
    have h7 : subsetProducts 500000000 [67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351] := by
      rw [subCons,h6]
      decide
    have h8 : subsetProducts 500000000 [33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167] := by
      rw [subCons,h7]
      decide
    have h9 : subsetProducts 500000000 [17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313] := by
      rw [subCons,h8]
      decide
    have h10 : subsetProducts 500000000 [16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183] := by
      rw [subCons,h9]
      decide
    have h11 : subsetProducts 500000000 [8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657] := by
      rw [subCons,h10]
      decide
    have h12 : subsetProducts 500000000 [8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383] := by
      rw [subCons,h11]
      decide
    have h13 : subsetProducts 500000000 [4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271] := by
      rw [subCons,h12]
      decide
    have h14 : subsetProducts 500000000 [1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573] := by
      rw [subCons,h13]
      decide
    have h15 : subsetProducts 500000000 [1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423] := by
      rw [subCons,h14]
      decide
    have h16 : subsetProducts 500000000 [524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287] := by
      rw [subCons,h15]
      decide
    have h17 : subsetProducts 500000000 [262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147] := by
      rw [subCons,h16]
      decide
    have h18 : subsetProducts 500000000 [155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383] := by
      rw [subCons,h17]
      decide
    have h19 : subsetProducts 500000000 [131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071] := by
      rw [subCons,h18]
      decide
    have h20 : subsetProducts 500000000 [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,63463] := by
      rw [subCons,h19]
      decide
    have h21 : subsetProducts 500000000 [65537,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,63463,65537] := by
      rw [subCons,h20]
      decide
    have h22 : subsetProducts 500000000 [19423,65537,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,63463,65537,19423] := by
      rw [subCons,h21]
      decide
    have h23 : subsetProducts 500000000 [7933,19423,65537,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,63463,65537,19423,7933,154082659] := by
      rw [subCons,h22]
      decide
    have h24 : subsetProducts 500000000 [223,7933,19423,65537,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,63463,65537,19423,7933,154082659,223,233831779,226439329,116916001,58458781,34650409,29228833,14152249,14614751,4331329,1769059] := by
      rw [subCons,h23]
      decide
    exact h24

  let coveredRow (u : ℕ) : Prop := ∀ k ∈ List.range 30,
      let p := 2^k*u-1
      0 < k → 49467 < p → p ≤ 1000000000 → p%3=1 →
      p ∈ candidates ∨ ∃ d ∈ testDivisors, 1<d ∧ d<p ∧ d∣p

  let checkEntry (k u : ℕ) : Bool :=
    let p := 2^k*u-1
    if k = 0 ∨ p ≤ 49467 ∨ 1000000000 < p ∨ p%3 ≠ 1 then true
    else if p ∈ candidates then true
    else testDivisors.any fun d => decide (1 < d ∧ d < p ∧ p % d = 0)

  let checkRow (u : ℕ) : Bool := (List.range 30).all fun k => checkEntry k u

  have rowSound {u : ℕ} (ok : checkRow u = true) : coveredRow u := by
    intro k hk
    dsimp only
    intro pos lo hi mod
    have val : checkEntry k u = true := List.all_eq_true.mp ok k hk
    unfold checkEntry at val
    dsimp only at val
    rw [if_neg (by omega)] at val
    by_cases mem : 2^k*u-1 ∈ candidates
    · exact Or.inl mem
    · rw [if_neg mem] at val
      obtain ⟨d,hd,h⟩ := List.any_eq_true.mp val
      have h' := of_decide_eq_true h
      exact Or.inr ⟨d,hd,h'.1,h'.2.1,Nat.dvd_of_mod_eq_zero h'.2.2⟩

  have coverTable : ∀ u ∈ oddProducts, coveredRow u := by
    intro u hu
    apply rowSound
    simp only [oddProducts,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide

  have spent : ∀ r ∈ core, r ∉ slots → ∃ t ∈ core, r ∣ t+1 := by
    intro r hr free
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h <;> subst r
    · exact ⟨5,by decide,by decide⟩
    · exact ⟨19,by decide,by decide⟩
    · exact ⟨223,by decide,by decide⟩
    · exact ⟨607,by decide,by decide⟩
    · exact ⟨3967,by decide,by decide⟩
    · exact (free (by decide)).elim
    · exact ⟨19423,by decide,by decide⟩
    · exact ⟨7933,by decide,by decide⟩
    · exact (free (by decide)).elim
    · exact (free (by decide)).elim

  /- Every additional simple prime through one billion is one of twenty explicit primes. -/
  have supportBound {n : ℕ} (b : Branch n) (p : ℕ) (hp : Simple n p) (cap : p ≤ 1000000000) :
      p ∈ core ∨ p ∈ candidates := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases small : p < 49468
      · exact Or.inl (b.2.2.2 p hp.1 hp.2.1 hp.2.2.2 hp.2.2.1.2 small)
      right
      let u := (p+1)/2
      let k := u.factorization 2
      let m := u / 2^k
      have hop := hp.1.eq_two_or_odd.resolve_left hp.2.1
      have hu : 2*u = p+1 := by dsimp [u]; omega
      have hu0 : 0 < u := by omega
      have hfac : 2^k*m = u := Nat.ordProj_mul_ordCompl_eq_self u 2
      have hm2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hu0.ne'
      have hmu : m ∣ u := Nat.ordCompl_dvd u 2
      have hm0 : 0 < m := by
        apply Nat.pos_of_ne_zero
        intro h0
        rw [h0,mul_zero] at hfac
        exact hu0.ne' hfac.symm
      have hmle := Nat.le_of_dvd hu0 hmu
      have hshift : m ∣ p+1 := hmu.trans (hu ▸ dvd_mul_left u 2)
      have hsq : Squarefree m := by
        apply Nat.squarefree_iff_prime_squarefree.mpr
        intro r hr hd
        have h2 : r ≠ 2 := fun he => hm2 (he ▸ ((dvd_mul_right r r).trans hd))
        by_cases hz : r = 65537
        · subst r
          have hl := Nat.le_of_dvd hm0 hd
          norm_num at hl
          clear * - hl cap hu hmle
          omega
        have hrm := (dvd_mul_right r r).trans hd
        have hl := Nat.le_of_dvd hm0 hrm
        exact b.2.1 r hr h2 hz (by clear * - hl hmle hu cap; omega) (successor b hp ((oddCoprime hr h2).pow_left 2)
          (by simpa [pow_two] using hd.trans hshift))
      have allow (r : ℕ) (hrm : r ∈ m.primeFactors) : r ∈ bases := by
        obtain ⟨hr,hd,-⟩ := Nat.mem_primeFactors.mp hrm
        have h2 : r ≠ 2 := fun he => hm2 (he ▸ hd)
        have rshift := hd.trans hshift
        by_cases hz : r=65537
        · simp [bases,hz]
        have hl := Nat.le_of_dvd hm0 hd
        have rsq := b.2.1 r hr h2 hz (by clear * - hl hmle hu cap; omega)
        have hrn : Simple n r := ⟨hr,h2,⟨hz,rsq⟩,successor b hp (oddCoprime hr h2) rshift⟩
        rcases ih r (by clear * - hu hmle hl small; omega) hrn (by clear * - hu hmle hl cap; omega) with hc|hc
        · have openSlot : r ∈ slots := by
            by_contra h
            obtain ⟨t,ht,hrt⟩ := spent r hc h
            have eq := uniqueConsumer b hr h2 rsq hp (coreSimple b ht) rshift hrt
            have smallt := (coreData t ht).2.2.2
            clear * - eq small smallt
            omega
          exact List.mem_append_left _ openSlot
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc)
      have eq := Nat.prod_primeFactors_of_squarefree hsq
      have bound : ∏ r ∈ m.primeFactors, r ≤ 500000000 := by rw [eq]; clear * - hu cap hmle; omega
      have memProd := product_mem (L:=bases) allow (fun r hr => (Nat.mem_primeFactors.mp hr).1.pos) bound
      rw [productTable,eq] at memProd
      have hm : m ∈ oddProducts := memProd
      have hk : k+1 < 30 := by
        by_contra! hl
        have he : (2:ℕ)^29 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
        have hpu := Nat.le_of_dvd hu0 (show 2^k ∣ u from ⟨m,hfac.symm⟩)
        norm_num at he
        clear * - hu cap he hpu
        omega
      have form : 2^(k+1)*m-1 = p := by rw [pow_succ',mul_assoc,hfac,hu]; omega
      have tab := coverTable m hm (k+1) (List.mem_range.mpr hk)
      dsimp only at tab
      rw [form] at tab
      rcases tab (by omega) (by omega) cap (residue b hp (by omega)) with hc|⟨d,_,hd1,hdp,hd⟩
      · exact hc
      · rcases (Nat.dvd_prime hp.1).mp hd with h|h <;> omega

  let weight (p : ℕ) : ℚ := 1+1/(p:ℚ)
  let ratio (X : Finset ℕ) : ℚ := ∏ p ∈ X, weight p
  have ratioDef (X : Finset ℕ) : ratio X = ∏ p ∈ X, weight p := rfl

  let upperGap : ℚ := 34360432957/34359738368
  let lowerGap : ℚ := 50001007/50000000

  have weight_ge_one (p : ℕ) : 1 ≤ weight p := by
    unfold weight
    have h : 0 ≤ 1/(p:ℚ) := by positivity
    linarith

  have ratio_mono {X Y : Finset ℕ} (h : X ⊆ Y) : ratio X ≤ ratio Y :=
    Finset.prod_le_prod_of_subset_of_one_le h (fun i _ => le_trans zero_le_one (weight_ge_one i))
      (fun i _ _ => weight_ge_one i)

  /- The admissible subsets cannot meet the interval forced by a small tail.
  Each numerical leaf compares a product of exact rational numbers. -/
  have candidateData : ∀ p ∈ candidates, 49467 < p ∧ p ≤ 1000000000 ∧ p ≠ 65537 := by
    intro p hp
    simp only [candidates,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p <;> decide

  have finiteGap {n : ℕ} (b : Branch n) (X : Finset ℕ)
      (sub : X ⊆ candidates.toFinset) (real : ∀ p ∈ X, Simple n p)
      (completeX : ∀ p ∈ candidates, Simple n p → p ∈ X) :
      ¬ (lowerGap ≤ ratio X ∧ ratio X ≤ upperGap) := by
    rintro ⟨hlo,hhi⟩
    have clash {p q r : ℕ} (hp : p ∈ X) (hne : p ≠ q) (hr : r.Prime)
        (h2 : r ≠ 2) (hz : r ≠ 65537) (dp : r ∣ p+1) (dq : r ∣ q+1) : q ∉ X := by
      intro hq
      have cap := (candidateData p (List.mem_toFinset.mp (sub hp))).2.1
      have ps := real p hp
      have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le hr h2 ps.1 ps.2.1 dp
      exact hne (uniqueConsumer b hr h2 (b.2.1 r hr h2 hz (by clear * - le cap; omega)) ps (real q hq) dp dq)
    have requiresChild {p r : ℕ} (no : r ∉ X) (rs : r ∈ candidates) (hr : r.Prime)
        (h2 : r ≠ 2) (hz : r ≠ 65537) (dr : r ∣ p+1) : p ∉ X :=
      fun hp => no (completeX r rs ⟨hr,h2,⟨hz,b.2.1 r hr h2 hz (candidateData r rs).2.1⟩,successor b (real p hp) (oddCoprime hr h2) dr⟩)
    exact (numericalExclusion X sub clash requiresChild) ⟨hlo,hhi⟩

  let large (n : ℕ) := n.primeFactors.filter (fun p => 1000000000 < p ∧ ¬p^2 ∣ n)
  let pool := (core ++ candidates).toFinset

  have largeData {n p : ℕ} (hp : p ∈ large n) : Simple n p ∧ 1000000000 < p := by
    obtain ⟨hmem,hbig,hsq⟩ := Finset.mem_filter.mp hp
    change 1000000000 < p at hbig
    obtain ⟨hprime,hd,-⟩ := Nat.mem_primeFactors.mp hmem
    exact ⟨⟨hprime,by omega,⟨by omega,hsq⟩,hd⟩,hbig⟩

  have hpos {n : ℕ} (b : Branch n) : 0 < n :=
    (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect b.1).1

  have memLarge {n p : ℕ} (b : Branch n) (hp : Simple n p) (big : 1000000000 < p) :
      p ∈ large n := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp.1,hp.2.2.2,(hpos b).ne'⟩,big,hp.2.2.1.2⟩

  let HasChild (n : ℕ) (S : Finset ℕ) (p : ℕ) : Prop := ∃ r ∈ S, Simple n r ∧ r ∣ p+1

  let childPick (n : ℕ) (S : Finset ℕ) (p : ℕ) : ℕ := by
    classical
    exact if h : HasChild n S p then h.choose else 0

  have childSpec {n p : ℕ} {S : Finset ℕ} (h : HasChild n S p) :
      childPick n S p ∈ S ∧ Simple n (childPick n S p) ∧ childPick n S p ∣ p+1 := by
    classical
    unfold childPick
    rw [dif_pos h]
    exact h.choose_spec

  have sameChild {n p q : ℕ} {S : Finset ℕ} (b : Branch n) (hp : Simple n p) (hq : Simple n q)
      (cs : HasChild n S p) (ct : HasChild n S q) (eq : childPick n S p = childPick n S q) : p=q := by
    obtain ⟨_,hr,hd⟩ := childSpec cs
    apply uniqueConsumer b hr.1 hr.2.1 hr.2.2.1.2 hp hq hd
    rw [eq]
    exact (childSpec ct).2.2

  have pureShape {n p : ℕ} (b : Branch n) (hp : Simple n p)
      (no : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 65537 → ¬r ∣ p+1) :
      ∃ i j : ℕ, 1 ≤ i ∧ p+1=2^i*65537^j := by
    let u := (p+1)/2
    let k := u.factorization 2
    let m := u / 2^k
    have hop := hp.1.eq_two_or_odd.resolve_left hp.2.1
    have hu : 2*u=p+1 := by dsimp [u]; omega
    have hu0 : 0 < u := by omega
    have fac : 2^k*m=u := Nat.ordProj_mul_ordCompl_eq_self u 2
    have hm2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hu0.ne'
    have mpos : m ≠ 0 := by
      intro hm
      rw [hm,mul_zero] at fac
      exact hu0.ne' fac.symm
    have hshift : m ∣ p+1 := (Nat.ordCompl_dvd u 2).trans (hu ▸ dvd_mul_left u 2)
    have primePower : m = 65537 ^ m.primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd mpos
      intro r hr hd
      by_contra hz
      have h2 : r≠2 := fun e => hm2 (e ▸ hd)
      have hs := hd.trans hshift
      exact no r hr h2 hz hs
    refine ⟨k+1, m.primeFactorsList.length, by omega, ?_⟩
    calc
      p+1 = 2^(k+1)*m := by rw [pow_succ',mul_assoc,fac,hu]
      _ = _ := congrArg (fun x => 2^(k+1)*x) primePower

  /- The full product over all the large simple factors is at most the
  reciprocal of 1 - 73.5/10^9. This bound is uniform in the exponents and in n. -/
  have tailBound (b : Branch n) :
      ratio (large n) * (1-735/10000000000) ≤ 1 := by
    classical
    let P := large n
    let I := P.filter (HasChild n P)
    let L := P \ I
    let K := L.filter (HasChild n pool)
    let H := L \ K
    have sI : I ⊆ P := Finset.filter_subset _ _
    have sL : L ⊆ P := Finset.sdiff_subset
    have sK : K ⊆ L := Finset.filter_subset _ _
    have sH : H ⊆ L := Finset.sdiff_subset
    have big (p : ℕ) (hp : p ∈ P) := (largeData hp).2
    have real (p : ℕ) (hp : p ∈ P) := (largeData hp).1
    have ic (p : ℕ) (hp : p ∈ I) : HasChild n P p := (Finset.mem_filter.mp hp).2
    have kc (p : ℕ) (hp : p ∈ K) : HasChild n pool p := (Finset.mem_filter.mp hp).2
    have smallCard : K.card ≤ 30 := by
      have : pool.card = 30 := by decide
      rw [← this]
      exact Finset.card_le_card_of_injOn (childPick n pool) (fun p hp => (childSpec (kc p hp)).1)
        (fun p hp q hq eq => sameChild b (real p (sL (sK hp))) (real q (sL (sK hq))) (kc p hp) (kc q hq) eq)
    have kcBound : ∑ p ∈ K, charge p ≤ 60/1000000000 := by
      have per (p : ℕ) (hp : p ∈ K) : charge p ≤ 2/1000000000 := by
        have hb : (1000000000:ℚ) < p := by exact_mod_cast big p (sL (sK hp))
        unfold charge
        apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
        linarith
      calc
        _ ≤ ∑ _p ∈ K, (2/1000000000:ℚ) := Finset.sum_le_sum per
        _ = (K.card:ℚ)*(2/1000000000) := by simp
        _ ≤ _ := by have hh : (K.card:ℚ) ≤ 30 := by exact_mod_cast smallCard
                    linarith
    have noSimple (p : ℕ) (hp : p ∈ H) (r : ℕ) (hr : Simple n r) (hd : r ∣ p+1) : False := by
      obtain ⟨hpL,hpK⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpP,hpI⟩ := Finset.mem_sdiff.mp hpL

      by_cases high : 1000000000 < r
      · exact hpI (Finset.mem_filter.mpr ⟨hpP,r,memLarge b hr high,hr,hd⟩)
      have cover := supportBound b r hr (Nat.le_of_not_gt high)
      have inpool : r ∈ pool := List.mem_toFinset.mpr (List.mem_append.mpr cover)
      exact hpK (Finset.mem_filter.mpr ⟨hpL,r,inpool,hr,hd⟩)
    let J := H.filter (fun p => ∃ t ∈ E, t ∣ p+1)
    let G := H.filter (fun p => ¬ ∃ t ∈ E, t ∣ p+1)
    have allowed (p : ℕ) (hp : p ∈ H) (r : ℕ) (hr : r.Prime) (hd : r ∣ p+1) :
        r ∈ insert 2 (insert 65537 E) := by
      by_cases h2 : r=2
      · exact Finset.mem_insert.mpr (Or.inl h2)
      by_cases hz : r=65537
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hz))
      have rn := successor b (real p (sL (sH hp))) (oddCoprime hr h2) hd
      have sq : r^2 ∣ n := by
        by_contra neg
        exact noSimple p hp r ⟨hr,h2,⟨hz,neg⟩,rn⟩ hd
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz,(hS r).mpr ⟨hr,h2,sq⟩⟩))
    have jc := additionalCharge J E (fun t ht => (eData t ht).1) et ez mass
      (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp => allowed p (Finset.mem_filter.mp hp).1)
    have gc := pureCharge G (fun p hp => big p (sL (sH (Finset.mem_filter.mp hp).1))) (by
      intro p hp
      obtain ⟨hpH,hpJ⟩ := Finset.mem_filter.mp hp
      apply pureShape b (real p (sL (sH hpH)))
      intro r hr h2 hz hd
      have hh := allowed p hpH r hr hd
      have he := (Finset.mem_insert.mp ((Finset.mem_insert.mp hh).resolve_left h2)).resolve_left hz
      exact hpJ ⟨r,he,hd⟩)
    have split : (∑p∈J,charge p)+(∑p∈G,charge p)=∑p∈H,charge p :=
      Finset.sum_filter_add_sum_filter_not H _ charge
    change (∑p∈J,charge p) ≤ _ at jc
    change (∑p∈G,charge p) ≤ _ at gc
    have tot : ∑ p ∈ L, charge p ≤ 735/10000000000 := by
      have eq : (∑p∈H,charge p)+(∑p∈K,charge p)=∑p∈L,charge p := Finset.sum_sdiff sK
      linarith
    have f := forestLeafBound P I sI (childPick n P) (fun p hp => (real p hp).1.two_le)
      (fun p hp => (childSpec (ic p hp)).1)
      (fun p hp q hq eq => sameChild b (real p (sI hp)) (real q (sI hq)) (ic p hp) (ic q hq) eq)
      (fun p hp =>
        let h := childSpec (ic p hp)
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le h.2.1.1 h.2.1.2.1
          (real p (sI hp)).1 (real p (sI hp)).2.1 h.2.2) tot (by norm_num)
    have weights : ratio P = ∏ p ∈ P, wt p := by
      apply Finset.prod_congr rfl
      intro p hp
      have h : (p:ℚ) ≠ 0 := by exact_mod_cast (real p hp).1.ne_zero
      unfold weight wt
      field_simp
    change ratio P * _ ≤ _
    rw [weights]
    exact f

  let component (n p : ℕ) : ℚ := 1+1/(p:ℚ)^n.factorization p

  have unitBalance {n : ℕ} (b : Branch n) : ∏ p ∈ n.primeFactors, component n p = 2 := by
    have hn : (n:ℚ) ≠ 0 := by exact_mod_cast (hpos b).ne'
    have num : ∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p) = 2*n := by
      exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul b.1
    have den : ∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p = n := by
      exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_primeFactors_pow_self (hpos b).ne'
    calc
      _ = ∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p := by
        apply Finset.prod_congr rfl
        intro p hp
        have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
        unfold component
        field_simp
        ring
      _ = _ := by rw [Finset.prod_div_distrib,num,den]; field_simp

  have coreRatio : ratio core.toFinset = 68719476736/34360432957 := coreRatioValue

  have compMonotone {n p : ℕ} {e : ℕ} (hp : 2 ≤ p) (he : e ≤ n.factorization p) :
      component n p ≤ 1 + 1/(p:ℚ)^e := by
    have oneP : (1:ℚ) ≤ p := by exact_mod_cast (by omega : 1≤p)
    have pos : (0:ℚ)<p := by linarith
    apply add_le_add (le_refl (1:ℚ))
    exact one_div_le_one_div_of_le (pow_pos pos _) (pow_le_pow_right₀ oneP he)

  /- The exact divisor sum contradicts the assumed small reciprocal mass. -/
  have noSmallMass (b : Branch n) (ha : 48 ≤ n.factorization 2)
      (hz : 2 ≤ n.factorization 65537) : False := by
    classical
    let X := candidates.toFinset.filter (· ∈ n.primeFactors)
    let C := core.toFinset
    let P := large n
    have modX (p : ℕ) (hp : p ∈ X) := candidateData p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
    have realX (p : ℕ) (hp : p ∈ X) : Simple n p := by
      obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).2
      obtain ⟨lo,_,ne⟩ := modX p hp
      exact ⟨hq,by omega,⟨ne,b.2.1 p hq (by omega) ne (modX p hp).2.1⟩,hd⟩
    have allX (p : ℕ) (hp : p ∈ candidates) (h : Simple n p) : p ∈ X :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp,Nat.mem_primeFactors.mpr ⟨h.1,h.2.2.2,(hpos b).ne'⟩⟩
    have dXP : Disjoint X P := Finset.disjoint_left.mpr (fun p hx hP =>
      (Nat.not_lt_of_ge (modX p hx).2.1) (largeData hP).2)
    have dC : Disjoint C (X∪P) := by
      apply Finset.disjoint_left.mpr
      intro p hc hxp
      have h := (coreData p (List.mem_toFinset.mp hc)).2.2.2
      rcases Finset.mem_union.mp hxp with hx|hP
      · have := (modX p hx).1; omega
      · have := (largeData hP).2; omega
    have justSimple {p : ℕ} (hp : p ∈ C ∪ (X ∪ P)) : Simple n p := by
      rcases Finset.mem_union.mp hp with h|h
      · exact coreSimple b (List.mem_toFinset.mp h)
      rcases Finset.mem_union.mp h with h|h
      · exact realX p h
      · exact (largeData h).1
    have zprime : Nat.Prime 65537 := by norm_num
    have zmem : 65537 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨zprime,Nat.dvd_of_factorization_pos (by clear * - hz; omega : n.factorization 65537 ≠ 0),(hpos b).ne'⟩
    have tmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (by clear * - ha; omega : n.factorization 2 ≠ 0),(hpos b).ne'⟩
    have sEq : n.primeFactors = insert 2 (insert 65537 (E ∪ (C ∪ (X ∪ P)))) := by
      ext p
      simp only [Finset.mem_insert]
      constructor
      · intro hp
        by_cases h2 : p = 2
        · exact Or.inl h2
        by_cases h65537 : p = 65537
        · exact Or.inr (Or.inl h65537)
        apply Or.inr; apply Or.inr
        obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hp
        by_cases sq : p^2 ∣ n
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h65537,(hS p).mpr ⟨hq,h2,sq⟩⟩)
        apply Finset.mem_union_right
        have sim : Simple n p := ⟨hq,h2,⟨h65537,sq⟩,hd⟩
        by_cases high : 1000000000 < p
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (memLarge b sim high))
        rcases supportBound b p sim (Nat.le_of_not_gt high) with hc|hx
        · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hc)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (allX p hx sim))
      · rintro (rfl|rfl|h)
        · exact tmem
        · exact zmem
        rcases Finset.mem_union.mp h with he|h
        · have h := eData p he
          exact Nat.mem_primeFactors.mpr ⟨h.1,(dvd_pow_self p (by decide : 2 ≠ 0)).trans h.2.2,(hpos b).ne'⟩
        have h := justSimple h
        exact Nat.mem_primeFactors.mpr ⟨h.1,h.2.2.2,(hpos b).ne'⟩
    have znew : 65537 ∉ E ∪ (C ∪ (X ∪ P)) := by
      intro h
      exact (justSimple ((Finset.mem_union.mp h).resolve_left ez)).2.2.1.1 rfl
    have tnew : 2 ∉ insert 65537 (E ∪ (C ∪ (X ∪ P))) := by
      intro h
      exact (justSimple ((Finset.mem_union.mp ((Finset.mem_insert.mp h).resolve_left (by decide))).resolve_left et)).2.1 rfl
    have dE : Disjoint E (C ∪ (X ∪ P)) :=
      Finset.disjoint_left.mpr (fun p he hp => (justSimple hp).2.2.1.2 (eData p he).2.2)
    have eqR (F : Finset ℕ) (h : ∀ p ∈ F, Simple n p) : ∏p∈F,component n p = ratio F := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [component,weight,simpleExponent b (h p hp)]
    have bal := unitBalance b
    rw [sEq,Finset.prod_insert tnew,Finset.prod_insert znew,Finset.prod_union dE,Finset.prod_union dC,
      Finset.prod_union dXP,eqR C (fun _ hc => coreSimple b (List.mem_toFinset.mp hc)),
      eqR X realX,eqR P (fun _ hp => (largeData hp).1),coreRatio] at bal
    let R := ∏ p ∈ E, component n p
    have exactGap : component n 2*component n 65537*ratio X*ratio P*R = upperGap := by
      unfold upperGap R
      linear_combination (34360432957/68719476736:ℚ)*bal
    have ratioOne (F : Finset ℕ) : 1 ≤ ratio F := by
      have mono := ratio_mono (Finset.empty_subset F)
      simpa [ratio] using mono
    have cpOne (p : ℕ) : 1 ≤ component n p := by
      unfold component
      exact le_add_of_nonneg_right (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg p) _))
    have rOne : 1 ≤ R := by
      have single := Finset.prod_le_prod_of_subset_of_one_le (f:=component n) (Finset.empty_subset E)
        (fun p _ => zero_le_one.trans (cpOne p)) (fun p _ _ => cpOne p)
      simpa [R] using single
    have rb : R ≤ 1/(1-1/1000000000) := by
      have per (p : ℕ) (hp : p ∈ E) : component n p ≤ 1+1/(p:ℚ) := by
        have data := eData p hp
        have pow := (data.1.pow_dvd_iff_le_factorization (hpos b).ne').mp data.2.2
        simpa only [pow_one] using compMonotone data.1.two_le (by clear * - pow; omega : 1 ≤ n.factorization p)
      have tot := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18.prod_one_add_le_inv_one_sub E
        (fun p : ℕ => 1/(p:ℚ)) (fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg p)) (by change (∑p∈E,1/(p:ℚ)) < 1; exact lt_of_le_of_lt mass (by norm_num))
      exact (Finset.prod_le_prod (fun p _ => zero_le_one.trans (cpOne p)) per).trans
        (tot.trans (one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1-1/1000000000) (sub_le_sub_left mass 1)))
    apply finiteGap b X (Finset.filter_subset _ _) realX allX
    constructor
    · by_contra! hsmall
      have ct := compMonotone (p:=2) (by decide) ha
      have cz := compMonotone (p:=65537) (by decide) hz
      have tail : ratio P ≤ 1/(1-735/10000000000) := (le_div_iff₀ (by norm_num)).mpr (tailBound b)
      have bad : component n 2 * component n 65537 * ratio X * ratio P * R ≤
          (1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*lowerGap*(1/(1-735/10000000000))*(1/(1-1/1000000000)) := by
        apply mul_le_mul _ rb (zero_le_one.trans rOne) (by norm_num [lowerGap])
        apply mul_le_mul _ tail (zero_le_one.trans (ratioOne P)) (by norm_num [lowerGap])
        apply mul_le_mul _ hsmall.le (zero_le_one.trans (ratioOne X)) (by norm_num)
        exact mul_le_mul ct cz (zero_le_one.trans (cpOne 65537)) (by norm_num)
      rw [exactGap] at bad
      norm_num [lowerGap,upperGap] at bad
    · have le : 1 ≤ component n 2*component n 65537*ratio P :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (cpOne 2) (cpOne 65537)) (ratioOne P)
      have leR : 1 ≤ component n 2*component n 65537*ratio P*R := one_le_mul_of_one_le_of_one_le le rOne
      calc
        ratio X = ratio X*1 := by ring
        _ ≤ ratio X*(component n 2*component n 65537*ratio P*R) :=
          mul_le_mul_of_nonneg_left leR (zero_le_one.trans (ratioOne X))
        _ = upperGap := by rw [←exactGap]; ring

  have hsq (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hne : q ≠ 65537) (bound : q ≤ 1000000000)
      (d : q^2 ∣ n) : False := by
    have hqE : q ∈ E := Finset.mem_erase.mpr ⟨hne,(hS q).mpr ⟨hq,h2,d⟩⟩
    exact Nat.not_lt_of_ge bound (huge q hqE)
  have b : Branch n := ⟨hn,hsq,hcore,by
    intro q hq h2 qn sq le
    simpa only [core,List.mem_cons,List.not_mem_nil,or_false] using (gap q hq qn sq le).resolve_left h2⟩
  have hpower := (hS 65537).mp hz
  exact noSmallMass b (by simpa [Nat.factorization_def _ Nat.prime_two] using ha)
    ((hpower.1.pow_dvd_iff_le_factorization (hpos b).ne').mp hpower.2.2)


theorem secondRepeater {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) (hz : 65537 ∈ S)
    (hcore : ∀ t ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ), t ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (gap : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q^2 ∣ n → q < 49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423) :
    2 ≤ S.card := by
  have m := otherRepeatedMass hn hS hz hcore ha gap
  by_contra! small
  have empty : S.erase 65537 = ∅ := Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hz]; omega)
  rw [empty,Finset.sum_empty] at m
  norm_num at m

/- In the case of two repeated odd primes, write y for the prime other than
65537. If its exponent is odd, the unitary divisor identity forces the odd
divisors of y+1 into n. Induction along simple divisors of p+1 puts y in a
list of twenty primes below one billion.

Each entry can also be excluded without restricting its exponent. The ten
fixed simple factors leave a ratio of 34360432957/34359738368. For each
listed y, a finite table contains all possible additional simple primes
through the chosen cutoff. Above it, the forest inequality bounds the
contribution of leaves with a simple divisor. The remaining shifts have
only 2, 65537 and y as prime divisors. Grouping their reciprocals by odd
part gives the second tail bound. The exact products over the finite
options then miss the required interval for every entry.

For a remaining prime y of at least 25 million, separate the leaves with
y dividing p+1. Their distinct quotients (p+1)/(2y) have a reciprocal
sum of at most 51/25. All the other leaves outside the 64-billion table
are large. Together these estimates leave too little contribution to fill
the gap between the exact divisor ratio and the largest admissible product. -/
/-- Check every odd squarefree cofactor over the specified available primes.
Primality and residue tests leave the same twenty shifts down to 40423. -/
theorem oddWindow {p : ℕ} (hp : p.Prime) (lo : 40422 < p) (cap : p ≤ 1000000000)
    (residue : p % 3 = 1)
    (available : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ ([223,7933,19423,65537,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] : List ℕ))
    (sq : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬q^2 ∣ p+1) :
    p ∈ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] : List ℕ) := by
  let slots : List ℕ := [223,7933,19423]
  let candidates : List ℕ :=
    [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,
     16777183,17325313,33554167,67108351,116916223,116917561,277205023,
     536866807,554410111,636452863]
  let bases : List ℕ := slots ++ 65537 :: candidates
  let testDivisors : List ℕ :=
    [5,7,11,13,17,19,23,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,
     229,233,373,839,991,2017,2693,3079]

  let subsetProducts (limit : ℕ) (L : List ℕ) : List ℕ :=
    L.foldr (fun q rest => rest ++ ((rest.map (q * ·)).filter (· ≤ limit))) [1]
  have subNil (limit : ℕ) : subsetProducts limit [] = [1] := rfl
  have subCons (limit q : ℕ) (qs : List ℕ) : subsetProducts limit (q::qs) =
      subsetProducts limit qs ++ (((subsetProducts limit qs).map (q * ·)).filter (· ≤ limit)) := rfl

  have product_mem {L : List ℕ} {T : Finset ℕ} {limit : ℕ}
      (allowed : ∀ x ∈ T, x ∈ L) (pos : ∀ x ∈ T, 0 < x) (cap : ∏ x ∈ T, x ≤ limit) :
      (∏ x ∈ T, x) ∈ subsetProducts limit L := by
    induction L generalizing T with
    | nil =>
      have ht : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => List.not_mem_nil (allowed x hx))
      simp [ht,subNil]
    | cons q qs ih =>
      rw [subCons, List.mem_append]
      by_cases hq : q ∈ T
      · right
        have allow : ∀ x ∈ T.erase q, x ∈ qs := by
          intro x hx
          exact (List.mem_cons.mp (allowed x (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
        have eq := Finset.mul_prod_erase T (fun x : ℕ => x) hq
        have le : (∏ x ∈ T.erase q, x) ≤ ∏ x ∈ T, x := by
          rw [← eq]
          exact Nat.le_mul_of_pos_left _ (pos q hq)
        refine List.mem_filter.mpr ⟨?_, by simpa using cap⟩
        exact List.mem_map.mpr ⟨_, ih allow (fun x hx => pos x (Finset.mem_erase.mp hx).2) (le.trans cap),eq⟩
      · left
        exact ih (fun x hx => (List.mem_cons.mp (allowed x hx)).resolve_left (fun e => hq (e ▸ hx))) pos cap

  let oddProducts : List ℕ :=
    [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,
     8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,63463,
     65537,19423,7933,154082659,223,233831779,226439329,116916001,58458781,
     34650409,29228833,14152249,14614751,4331329,1769059]

  have productTable : subsetProducts 500000000 bases = oddProducts := by
    have h0 : subsetProducts 500000000 [] = [1] := rfl
    have h1 : subsetProducts 500000000 [636452863] = [1] := by
      rw [subCons,h0]
      decide
    have h2 : subsetProducts 500000000 [554410111,636452863] = [1] := by
      rw [subCons,h1]
      decide
    have h3 : subsetProducts 500000000 [536866807,554410111,636452863] = [1] := by
      rw [subCons,h2]
      decide
    have h4 : subsetProducts 500000000 [277205023,536866807,554410111,636452863] = [1,277205023] := by
      rw [subCons,h3]
      decide
    have h5 : subsetProducts 500000000 [116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561] := by
      rw [subCons,h4]
      decide
    have h6 : subsetProducts 500000000 [116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223] := by
      rw [subCons,h5]
      decide
    have h7 : subsetProducts 500000000 [67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351] := by
      rw [subCons,h6]
      decide
    have h8 : subsetProducts 500000000 [33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167] := by
      rw [subCons,h7]
      decide
    have h9 : subsetProducts 500000000 [17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313] := by
      rw [subCons,h8]
      decide
    have h10 : subsetProducts 500000000 [16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183] := by
      rw [subCons,h9]
      decide
    have h11 : subsetProducts 500000000 [8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657] := by
      rw [subCons,h10]
      decide
    have h12 : subsetProducts 500000000 [8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383] := by
      rw [subCons,h11]
      decide
    have h13 : subsetProducts 500000000 [4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271] := by
      rw [subCons,h12]
      decide
    have h14 : subsetProducts 500000000 [1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573] := by
      rw [subCons,h13]
      decide
    have h15 : subsetProducts 500000000 [1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423] := by
      rw [subCons,h14]
      decide
    have h16 : subsetProducts 500000000 [524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287] := by
      rw [subCons,h15]
      decide
    have h17 : subsetProducts 500000000 [262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147] := by
      rw [subCons,h16]
      decide
    have h18 : subsetProducts 500000000 [155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383] := by
      rw [subCons,h17]
      decide
    have h19 : subsetProducts 500000000 [131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071] := by
      rw [subCons,h18]
      decide
    have h20 : subsetProducts 500000000 [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,63463] := by
      rw [subCons,h19]
      decide
    have h21 : subsetProducts 500000000 [65537,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,63463,65537] := by
      rw [subCons,h20]
      decide
    have h22 : subsetProducts 500000000 [19423,65537,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,63463,65537,19423] := by
      rw [subCons,h21]
      decide
    have h23 : subsetProducts 500000000 [7933,19423,65537,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,63463,65537,19423,7933,154082659] := by
      rw [subCons,h22]
      decide
    have h24 : subsetProducts 500000000 [223,7933,19423,65537,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,63463,65537,19423,7933,154082659,223,233831779,226439329,116916001,58458781,34650409,29228833,14152249,14614751,4331329,1769059] := by
      rw [subCons,h23]
      decide
    exact h24

  let coveredRow (u : ℕ) : Prop := ∀ k ∈ List.range 30,
      let p := 2^k*u-1
      0 < k → 40422 < p → p ≤ 1000000000 → p%3=1 →
      p ∈ candidates ∨ ∃ d ∈ testDivisors, 1<d ∧ d<p ∧ d∣p

  let checkEntry (k u : ℕ) : Bool :=
    let p := 2^k*u-1
    if k = 0 ∨ p ≤ 40422 ∨ 1000000000 < p ∨ p%3 ≠ 1 then true
    else if p ∈ candidates then true
    else testDivisors.any fun d => decide (1 < d ∧ d < p ∧ p % d = 0)

  let checkRow (u : ℕ) : Bool := (List.range 30).all fun k => checkEntry k u

  have rowSound {u : ℕ} (ok : checkRow u = true) : coveredRow u := by
    intro k hk
    dsimp only
    intro pos lo hi mod
    have val : checkEntry k u = true := List.all_eq_true.mp ok k hk
    unfold checkEntry at val
    dsimp only at val
    rw [if_neg (by omega)] at val
    by_cases mem : 2^k*u-1 ∈ candidates
    · exact Or.inl mem
    · rw [if_neg mem] at val
      obtain ⟨d,hd,h⟩ := List.any_eq_true.mp val
      have h' := of_decide_eq_true h
      exact Or.inr ⟨d,hd,h'.1,h'.2.1,Nat.dvd_of_mod_eq_zero h'.2.2⟩

  have coverTable : ∀ u ∈ oddProducts, coveredRow u := by
    intro u hu
    apply rowSound
    simp only [oddProducts,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide

  let u := (p+1)/2
  let k := u.factorization 2
  let m := u / 2^k
  have hop := hp.eq_two_or_odd.resolve_left (show p≠2 by omega)
  have hu : 2*u = p+1 := by dsimp [u]; omega
  have hu0 : 0 < u := by omega
  have fact : 2^k*m=u := Nat.ordProj_mul_ordCompl_eq_self u 2
  have hm2 : ¬2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hu0.ne'
  have hmu : m ∣ u := Nat.ordCompl_dvd u 2
  have hmle := Nat.le_of_dvd hu0 hmu
  have hshift : m ∣ p+1 := hmu.trans (hu ▸ dvd_mul_left u 2)
  have ss : Squarefree m := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r hr hd
    have h2 : r≠2 := fun e => hm2 (e ▸ (dvd_mul_right r r).trans hd)
    exact sq r hr h2 (by simpa only [pow_two] using hd.trans hshift)
  have allow (r : ℕ) (hr : r ∈ m.primeFactors) : r ∈ bases := by
    obtain ⟨prime,hd,_⟩ := Nat.mem_primeFactors.mp hr
    exact available r prime (fun e => hm2 (e ▸ hd)) (hd.trans hshift)
  have eq := Nat.prod_primeFactors_of_squarefree ss
  have bound : ∏ r ∈ m.primeFactors, r ≤ 500000000 := by rw [eq]; clear * - hu cap hmle; omega
  have memProd := product_mem (L:=bases) allow (fun r hr => (Nat.mem_primeFactors.mp hr).1.pos) bound
  rw [productTable,eq] at memProd
  have hk : k+1 < 30 := by
    by_contra! hl
    have he : (2:ℕ)^29 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have hpu := Nat.le_of_dvd hu0 (show 2^k ∣ u from ⟨m,fact.symm⟩)
    norm_num at he
    clear * - hu cap he hpu
    omega
  have form : 2^(k+1)*m-1 = p := by rw [pow_succ',mul_assoc,fact,hu]; omega
  have tab := coverTable m memProd (k+1) (List.mem_range.mpr hk)
  dsimp only at tab
  rw [form] at tab
  rcases tab (by omega) lo cap residue with hc|⟨d,_,hd1,hdp,hd⟩
  · exact hc
  · rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega

lemma noFixedSquare {p : ℕ} (cap : p ≤ 1000000000) : ¬65537^2 ∣ p+1 := by
  intro hd
  have h := Nat.le_of_dvd (Nat.succ_pos p) hd
  norm_num at h
  omega

/- The tested prime can itself be repeated. Odd exponent lets its successor
supply divisors. Only the odd primes strictly below it need be simple apart
from 65537. -/
set_option maxHeartbeats 700000 in
theorem oddCandidate {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (known : ∀ t ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ), t ∣ n)
    (gap : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → ¬q^2 ∣ n → q < 49468 → q ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ))
    (p : ℕ) (hp : p.Prime) (hdn : p ∣ n) (hodd : n.factorization p % 2 = 1)
    (lo : 40422 < p) (cap : p ≤ 1000000000)
    (small : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 65537 → r < p → ¬r^2 ∣ n) :
    p ∈ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] : List ℕ) := by
  let core : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423]
  let slots : List ℕ := [223,7933,19423]
  let candidates : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
  have coreData : ∀ t ∈ core, t.Prime ∧ t ≠ 2 ∧ t ≠ 65537 ∧ t ≤ 19423 := by
    intro t ht
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with h|h|h|h|h|h|h|h|h|h <;> subst t <;> norm_num

  have spent : ∀ r ∈ core, r ∉ slots → ∃ t ∈ core, r ∣ t+1 := by
    intro r hr free
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h <;> subst r
    · exact ⟨5,by decide,by decide⟩
    · exact ⟨19,by decide,by decide⟩
    · exact ⟨223,by decide,by decide⟩
    · exact ⟨607,by decide,by decide⟩
    · exact ⟨3967,by decide,by decide⟩
    · exact (free (by decide)).elim
    · exact ⟨19423,by decide,by decide⟩
    · exact ⟨7933,by decide,by decide⟩
    · exact (free (by decide)).elim
    · exact (free (by decide)).elim


  have hn0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have cp {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2) : r.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm)).symm
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have p2 : p ≠ 2 := by omega
    have shift (d : ℕ) (dc : d.Coprime 2) (hd : d ∣ p+1) : d ∣ n := by
      apply component_divisor hn hp hdn dc
      exact hd.trans (by simpa only [pow_one] using odd_multiple_factor (b:=p) (d:=1) hodd)
    have spentBy {r t : ℕ} (hr : r.Prime) (h2 : r ≠ 2) (hz : r ≠ 65537) (lt : r<p)
        (ht : t ∈ core) (dr : r ∣ p+1) (dt : r ∣ t+1) : False := by
      obtain ⟨pr,t2,tz,tlo⟩ := coreData t ht
      have htlt : t < p := by omega
      have no := no_second_source hn hp hdn (by omega : p≠t) pr (known t ht) (small t pr t2 tz htlt)
        ((cp hr h2).pow_left 2) (by rwa [add_comm]) (small r hr h2 hz lt) (d:=1)
        (by simpa only [pow_one] using dr)
      exact no hodd
    have res : p%3=1 := by
      have nonzero : ¬3 ∣ p := by
        intro h
        have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
        omega
      have nonneg : ¬3 ∣ p+1 := fun d => spentBy Nat.prime_three (by decide) (by decide) (by omega)
        (show 5 ∈ core by decide) d (by decide)
      omega
    apply oddWindow hp lo cap res
    · intro q hq q2 div
      have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le hq q2 hp p2 div
      have lt : q < p := by omega
      by_cases qz : q=65537
      · subst q; decide
      have sq := small q hq q2 qz lt
      have qn := shift q (cp hq q2) div
      by_cases qlow : q < 49468
      · have qc := gap q hq q2 qn sq qlow
        have slot : q ∈ slots := by
          by_contra no
          obtain ⟨t,ht,dt⟩ := spent q qc no
          exact spentBy hq q2 qz lt ht div dt
        exact List.mem_append_left (65537::candidates) slot
      · have simple : n.factorization q = 1 := by
          have ha := hq.factorization_pos_of_dvd hn0 qn
          have hb := mt (hq.pow_dvd_iff_le_factorization hn0).mpr sq
          omega
        have qq := ih q lt hq qn (by simp [simple]) (by omega) (by omega)
          (fun r hr r2 rz rlt => small r hr r2 rz (lt_trans rlt lt))
        exact List.mem_append_right slots (List.mem_cons_of_mem 65537 qq)
    · intro q hq q2 hd
      have div : q ∣ p+1 := (dvd_pow_self q (by decide : 2≠0)).trans hd
      have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le hq q2 hp p2 div
      by_cases qz : q=65537
      · subst q
        exact noFixedSquare cap hd
      exact small q hq q2 qz (by clear * - le lo; omega) (shift (q^2) ((cp hq q2).pow_left 2) hd)

theorem oddPartner {n y : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) (hz : 65537 ∈ S)
    (known : ∀ t ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ), t ∣ n)
    (ha : 48 ≤ padicValNat 2 n)
    (gap : ∀ q : ℕ, q.Prime → q ∣ n → ¬q^2 ∣ n → q < 49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423)
    (thin : (∏ r ∈ S,(1+5/(r:ℚ))) ≤ 5001/5000)
    (pair : S.card=2) (hy : y∈S) (ne : y ≠ 65537) (odd : Odd (n.factorization y)) :
    y ∈ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,
      16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] : List ℕ) := by
  have cnt : (S.erase 65537).card=1 := by rw [Finset.card_erase_of_mem hz,pair]
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp cnt
  have hyE := Finset.mem_erase.mpr ⟨ne,hy⟩
  rw [hu,Finset.mem_singleton] at hyE
  subst u
  have mass := otherRepeatedMass hn hS hz known ha gap
  rw [hu,Finset.sum_singleton] at mass
  have ydata := (hS y).mp hy
  have ypos : (0:ℚ)<y := by exact_mod_cast ydata.1.pos
  have lt := (div_lt_div_iff₀ (by norm_num : (0:ℚ)<1000000000) ypos).mp mass
  have ycap : y < 1000000000 := by exact_mod_cast (by linarith : (y:ℚ)<1000000000)
  have floor := otherPrimeFloor hz hy ne ydata.1.pos thin
  have ly := ydata.1.eq_two_or_odd
  refine oddCandidate hn known (fun q pr nq dn sq ub => ?_) y ydata.1
    ((dvd_pow_self y (by decide : 2≠0)).trans ydata.2.2) (Nat.odd_iff.mp odd)
    (by clear * - ly floor; omega) ycap.le ?_
  · simpa only [List.mem_cons,List.not_mem_nil,or_false] using (gap q pr dn sq ub).resolve_left nq
  · intro r pr r2 rz rlt rd
    have hrE := Finset.mem_erase.mpr ⟨rz,(hS r).mpr ⟨pr,r2,rd⟩⟩
    rw [hu,Finset.mem_singleton] at hrE
    omega

/-- For leaves whose successor has a prescribed odd part, all exponents above
the first form a subseries of one geometric series. -/
theorem dyadicTail (T : Finset ℕ) {B d : ℕ} (big : ∀ p ∈ T, B < p)
    (shape : ∀ p ∈ T, ∃ i : ℕ, p+1=2^i*d) :
    ∑p∈T,2/((p:ℚ)+1) ≤ 4/((B:ℚ)+1) := by
  classical
  by_cases hne : T.Nonempty
  · let index (p : ℕ) := if hp : p∈T then (shape p hp).choose else 0
    have eq (p : ℕ) (hp : p∈T) : p+1=2^(index p)*d := by
      simpa [index,hp] using (shape p hp).choose_spec
    let A := T.image index
    have an : A.Nonempty := hne.image index
    let k := A.min' an
    obtain ⟨w,hw,iw⟩ := Finset.mem_image.mp (show k ∈ A from Finset.min'_mem A an)
    let j := fun p => index p - k
    have least (p : ℕ) (hp : p∈T) : k ≤ index p :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem index hp)
    have shift (p : ℕ) (hp : p∈T) : p+1=(w+1)*2^(j p) := by
      have h := least p hp
      have split : index p = k + j p := by dsimp [j]; omega
      calc
        p+1 = 2^(index p)*d := eq p hp
        _ = (2^k*d)*2^(j p) := by
          conv_lhs => rw [split,pow_add]
          ac_rfl
        _ = (w+1)*2^(j p) := by rw [eq w hw,iw]
    have inj : Set.InjOn j T := by
      intro p hp q hq e
      have z := shift p hp
      rw [e,←shift q hq] at z
      omega
    have term (p : ℕ) (hp : p∈T) : 2/((p:ℚ)+1)=
        (2/((w:ℚ)+1))*(1/2:ℚ)^(j p) := by
      have e : (p:ℚ)+1=((w:ℚ)+1)*(2:ℚ)^(j p) := by exact_mod_cast shift p hp
      rw [e,div_pow,one_pow]
      field_simp
    have g := finiteGeom (T.image j) (by norm_num : (0:ℚ)≤1/2) (by norm_num : (1/2:ℚ)<1)
    norm_num at g
    have first : (B:ℚ) < w := by exact_mod_cast big w hw
    calc
      _ = (2/((w:ℚ)+1))*∑i∈T.image j,(1/2:ℚ)^i := by
        rw [Finset.sum_image inj,Finset.mul_sum]
        exact Finset.sum_congr rfl term
      _ ≤ (2/((w:ℚ)+1))*2 := mul_le_mul_of_nonneg_left g (by positivity)
      _ = 4/((w:ℚ)+1) := by ring
      _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty]
    positivity

theorem twoPrimeLeafCharge (T : Finset ℕ) {B z y : ℕ} (zpr : z.Prime) (ypr : y.Prime) (ne : z≠y)
    (big : ∀ p∈T, B<p) (odd : ∀p∈T, p%2=1)
    (smooth : ∀p∈T, ∀r : ℕ, r.Prime → r≠2 → r∣p+1 → r=z ∨ r=y) :
    ∑p∈T,2/((p:ℚ)+1) ≤ 12/((B:ℚ)+1) +
      2*((z:ℚ)/(z-1)*(y:ℚ)/(y-1)-1-1/z-1/y) := by
  classical
  let a (p : ℕ) := (p+1)/2
  let k (p : ℕ) := (a p).factorization 2
  let u (p : ℕ) := a p / 2^(k p)
  have half (p : ℕ) (hp : p∈T) : 2*a p = p+1 := by
    have h := odd p hp
    dsimp [a]; omega
  have posA (p : ℕ) (hp : p∈T) : 0<a p := by have h := half p hp; omega
  have form (p : ℕ) (hp : p∈T) : p+1 = 2 * 2^(k p)*u p := by
    rw [mul_assoc,Nat.ordProj_mul_ordCompl_eq_self (a p) 2,half p hp]
  have unitData (p : ℕ) (hp : p∈T) :
      u p ≠ 0 ∧ ∀r : ℕ, r.Prime → r∣u p → r∈({z,y}:Finset ℕ) := by
    refine ⟨(Nat.ordCompl_pos 2 (posA p hp).ne').ne',?_⟩
    intro r hr hd
    have r2 : r≠2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two (posA p hp).ne' hd
    have dp : r∣p+1 := (form p hp) ▸ (dvd_mul_of_dvd_right hd _)
    simpa only [Finset.mem_insert,Finset.mem_singleton] using smooth p hp r hr r2 dp
  let U := (T.image u).filter (fun v => v≠1 ∧ v≠z ∧ v≠y)
  let D := insert 1 (insert z (insert y U))
  have yU : y ∉ U := fun h => (Finset.mem_filter.mp h).2.2.2 rfl
  have zU : z ∉ insert y U := by
    intro h
    exact (Finset.mem_filter.mp ((Finset.mem_insert.mp h).resolve_left ne)).2.2.1 rfl
  have oneD : 1 ∉ insert z (insert y U) := by
    intro h
    have hu := (Finset.mem_insert.mp ((Finset.mem_insert.mp h).resolve_left zpr.ne_one.symm)).resolve_left ypr.ne_one.symm
    exact (Finset.mem_filter.mp hu).2.1 rfl
  have maps (p : ℕ) (hp : p∈T) : u p ∈ D := by
    by_cases a : u p=1
    · exact Finset.mem_insert.mpr (Or.inl a)
    by_cases b : u p=z
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl b))
    by_cases c : u p=y
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl c)))
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,a,b,c⟩)))
  have allowed (d : ℕ) (hd : d∈D) :
      d ≠ 0 ∧ ∀r : ℕ, r.Prime → r∣d → r∈({z,y}:Finset ℕ) := by
    rcases Finset.mem_insert.mp hd with h|h
    · subst d
      exact ⟨one_ne_zero,fun r hr rd=>(hr.not_dvd_one rd).elim⟩
    rcases Finset.mem_insert.mp h with h|h
    · subst d
      exact ⟨zpr.ne_zero, fun r hr rd => Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr zpr).mp rd))⟩
    rcases Finset.mem_insert.mp h with h|h
    · subst d
      exact ⟨ypr.ne_zero,fun r hr rd=>Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr ypr).mp rd))⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
    exact unitData p hp
  have recips := smooth_recip ({z,y}:Finset ℕ) (by
    intro p hp
    rcases Finset.mem_insert.mp hp with h|h
    · exact h ▸ zpr
    · exact (Finset.mem_singleton.mp h) ▸ ypr) D allowed
  change (∑d∈insert 1 (insert z (insert y U)), 1/(d:ℚ)) ≤ _ at recips
  rw [Finset.sum_insert oneD,Finset.sum_insert zU,Finset.sum_insert yU,
    Finset.prod_insert (by simpa using ne),Finset.prod_singleton] at recips
  norm_num only [Nat.cast_one,div_one] at recips
  let fiber (d : ℕ) := T.filter (fun p => u p=d)
  have cutoff (d : ℕ) : ∑ p ∈ fiber d, 2/((p:ℚ)+1) ≤ 4/((B:ℚ)+1) := by
    apply dyadicTail (d:=d) _ (fun p hp => big p (Finset.mem_filter.mp hp).1)
    intro p hp
    obtain ⟨ht,eq⟩ := Finset.mem_filter.mp hp
    exact ⟨k p+1,by rw [pow_succ',←eq]; exact form p ht⟩
  have tail (d : ℕ) (_hd : d∈U) : ∑ p ∈ fiber d, 2/((p:ℚ)+1) ≤ 2*(1/(d:ℚ)) := by
    have inj : Set.InjOn k (fiber d) := by
      intro p hp q hq eq
      have sp := form p (Finset.mem_filter.mp hp).1
      have sq := form q (Finset.mem_filter.mp hq).1
      rw [eq,(Finset.mem_filter.mp hp).2] at sp
      rw [(Finset.mem_filter.mp hq).2] at sq
      omega
    have term (p : ℕ) (hp : p∈fiber d) : 2/((p:ℚ)+1) = 1/(d:ℚ)*(1/2:ℚ)^(k p) := by
      have sp := form p (Finset.mem_filter.mp hp).1
      rw [(Finset.mem_filter.mp hp).2] at sp
      have e : (p:ℚ)+1=2*(2:ℚ)^(k p)*d := by exact_mod_cast sp
      rw [e,div_pow,one_pow]
      field_simp
    have geom := finiteGeom ((fiber d).image k) (by norm_num : (0:ℚ)≤1/2) (by norm_num : (1/2:ℚ)<1)
    norm_num at geom
    calc
      _ = 1/(d:ℚ)*∑i∈(fiber d).image k,(1/2:ℚ)^i := by
        rw [Finset.sum_image inj,Finset.mul_sum]
        exact Finset.sum_congr rfl term
      _ ≤ 1/(d:ℚ)*2 := mul_le_mul_of_nonneg_left geom (by positivity)
      _ = _ := mul_comm _ _
  have tailSum := Finset.sum_le_sum tail
  rw [←Finset.mul_sum] at tailSum
  rw [← Finset.sum_fiberwise_of_maps_to (g:=u) (t:=D) maps]
  change (∑d∈insert 1 (insert z (insert y U)), ∑p∈fiber d,2/((p:ℚ)+1)) ≤ _
  rw [Finset.sum_insert oneD,Finset.sum_insert zU,Finset.sum_insert yU]
  linear_combination 2*recips + tailSum + cutoff 1 + cutoff z + cutoff y

set_option maxHeartbeats 700000 in
/-- A sparse successor table covers all odd-exponent factors in the window,
including simple factors above the second repeated prime. -/
theorem pairWindowClosure {n y B : ℕ} (candidates : List ℕ)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (known : ∀ t ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ), t ∣ n)
    (gap : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → ¬q^2 ∣ n → q < 49468 →
      q ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ))
    (simple : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 65537 → r ≠ y → ¬r^2 ∣ n)
    (ylo : 40422 < y) (ysq : B+1 < y^2) (yin : y∈candidates)
    (window : ∀ p : ℕ, p.Prime → 40422<p → p≤B → p%3=1 →
      (∀ q : ℕ, q.Prime → q≠2 → q∣p+1 → q ∈ [223,7933,19423] ++ 65537 :: candidates) →
      (∀ q : ℕ, q.Prime → q≠2 → q≠65537 → ¬q^2∣p+1) → p∈candidates)
    (p : ℕ) (hp : p.Prime) (hdn : p∣n) (hodd : n.factorization p % 2 = 1)
    (lo : 40422 < p) (cap : p ≤ B) : p∈candidates := by
  let core : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423]
  let slots : List ℕ := [223,7933,19423]
  have coreData : ∀ t ∈ core, t.Prime ∧ t ≠ 2 ∧ t ≠ 65537 ∧ t ≤ 19423 := by
    intro t ht
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with h|h|h|h|h|h|h|h|h|h <;> subst t <;> norm_num

  have spent : ∀ r ∈ core, r ∉ slots → ∃ t ∈ core, r ∣ t+1 := by
    intro r hr free
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h <;> subst r
    · exact ⟨5,by decide,by decide⟩
    · exact ⟨19,by decide,by decide⟩
    · exact ⟨223,by decide,by decide⟩
    · exact ⟨607,by decide,by decide⟩
    · exact ⟨3967,by decide,by decide⟩
    · exact (free (by decide)).elim
    · exact ⟨19423,by decide,by decide⟩
    · exact ⟨7933,by decide,by decide⟩
    · exact (free (by decide)).elim
    · exact (free (by decide)).elim


  have hn0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have cp {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2) : r.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm)).symm
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have p2 : p ≠ 2 := by omega
    have shift (d : ℕ) (dc : d.Coprime 2) (hd : d ∣ p+1) : d ∣ n := by
      apply component_divisor hn hp hdn dc
      exact hd.trans (by simpa only [pow_one] using odd_multiple_factor (b:=p) (d:=1) hodd)
    have spentBy {r t : ℕ} (hr : r.Prime) (h2 : r ≠ 2) (hz : r ≠ 65537) (ry : r ≠ y)
        (ht : t ∈ core) (dr : r ∣ p+1) (dt : r ∣ t+1) : False := by
      obtain ⟨pr,t2,tz,tlo⟩ := coreData t ht
      have htlt : t < p := by omega
      have no := no_second_source hn hp hdn (by omega : p≠t) pr (known t ht) (simple t pr t2 tz (by omega))
        ((cp hr h2).pow_left 2) (by rwa [add_comm]) (simple r hr h2 hz ry) (d:=1)
        (by simpa only [pow_one] using dr)
      exact no hodd
    have res : p%3=1 := by
      have nonzero : ¬3 ∣ p := by
        intro h
        have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
        omega
      have nonneg : ¬3 ∣ p+1 := fun d => spentBy Nat.prime_three (by decide) (by decide) (by omega)
        (show 5 ∈ core by decide) d (by decide)
      omega
    apply window p hp lo cap res
    · intro q hq q2 div
      have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le hq q2 hp p2 div
      have lt : q < p := by omega
      by_cases qz : q=65537
      · exact List.mem_append_right slots (List.mem_cons.mpr (Or.inl qz))
      by_cases qy : q=y
      · exact List.mem_append_right slots (List.mem_cons_of_mem 65537 (qy ▸ yin))
      have sq := simple q hq q2 qz qy
      have qn := shift q (cp hq q2) div
      by_cases qlow : q < 49468
      · have qc := gap q hq q2 qn sq qlow
        have slot : q ∈ slots := by
          by_contra no
          obtain ⟨t,ht,dt⟩ := spent q qc no
          exact spentBy hq q2 qz qy ht div dt
        exact List.mem_append_left (65537::candidates) slot
      · have simple : n.factorization q = 1 := by
          have ha := hq.factorization_pos_of_dvd hn0 qn
          have hb := mt (hq.pow_dvd_iff_le_factorization hn0).mpr sq
          omega
        have qq := ih q lt hq qn (by simp [simple]) (by omega) (by omega)
        exact List.mem_append_right slots (List.mem_cons_of_mem 65537 qq)
    · intro q hq q2 qz hd
      by_cases qy : q=y
      · have le := Nat.le_of_dvd (Nat.succ_pos p) hd
        rw [qy] at le
        omega
      exact simple q hq q2 qz qy (shift (q^2) ((cp hq q2).pow_left 2) hd)

theorem listWeightIdentity (L : List ℕ) (nd : L.Nodup) (pos : ∀ p∈L, 0<p) :
    0 < (L.prod:ℚ) ∧
    (∏ p∈L.toFinset, (1+1/(p:ℚ))) * (L.prod:ℚ) = ((L.map Nat.succ).prod:ℚ) := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨h,nds⟩ := List.nodup_cons.mp nd
    obtain ⟨dpos,formula⟩ := ih nds (fun x hx => pos x (List.mem_cons_of_mem _ hx))
    have pp : (0:ℚ)<p := by exact_mod_cast pos p (List.mem_cons_self ..)
    have pm : p∉ps.toFinset := by simpa only [List.mem_toFinset] using h
    simp only [List.prod_cons,List.map_cons,Nat.cast_mul,Nat.cast_succ,List.toFinset_cons,
      Finset.prod_insert pm]
    refine ⟨mul_pos pp dpos,?_⟩
    calc
      _ = ((1+1/(p:ℚ))*p) * ((∏ q∈ps.toFinset, (1+1/(q:ℚ))) * (ps.prod:ℚ)) := by ring
      _ = _ := by rw [formula]; field_simp

theorem weightsBySubset {X Y : Finset ℕ} (h : X⊆Y) :
    (∏ p∈X, (1+1/(p:ℚ))) ≤ ∏ p∈Y, (1+1/(p:ℚ)) := by
  apply Finset.prod_le_prod_of_subset_of_one_le h
  · intro p _; positivity
  · intro p _ _; exact le_add_of_nonneg_right (by positivity)

theorem aboveWeightWindow (X : Finset ℕ) (hhi : (∏ p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (yes : List ℕ) (known : ∀p∈yes, p∈X) (nd : yes.Nodup) (pos : ∀p∈yes,0<p)
    (gt : 34360432957*yes.prod < (yes.map Nat.succ).prod*34359738368) : False := by
  obtain ⟨dp,eq⟩ := listWeightIdentity yes nd pos
  have le := (weightsBySubset (show yes.toFinset ⊆ X from fun _ h => known _ (List.mem_toFinset.mp h))).trans hhi
  have lim := mul_le_mul_of_nonneg_right le dp.le
  rw [eq] at lim
  have gt' : (34360432957:ℚ)*(yes.prod:ℚ) < ((yes.map Nat.succ).prod:ℚ)*34359738368 := by exact_mod_cast gt
  linarith

theorem belowWeightWindow (X : Finset ℕ) (L : List ℕ) (sub : X⊆L.toFinset)
    (nd : L.Nodup) (pos : ∀p∈L,0<p) (floorNat : ℕ)
    (hlo : (floorNat:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (no : List ℕ) (absent : ∀p∈no, p∉X)
    (lt : let avail := L.filter fun p => decide (p∉no)
          (avail.map Nat.succ).prod*10000000000000 < floorNat*avail.prod) : False := by
  let A := L.filter fun p => decide (p∉no)
  have cap : X⊆A.toFinset := by
    intro p hp
    apply List.mem_toFinset.mpr
    exact List.mem_filter.mpr ⟨List.mem_toFinset.mp (sub hp),decide_eq_true (fun h=> absent p h hp)⟩
  obtain ⟨dp,eq⟩ := listWeightIdentity A (nd.filter _) (fun p h=>pos p (List.mem_filter.mp h).1)
  have lim := mul_le_mul_of_nonneg_right (hlo.trans (weightsBySubset cap)) dp.le
  rw [eq] at lim
  have lt' : ((A.map Nat.succ).prod:ℚ)*10000000000000 < (floorNat:ℚ)*(A.prod:ℚ) := by exact_mod_cast lt
  linarith

theorem pairPrime223 : Nat.Prime 223 := by norm_num

theorem pairPrime7933 : Nat.Prime 7933 := by norm_num

theorem pairPrime19423 : Nat.Prime 19423 := by norm_num

theorem pairPrime131071 : Nat.Prime 131071 := by norm_num

theorem pairPrime155383 : Nat.Prime 155383 := by norm_num

theorem pairPrime524287 : Nat.Prime 524287 := by norm_num

theorem pairPrime1015423 : Nat.Prime 1015423 := by
  refine lucas_primality 1015423 (3 : ZMod 1015423) ?_ (fun r hr hd => ?_)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · rw [show 1015423-1 = [2^1, 3^1, 83^1, 2039^1].prod by norm_num] at hd
    obtain ⟨v,hv,hvdiv⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide

theorem pairPrime1048573 : Nat.Prime 1048573 := by
  refine lucas_primality 1048573 (2 : ZMod 1048573) ?_ (fun r hr hd => ?_)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · rw [show 1048573-1 = [2^2, 3^3, 7^1, 19^1, 73^1].prod by norm_num] at hd
    obtain ⟨v,hv,hvdiv⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide

theorem pairPrime8662657 : Nat.Prime 8662657 := by
  refine lucas_primality 8662657 (7 : ZMod 8662657) ?_ (fun r hr hd => ?_)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · rw [show 8662657-1 = [2^7, 3^1, 17^1, 1327^1].prod by norm_num] at hd
    obtain ⟨v,hv,hvdiv⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide

theorem pairPrime33554167 : Nat.Prime 33554167 := by
  refine lucas_primality 33554167 (3 : ZMod 33554167) ?_ (fun r hr hd => ?_)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · rw [show 33554167-1 = [2^1, 3^1, 239^1, 23399^1].prod by norm_num] at hd
    obtain ⟨v,hv,hvdiv⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide

theorem pairPrime67108351 : Nat.Prime 67108351 := by
  refine lucas_primality 67108351 (6 : ZMod 67108351) ?_ (fun r hr hd => ?_)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · rw [show 67108351-1 = [2^1, 3^1, 5^2, 17^1, 26317^1].prod by norm_num] at hd
    obtain ⟨v,hv,hvdiv⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide

theorem pairPrime116917561 : Nat.Prime 116917561 := by
  refine lucas_primality 116917561 (14 : ZMod 116917561) ?_ (fun r hr hd => ?_)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · rw [show 116917561-1 = [2^3, 3^3, 5^1, 29^1, 3733^1].prod by norm_num] at hd
    obtain ⟨v,hv,hvdiv⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide

theorem pairPrime2079620083 : Nat.Prime 2079620083 := by
  refine lucas_primality 2079620083 (2 : ZMod 2079620083) ?_ (fun r hr hd => ?_)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · rw [show 2079620083-1 = [2^1, 3^4, 59^1, 217579^1].prod by norm_num] at hd
    obtain ⟨v,hv,hvdiv⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hvdiv)
      subst r
      norm_num only [Nat.reduceSub,Nat.reduceDiv]
      reduce_mod_char
      all_goals decide

theorem pairForestTail (P F : Finset ℕ) {B y count : ℕ} (yp : y.Prime) (yz : y≠65537)
    (data : ∀p∈P, p.Prime ∧ p≠2 ∧ B<p) (fcard : F.card ≤ count)
    (cover : ∀p∈P, ∀ r : ℕ, r.Prime → r≠2 → r∣p+1 → r=65537 ∨ r=y ∨ r∈P∪F)
    (unique : ∀p∈P, ∀q∈P, ∀r∈P∪F, r∣p+1 → r∣q+1 → p=q)
    {b : ℚ} (budget : 2*(count:ℚ)/(B+1) + 12/((B:ℚ)+1) +
      2*((65537:ℚ)/65536*y/(y-1)-1-1/65537-1/y) ≤ b) (small : b<1) :
    (∏p∈P, (1+1/(p:ℚ)))*(1-b)≤1 := by
  classical
  let child (A : Finset ℕ) (p : ℕ) : Prop := ∃r∈A, r∣p+1
  let pick (A : Finset ℕ) (p : ℕ) := if h : child A p then h.choose else 0
  have spec {A : Finset ℕ} {p : ℕ} (h : child A p) : pick A p∈A ∧ pick A p∣p+1 := by
    dsimp only [pick]; rw [dif_pos h]; exact h.choose_spec
  have inject {A T : Finset ℕ} (hA : A⊆P∪F) (hT : T⊆P) (hc : ∀p∈T,child A p) :
      Set.InjOn (pick A) T := by
    intro p hp q hq he
    have cp := spec (hc p hp)
    have cq := spec (hc q hq)
    exact unique p (hT hp) q (hT hq) _ (hA cp.1) cp.2 (he ▸ cq.2)
  let I := P.filter (child P)
  let L := P \ I
  let K := L.filter (child F)
  let H := L \ K
  have sI : I⊆P := Finset.filter_subset _ _
  have sL : L⊆P := Finset.sdiff_subset
  have sK : K⊆L := Finset.filter_subset _ _
  have sH : H⊆L := Finset.sdiff_subset
  have ic (p : ℕ) (hp : p∈I) : child P p := (Finset.mem_filter.mp hp).2
  have kc (p : ℕ) (hp : p∈K) : child F p := (Finset.mem_filter.mp hp).2
  have kcard := (Finset.card_le_card_of_injOn (pick F) (fun p hp => (spec (kc p hp)).1)
    (inject Finset.subset_union_right (sK.trans sL) kc)).trans fcard
  have kcharge : (∑p∈K,2/((p:ℚ)+1)) ≤ 2*(count:ℚ)/(B+1) := by
    have per (p : ℕ) (hp : p∈K) : (2:ℚ)/(p+1) ≤ 2/(B+1) := by
      have h : (B:ℚ) < p := by exact_mod_cast (data p (sL (sK hp))).2.2
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    calc
      _ ≤ ∑ _p∈K, (2:ℚ)/(B+1) := Finset.sum_le_sum per
      _ = (K.card:ℚ)*(2/(B+1)) := by simp
      _ ≤ (count:ℚ)*(2/(B+1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast kcard) (by positivity)
      _ = _ := by ring
  have far {p : ℕ} (hp : p∈H) : p∈P := sL (sH hp)
  have pure (p : ℕ) (hp : p∈H) (r : ℕ) (hr : r.Prime) (r2 : r≠2) (d : r∣p+1) :
      r=65537 ∨ r=y := by
    obtain ⟨hpL,nK⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpP,nI⟩ := Finset.mem_sdiff.mp hpL
    rcases cover p hpP r hr r2 d with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    rcases Finset.mem_union.mp h with h|h
    · exact (nI (Finset.mem_filter.mpr ⟨hpP,r,h,d⟩)).elim
    · exact (nK (Finset.mem_filter.mpr ⟨hpL,r,h,d⟩)).elim
  have charge := twoPrimeLeafCharge H (B:=B) (by norm_num : Nat.Prime 65537) yp yz.symm
    (fun p hp => (data p (far hp)).2.2)
    (fun p hp => (data p (far hp)).1.eq_two_or_odd.resolve_left (data p (far hp)).2.1) pure
  norm_num only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.reduceSub,
    show (65537:ℚ)-1=65536 by norm_num] at charge
  have total : (∑p∈L,2/((p:ℚ)+1)) ≤ b := by
    have split : (∑p∈H,2/((p:ℚ)+1)) + (∑p∈K,2/((p:ℚ)+1)) = ∑p∈L,2/((p:ℚ)+1) := Finset.sum_sdiff sK
    rw [←split]
    linarith only [charge,kcharge,budget]
  have forest := forestLeafBound P I sI (pick P) (fun p hp => (data p hp).1.two_le)
    (fun p hp => (spec (ic p hp)).1) (inject Finset.subset_union_left sI ic)
    (fun p hp =>
      let ch := spec (ic p hp)
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (data _ ch.1).1 (data _ ch.1).2.1
        (data p (sI hp)).1 (data p (sI hp)).2.1 ch.2) total small
  have weq : (∏p∈P,(1+1/(p:ℚ))) = ∏p∈P,((p:ℚ)+1)/p := by
    apply Finset.prod_congr rfl
    intro p hp
    have nz : (p:ℚ)≠0 := by exact_mod_cast (data p hp).1.ne_zero
    field_simp
  rwa [weq]

theorem pairOddCollision {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p∈n.primeFactors) (hq : q∈n.primeFactors) (op : n.factorization p%2=1)
    (oq : n.factorization q%2=1) (cp : r.Coprime 2) (sq : ¬r^2∣n)
    (dp : r∣p+1) (dq : r∣q+1) : p=q := by
  by_contra ne
  obtain ⟨hpos,eq⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne'] at eq
  have dvd {s : ℕ} (o : n.factorization s%2=1) (d : r∣s+1) : r∣1+s^n.factorization s := by
    rw [add_comm]
    exact d.trans (by simpa only [pow_one] using odd_multiple_factor (b:=s) (d:=1) o)
  have sub : ({p,q}:Finset ℕ) ⊆ n.primeFactors := by
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hp hq
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun s : ℕ => 1+s^n.factorization s) sub
  rw [Finset.prod_insert (by simpa using ne),Finset.prod_singleton,eq] at both
  apply sq
  apply (cp.pow_left 2).dvd_of_dvd_mul_left
  simpa only [pow_two] using (Nat.mul_dvd_mul (dvd op dp) (dvd oq dq)).trans both

theorem unitComponentBalance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏p∈n.primeFactors,(1+1/(p:ℚ)^n.factorization p))=2 := by
  have hpos := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1
  have nz : (n:ℚ)≠0 := by exact_mod_cast hpos.ne'
  have num : (∏p∈n.primeFactors,(1+(p:ℚ)^n.factorization p))=2*n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have den : (∏p∈n.primeFactors,(p:ℚ)^n.factorization p)=n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_primeFactors_pow_self hpos.ne'
  calc
    _ = ∏p∈n.primeFactors,(1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      have pn : (p:ℚ)≠0 := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
      field_simp
      ring
    _ = _ := by rw [Finset.prod_div_distrib,num,den]; field_simp

set_option maxHeartbeats 800000 in
theorem pairSimpleConstraints {n y B floorNat : ℕ} (opts : List ℕ)
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : 48≤n.factorization 2)
    (hz : 2≤n.factorization 65537) (yp : y.Prime) (hy : 2≤n.factorization y)
    (yl : 40422<y) (yz : y≠65537) (yb : y≤B) (zb : 65537≤B)
    (simple : ∀r : ℕ, r.Prime → r≠2 → r≠65537 → r≠y → ¬r^2∣n)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n)
    (opt : ∀p∈opts, 19423<p ∧ p≤B ∧ p≠65537 ∧ p≠y)
    (support : ∀p∈n.primeFactors,p≠2 → p≠65537 → p≠y → p≤B →
      p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ) ∨ p∈opts)
    {b : ℚ} (budget : 2*((10+opts.length:ℕ):ℚ)/(B+1)+12/((B:ℚ)+1)+
      2*((65537:ℚ)/65536*y/(y-1)-1-1/65537-1/y)≤b) (small : b<1)
    (floorCheck : (floorNat:ℚ)/10000000000000 *
      ((1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2)) ≤
      (34360432957/34359738368)*(1-b)) :
    ∃X : Finset ℕ, X⊆opts.toFinset ∧
      (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368 ∧
      (floorNat:ℚ)/10000000000000 ≤ (∏p∈X,(1+1/(p:ℚ))) ∧
      (∀ {p r : ℕ}, p∈X → r∈opts → r.Prime → r∣p+1 → r∈X) ∧
      (∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
        r≠2 → r≠65537 → r≠y → r∣p+1 → r∣q+1 → False) := by
  classical
  let core : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423]
  let C := core.toFinset
  let X := opts.toFinset.filter (·∈n.primeFactors)
  let P := n.primeFactors.filter (B<·)
  let F := C∪X
  let R (A : Finset ℕ) := ∏p∈A,(1+1/(p:ℚ))
  let f (p : ℕ) := 1+1/(p:ℚ)^n.factorization p
  have hn0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have sval {p : ℕ} (hp : p∈n.primeFactors) (p2 : p≠2) (pz : p≠65537) (py : p≠y) :
      n.factorization p=1 := by
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    have a := pr.factorization_pos_of_dvd hn0 d
    have a' := mt (pr.pow_dvd_iff_le_factorization hn0).mpr (simple p pr p2 pz py)
    omega
  have cdata {p : ℕ} (hp : p∈C) : p∈n.primeFactors ∧ 2<p ∧ p≤19423 := by
    have h : p∈core := List.mem_toFinset.mp hp
    have hpr : ∀q∈core, q.Prime ∧ 2<q ∧ q≤19423 := by
      intro q hq
      simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact ⟨Nat.mem_primeFactors.mpr ⟨(hpr p h).1,known p h,hn0⟩,(hpr p h).2⟩
  have xdata {p : ℕ} (hp : p∈X) : p∈n.primeFactors ∧ 19423<p ∧ p≤B ∧ p≠65537 ∧ p≠y :=
    ⟨(Finset.mem_filter.mp hp).2,opt p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)⟩
  have pdata {p : ℕ} (hp : p∈P) : p∈n.primeFactors ∧ B<p := Finset.mem_filter.mp hp
  have ordinary {p : ℕ} (hp : p∈P∪F) : p∈n.primeFactors ∧ p≠2 ∧ p≠65537 ∧ p≠y := by
    rcases Finset.mem_union.mp hp with h|h
    · obtain ⟨mem,big⟩ := pdata h
      exact ⟨mem,by omega,by omega,by omega⟩
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨mem,lo,hi⟩ := cdata h
      exact ⟨mem,by omega,by omega,by omega⟩
    obtain ⟨mem,lo,_,hz,hy⟩ := xdata h
    exact ⟨mem,by omega,hz,hy⟩
  have expo {p : ℕ} (hp : p∈P∪F) : n.factorization p=1 :=
    let h:=ordinary hp; sval h.1 h.2.1 h.2.2.1 h.2.2.2
  have cMem {p : ℕ} (hp : p∈C) : p∈P∪F := Finset.mem_union_right _ (Finset.mem_union_left _ hp)
  have xMem {p : ℕ} (hp : p∈X) : p∈P∪F := Finset.mem_union_right _ (Finset.mem_union_right _ hp)
  have pMem {p : ℕ} (hp : p∈P) : p∈P∪F := Finset.mem_union_left _ hp
  have cp {r : ℕ} (hp : r.Prime) (h2 : r≠2) : r.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)).symm
  have succDiv {p r : ℕ} (mem : p∈n.primeFactors) (o : n.factorization p%2=1)
      (hr : r.Prime) (r2 : r≠2) (dv : r∣p+1) : r∈n.primeFactors := by
    have v := Nat.mem_primeFactors.mp mem
    exact Nat.mem_primeFactors.mpr ⟨hr,component_divisor hn v.1 v.2.1 (cp hr r2)
      (dv.trans (by simpa only [pow_one] using odd_multiple_factor (b:=p) (d:=1) o)),hn0⟩
  have cover {p : ℕ} (hp : p∈n.primeFactors) (p2 : p≠2) (pz : p≠65537) (py : p≠y) : p∈P∪F := by
    by_cases big : B<p
    · exact pMem (Finset.mem_filter.mpr ⟨hp,big⟩)
    rcases support p hp p2 pz py (Nat.le_of_not_gt big) with hc|hx
    · exact cMem (List.mem_toFinset.mpr hc)
    · exact xMem (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx,hp⟩)
  have fcard : F.card ≤ 10+opts.length := by
    have ccard : C.card=10 := by decide
    have xc := (Finset.card_le_card (Finset.filter_subset (·∈n.primeFactors) opts.toFinset)).trans opts.toFinset_card_le
    exact (Finset.card_union_le C X).trans (by rw [ccard]; exact Nat.add_le_add_left xc _)
  have tail := pairForestTail P F yp yz
    (fun p hp => ⟨(Nat.mem_primeFactors.mp (pdata hp).1).1,(ordinary (pMem hp)).2.1,(pdata hp).2⟩) fcard
    (by
      intro p hp r hr h2 d
      by_cases rz : r=65537
      · exact Or.inl rz
      by_cases ry : r=y
      · exact Or.inr (Or.inl ry)
      exact Or.inr (Or.inr (cover (succDiv (pdata hp).1 (by simp [expo (pMem hp)]) hr h2 d) h2 rz ry)))
    (by
      intro p hp q hq r hr dp dq
      obtain ⟨rm,r2,rz,ry⟩ := ordinary hr
      have prime := (Nat.mem_primeFactors.mp rm).1
      exact pairOddCollision hn (pdata hp).1 (pdata hq).1 (by simp [expo (pMem hp)])
        (by simp [expo (pMem hq)]) (cp prime r2) (simple r prime r2 rz ry) dp dq) budget small
  have memOf {p : ℕ} (pr : p.Prime) (pos : 0<n.factorization p) : p∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_of_factorization_pos pos.ne',hn0⟩
  have zmem := memOf (by norm_num : Nat.Prime 65537) (by omega)
  have ymem := memOf yp (by omega)
  have tmem := memOf Nat.prime_two (by omega)
  have allFac : n.primeFactors=insert 2 (insert 65537 (insert y (P∪F))) := by
    ext p
    simp only [Finset.mem_insert]
    constructor
    · intro hp
      by_cases t : p=2
      · exact Or.inl t
      by_cases z : p=65537
      · exact Or.inr (Or.inl z)
      by_cases u : p=y
      · exact Or.inr (Or.inr (Or.inl u))
      exact Or.inr (Or.inr (Or.inr (cover hp t z u)))
    · rintro (rfl|rfl|rfl|h)
      · exact tmem
      · exact zmem
      · exact ymem
      · exact (ordinary h).1
  have noY : y∉P∪F := fun h => (ordinary h).2.2.2 rfl
  have noZ : 65537∉insert y (P∪F) := by
    intro h; exact (ordinary ((Finset.mem_insert.mp h).resolve_left yz.symm)).2.2.1 rfl
  have no2 : 2∉insert 65537 (insert y (P∪F)) := by
    intro h
    exact (ordinary ((Finset.mem_insert.mp ((Finset.mem_insert.mp h).resolve_left (by decide))).resolve_left (by omega))).2.1 rfl
  have pc : Disjoint P F := by
    apply Finset.disjoint_left.mpr
    intro p hp hf
    have big := (pdata hp).2
    rcases Finset.mem_union.mp hf with h|h
    · have v := (cdata h).2.2; omega
    · exact (Nat.not_lt_of_ge (xdata h).2.2.1) big
  have cx : Disjoint C X := Finset.disjoint_left.mpr (fun _ hc hx => (Nat.not_lt_of_ge (cdata hc).2.2) (xdata hx).2.1)
  have red (A : Finset ℕ) (sub : A⊆P∪F) : (∏p∈A,f p)=R A := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [f,expo (sub hp)]
  have bal : (∏p∈n.primeFactors,f p)=2 := unitComponentBalance hn
  change (∏p∈n.primeFactors,f p)=2 at bal
  rw [allFac,Finset.prod_insert no2,Finset.prod_insert noZ,Finset.prod_insert noY,
    Finset.prod_union pc,Finset.prod_union cx,red P (fun _ h=>pMem h),red C (fun _ h=>cMem h),
    red X (fun _ h=>xMem h),show R C=68719476736/34360432957 from coreRatioValue] at bal
  have exactG : f 2*f 65537*f y*R X*R P=34360432957/34359738368 := by
    linear_combination (34360432957/68719476736:ℚ)*bal
  have one (p : ℕ) : 1≤f p := le_add_of_nonneg_right (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg p) _))
  have rone (A : Finset ℕ) : 1≤R A := by simpa only [Finset.prod_empty] using weightsBySubset (Finset.empty_subset A)
  have componentBound {p e : ℕ} (pr : p.Prime) (le : e≤n.factorization p) : f p≤1+1/(p:ℚ)^e := by
    have h : (1:ℚ)≤p := by exact_mod_cast pr.one_le
    have pos : (0:ℚ)<p := by exact_mod_cast pr.pos
    exact add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (pow_pos pos _) (pow_le_pow_right₀ h le))
  have co1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one 2) (one 65537)) (one y)
  have cnon := zero_le_one.trans co1
  have amax := componentBound Nat.prime_two ha
  have zmax := componentBound (by norm_num : Nat.Prime 65537) hz
  have ymax := componentBound yp hy
  have cmax := mul_le_mul (mul_le_mul amax zmax (zero_le_one.trans (one 65537)) (by norm_num))
    ymax (zero_le_one.trans (one y)) (by norm_num)
  let M : ℚ := (1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2)
  have Mpos : 0<M := lt_of_lt_of_le zero_lt_one (co1.trans cmax)
  have boundHi : R X ≤ 34360432957/34359738368 := by
    rw [←exactG]
    calc
      R X = R X*1 := by ring
      _ ≤ R X*((f 2*f 65537*f y)*R P) := mul_le_mul_of_nonneg_left
        (one_le_mul_of_one_le_of_one_le co1 (rone P)) (zero_le_one.trans (rone X))
      _ = _ := by ring
  have lhs : M*((floorNat:ℚ)/10000000000000) ≤ M*R X := by
    calc
      _ = (floorNat:ℚ)/10000000000000*M := mul_comm _ _
      _ ≤ _ := floorCheck
      _ = (f 2*f 65537*f y*R X)*(R P*(1-b)) := by rw [←exactG]; ring
      _ ≤ (f 2*f 65537*f y*R X)*1 := mul_le_mul_of_nonneg_left tail (mul_nonneg cnon (zero_le_one.trans (rone X)))
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right cmax (zero_le_one.trans (rone X))
  have oddData {p : ℕ} (h : p∈X) : p∈n.primeFactors ∧ n.factorization p%2=1 :=
    ⟨(xdata h).1,by simp [expo (xMem h)]⟩
  refine ⟨X,Finset.filter_subset _ _,boundHi,(mul_le_mul_iff_right₀ Mpos).mp lhs,?_,?_⟩
  · intro p r hp hr pr d
    have rlo := (opt r hr).1
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr,
      succDiv (oddData hp).1 (oddData hp).2 pr (by omega) d⟩
  · intro p q r hp hq ne pr r2 rz ry dp dq
    exact ne (pairOddCollision hn (oddData hp).1 (oddData hq).1 (oddData hp).2 (oddData hq).2
      (cp pr r2) (simple r pr r2 rz ry) dp dq)

set_option maxHeartbeats 3000000 in
theorem pairWindow64000000000 (p : ℕ) (hp : p.Prime) (lo : 40422<p) (cap : p≤64000000000)
    (residue : p%3=1)
    (available : ∀q : ℕ, q.Prime → q≠2 → q∣p+1 → q∈[223,7933,19423] ++ 65537 :: ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]: List ℕ))
    (sq : ∀q : ℕ, q.Prime → q≠2 → q≠65537 → ¬q^2∣p+1) : p∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]: List ℕ) := by
  let slots : List ℕ := [223,7933,19423]
  let cands : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]
  let bases := slots ++ cands
  let testDivisors : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,89,97,103,107,109,113,127,131,157,167,181,229,233,281,293,373,383,401,439,761,839,991,1697,1879,2017,2089,2693,3079,3623,3911,4789,6917,8941,9241,19379,20479,21647,24733,27823,28201,30241,33773,69383,90841,115831]

  let subsetProducts (limit : ℕ) (L : List ℕ) : List ℕ :=
    L.foldr (fun q rest => rest ++ ((rest.map (q * ·)).filter (· ≤ limit))) [1]
  have subNil (limit : ℕ) : subsetProducts limit [] = [1] := rfl
  have subCons (limit q : ℕ) (qs : List ℕ) : subsetProducts limit (q::qs) =
      subsetProducts limit qs ++ (((subsetProducts limit qs).map (q * ·)).filter (· ≤ limit)) := rfl

  have product_mem {L : List ℕ} {T : Finset ℕ} {limit : ℕ}
      (allowed : ∀ x ∈ T, x ∈ L) (pos : ∀ x ∈ T, 0 < x) (cap : ∏ x ∈ T, x ≤ limit) :
      (∏ x ∈ T, x) ∈ subsetProducts limit L := by
    induction L generalizing T with
    | nil =>
      have ht : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => List.not_mem_nil (allowed x hx))
      simp [ht,subNil]
    | cons q qs ih =>
      rw [subCons, List.mem_append]
      by_cases hq : q ∈ T
      · right
        have allow : ∀ x ∈ T.erase q, x ∈ qs := by
          intro x hx
          exact (List.mem_cons.mp (allowed x (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
        have eq := Finset.mul_prod_erase T (fun x : ℕ => x) hq
        have le : (∏ x ∈ T.erase q, x) ≤ ∏ x ∈ T, x := by
          rw [← eq]
          exact Nat.le_mul_of_pos_left _ (pos q hq)
        refine List.mem_filter.mpr ⟨?_, by simpa using cap⟩
        exact List.mem_map.mpr ⟨_, ih allow (fun x hx => pos x (Finset.mem_erase.mp hx).2) (le.trans cap),eq⟩
      · left
        exact ih (fun x hx => (List.mem_cons.mp (allowed x hx)).resolve_left (fun e => hq (e ▸ hx))) pos cap

  let oddProducts : List ℕ := [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,20366205193,63463,16636635061,9861071329,8318158873,19423,20366433379,19722560929,10183226401,5091681181,3018004009,2545792033,1232641849,7933,8318329609,8055350659,4159168771,2079612151,1232653339,1039786243,503451979,154082659,223,26072616103,26072317729,14965162273,7482579241,3863544799,3741311809,1931772511,1811514409,935322433,233831779,226439329,116916001,58458781,34650409,29228833,14152249,4331329,1769059]
  have productTable : subsetProducts 32000000000 bases = oddProducts := by
    have h0 : subsetProducts 32000000000 [] = [1] := rfl
    have h1 : subsetProducts 32000000000 [61816720351] = [1] := by
      rw [subCons,h0]
      decide
    have h2 : subsetProducts 32000000000 [59860992511,61816720351] = [1] := by
      rw [subCons,h1]
      decide
    have h3 : subsetProducts 32000000000 [39444906847,59860992511,61816720351] = [1] := by
      rw [subCons,h2]
      decide
    have h4 : subsetProducts 32000000000 [34360786951,39444906847,59860992511,61816720351] = [1] := by
      rw [subCons,h3]
      decide
    have h5 : subsetProducts 32000000000 [34360131583,34360786951,39444906847,59860992511,61816720351] = [1] := by
      rw [subCons,h4]
      decide
    have h6 : subsetProducts 32000000000 [33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1] := by
      rw [subCons,h5]
      decide
    have h7 : subsetProducts 32000000000 [28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951] := by
      rw [subCons,h6]
      decide
    have h8 : subsetProducts 32000000000 [17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327] := by
      rw [subCons,h7]
      decide
    have h9 : subsetProducts 32000000000 [16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663] := by
      rw [subCons,h8]
      decide
    have h10 : subsetProducts 32000000000 [16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317] := by
      rw [subCons,h9]
      decide
    have h11 : subsetProducts 32000000000 [15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087] := by
      rw [subCons,h10]
      decide
    have h12 : subsetProducts 32000000000 [7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967] := by
      rw [subCons,h11]
      decide
    have h13 : subsetProducts 32000000000 [7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927] := by
      rw [subCons,h12]
      decide
    have h14 : subsetProducts 32000000000 [5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143] := by
      rw [subCons,h13]
      decide
    have h15 : subsetProducts 32000000000 [4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087] := by
      rw [subCons,h14]
      decide
    have h16 : subsetProducts 32000000000 [4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831] := by
      rw [subCons,h15]
      decide
    have h17 : subsetProducts 32000000000 [3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951] := by
      rw [subCons,h16]
      decide
    have h18 : subsetProducts 32000000000 [2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647] := by
      rw [subCons,h17]
      decide
    have h19 : subsetProducts 32000000000 [2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503] := by
      rw [subCons,h18]
      decide
    have h20 : subsetProducts 32000000000 [2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083] := by
      rw [subCons,h19]
      decide
    have h21 : subsetProducts 32000000000 [1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087] := by
      rw [subCons,h20]
      decide
    have h22 : subsetProducts 32000000000 [1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207] := by
      rw [subCons,h21]
      decide
    have h23 : subsetProducts 32000000000 [1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343] := by
      rw [subCons,h22]
      decide
    have h24 : subsetProducts 32000000000 [636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863] := by
      rw [subCons,h23]
      decide
    have h25 : subsetProducts 32000000000 [554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111] := by
      rw [subCons,h24]
      decide
    have h26 : subsetProducts 32000000000 [536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807] := by
      rw [subCons,h25]
      decide
    have h27 : subsetProducts 32000000000 [277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023] := by
      rw [subCons,h26]
      decide
    have h28 : subsetProducts 32000000000 [116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561] := by
      rw [subCons,h27]
      decide
    have h29 : subsetProducts 32000000000 [116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223] := by
      rw [subCons,h28]
      decide
    have h30 : subsetProducts 32000000000 [67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351] := by
      rw [subCons,h29]
      decide
    have h31 : subsetProducts 32000000000 [33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167] := by
      rw [subCons,h30]
      decide
    have h32 : subsetProducts 32000000000 [17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313] := by
      rw [subCons,h31]
      decide
    have h33 : subsetProducts 32000000000 [16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183] := by
      rw [subCons,h32]
      decide
    have h34 : subsetProducts 32000000000 [8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657] := by
      rw [subCons,h33]
      decide
    have h35 : subsetProducts 32000000000 [8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383] := by
      rw [subCons,h34]
      decide
    have h36 : subsetProducts 32000000000 [4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271] := by
      rw [subCons,h35]
      decide
    have h37 : subsetProducts 32000000000 [1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573] := by
      rw [subCons,h36]
      decide
    have h38 : subsetProducts 32000000000 [1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423] := by
      rw [subCons,h37]
      decide
    have h39 : subsetProducts 32000000000 [524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287] := by
      rw [subCons,h38]
      decide
    have h40 : subsetProducts 32000000000 [262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147] := by
      rw [subCons,h39]
      decide
    have h41 : subsetProducts 32000000000 [155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383] := by
      rw [subCons,h40]
      decide
    have h42 : subsetProducts 32000000000 [131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,20366205193] := by
      rw [subCons,h41]
      decide
    have h43 : subsetProducts 32000000000 [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,20366205193,63463,16636635061,9861071329,8318158873] := by
      rw [subCons,h42]
      decide
    have h44 : subsetProducts 32000000000 [19423,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,20366205193,63463,16636635061,9861071329,8318158873,19423,20366433379,19722560929,10183226401,5091681181,3018004009,2545792033,1232641849] := by
      rw [subCons,h43]
      decide
    have h45 : subsetProducts 32000000000 [7933,19423,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,20366205193,63463,16636635061,9861071329,8318158873,19423,20366433379,19722560929,10183226401,5091681181,3018004009,2545792033,1232641849,7933,8318329609,8055350659,4159168771,2079612151,1232653339,1039786243,503451979,154082659] := by
      rw [subCons,h44]
      decide
    have h46 : subsetProducts 32000000000 [223,7933,19423,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,20366205193,63463,16636635061,9861071329,8318158873,19423,20366433379,19722560929,10183226401,5091681181,3018004009,2545792033,1232641849,7933,8318329609,8055350659,4159168771,2079612151,1232653339,1039786243,503451979,154082659,223,26072616103,26072317729,14965162273,7482579241,3863544799,3741311809,1931772511,1811514409,935322433,233831779,226439329,116916001,58458781,34650409,29228833,14152249,4331329,1769059] := by
      rw [subCons,h45]
      decide
    exact h46

  let coveredRow (u : ℕ) : Prop := ∀ k ∈ List.range 36, ∀ j ∈ List.range 3,
      let p := 2^k*65537^j*u-1
      0 < k → 40422 < p → p ≤ 64000000000 → p%3=1 →
      p ∈ cands ∨ ∃ d ∈ testDivisors, 1<d ∧ d<p ∧ d∣p
  let checkEntry (u k j : ℕ) : Bool :=
    let p := 2^k*65537^j*u-1
    if k=0 ∨ p≤40422 ∨ 64000000000<p ∨ p%3≠1 then true
    else if p∈cands then true
    else testDivisors.any fun d => decide (1<d ∧ d<p ∧ p%d=0)
  let checkRow (u : ℕ) : Bool :=
    (List.range 36).all fun k => (List.range 3).all fun j => checkEntry u k j
  have rowSound {u : ℕ} (ok : checkRow u = true) : coveredRow u := by
    intro k hk j hj
    dsimp only
    intro kp l h r
    have val : checkEntry u k j = true := List.all_eq_true.mp (List.all_eq_true.mp ok k hk) j hj
    unfold checkEntry at val
    dsimp only at val
    rw [if_neg (by omega)] at val
    by_cases mem : 2^k*65537^j*u-1 ∈ cands
    · exact Or.inl mem
    · rw [if_neg mem] at val
      obtain ⟨d,hd,w⟩ := List.any_eq_true.mp val
      have w' := of_decide_eq_true w
      exact Or.inr ⟨d,hd,w'.1,w'.2.1,Nat.dvd_of_mod_eq_zero w'.2.2⟩
  have coverTable : ∀u∈oddProducts,coveredRow u := by
    intro u hu
    apply rowSound
    simp only [oddProducts,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide

  let a := (p+1)/2
  let k := a.factorization 2
  let m := a / 2^k
  let j := m.factorization 65537
  let t := m / 65537^j
  have odd := hp.eq_two_or_odd.resolve_left (show p≠2 by omega)
  have ha : 2*a=p+1 := by dsimp [a]; omega
  have ha0 : 0<a := by omega
  have em : 2^k*m=a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have dm : m∣a := Nat.ordCompl_dvd a 2
  have hm : m≠0 := (Nat.ordCompl_pos 2 ha0.ne').ne'
  have m2 : ¬2∣m := Nat.not_dvd_ordCompl Nat.prime_two ha0.ne'
  have et : 65537^j*t=m := Nat.ordProj_mul_ordCompl_eq_self m 65537
  have dt : t∣m := Nat.ordCompl_dvd m 65537
  have tz : ¬65537∣t := Nat.not_dvd_ordCompl (by norm_num : Nat.Prime 65537) hm
  have da : a∣p+1 := ha ▸ dvd_mul_left a 2
  have dshift := dt.trans (dm.trans da)
  have t2 : ¬2∣t := fun h => m2 (h.trans dt)
  have ss : Squarefree t := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r hr hd
    have dr := (dvd_mul_right r r).trans hd
    have r2 : r≠2 := by rintro rfl; exact t2 dr
    have rz : r≠65537 := by rintro rfl; exact tz dr
    exact sq r hr r2 rz (by simpa only [pow_two] using hd.trans dshift)
  have allow (r : ℕ) (hr : r∈t.primeFactors) : r∈bases := by
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp hr
    have r2 : r≠2 := by rintro rfl; exact t2 div
    have rz : r≠65537 := by rintro rfl; exact tz div
    rcases List.mem_append.mp (available r pr r2 (div.trans dshift)) with h|h
    · exact List.mem_append_left cands h
    · exact List.mem_append_right slots ((List.mem_cons.mp h).resolve_left rz)
  have eq := Nat.prod_primeFactors_of_squarefree ss
  have bound : ∏r∈t.primeFactors,r ≤ 32000000000 := by
    rw [eq]
    have le := Nat.le_of_dvd ha0 (dt.trans dm)
    clear * - le ha cap
    omega
  have mem := product_mem (L:=bases) allow (fun r hr=>(Nat.mem_primeFactors.mp hr).1.pos) bound
  rw [productTable,eq] at mem
  have hk : k+1<36 := by
    by_contra! h
    have hlarge : (2:ℕ)^35≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have le := Nat.le_of_dvd ha0 (show 2^k∣a from ⟨m,em.symm⟩)
    norm_num at hlarge
    clear * - hlarge le ha cap
    omega
  have hj : j<3 := by
    by_contra! h
    have hlarge : (65537:ℕ)^3≤65537^j := Nat.pow_le_pow_right (by decide) h
    have le := Nat.le_of_dvd ha0 ((show 65537^j∣m from ⟨t,et.symm⟩).trans dm)
    norm_num at hlarge
    clear * - hlarge le ha cap
    omega
  have form : 2^(k+1)*65537^j*t-1=p := by rw [mul_assoc,et,pow_succ',mul_assoc,em,ha]; omega
  have row := coverTable t mem (k+1) (List.mem_range.mpr hk) j (List.mem_range.mpr hj)
  dsimp only at row
  rw [form] at row
  rcases row (by omega) lo cap residue with hc|⟨d,_,hd1,hdp,hd⟩
  · exact hc
  · rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega

set_option maxHeartbeats 3000000 in
theorem pairWindow240000000000 (p : ℕ) (hp : p.Prime) (lo : 40422<p) (cap : p≤240000000000)
    (residue : p%3=1)
    (available : ∀q : ℕ, q.Prime → q≠2 → q∣p+1 → q∈[223,7933,19423] ++ 65537 :: ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927]: List ℕ))
    (sq : ∀q : ℕ, q.Prime → q≠2 → q≠65537 → ¬q^2∣p+1) : p∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927]: List ℕ) := by
  let slots : List ℕ := [223,7933,19423]
  let cands : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927]
  let bases := slots ++ cands
  let testDivisors : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,89,97,103,107,109,113,127,131,157,167,181,223,229,233,251,277,281,283,293,373,383,401,439,761,839,883,971,991,1049,1511,1601,1697,1879,2017,2089,2693,2753,3079,3391,3623,3911,4159,4789,6373,6917,8941,9241,13477,19379,20479,20897,21647,24733,27823,28201,30241,33773,34819,69383,83903,90841,96589,115831,447263]

  let subsetProducts (limit : ℕ) (L : List ℕ) : List ℕ :=
    L.foldr (fun q rest => rest ++ ((rest.map (q * ·)).filter (· ≤ limit))) [1]
  have subNil (limit : ℕ) : subsetProducts limit [] = [1] := rfl
  have subCons (limit q : ℕ) (qs : List ℕ) : subsetProducts limit (q::qs) =
      subsetProducts limit qs ++ (((subsetProducts limit qs).map (q * ·)).filter (· ≤ limit)) := rfl

  have product_mem {L : List ℕ} {T : Finset ℕ} {limit : ℕ}
      (allowed : ∀ x ∈ T, x ∈ L) (pos : ∀ x ∈ T, 0 < x) (cap : ∏ x ∈ T, x ≤ limit) :
      (∏ x ∈ T, x) ∈ subsetProducts limit L := by
    induction L generalizing T with
    | nil =>
      have ht : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => List.not_mem_nil (allowed x hx))
      simp [ht,subNil]
    | cons q qs ih =>
      rw [subCons, List.mem_append]
      by_cases hq : q ∈ T
      · right
        have allow : ∀ x ∈ T.erase q, x ∈ qs := by
          intro x hx
          exact (List.mem_cons.mp (allowed x (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
        have eq := Finset.mul_prod_erase T (fun x : ℕ => x) hq
        have le : (∏ x ∈ T.erase q, x) ≤ ∏ x ∈ T, x := by
          rw [← eq]
          exact Nat.le_mul_of_pos_left _ (pos q hq)
        refine List.mem_filter.mpr ⟨?_, by simpa using cap⟩
        exact List.mem_map.mpr ⟨_, ih allow (fun x hx => pos x (Finset.mem_erase.mp hx).2) (le.trans cap),eq⟩
      · left
        exact ih (fun x hx => (List.mem_cons.mp (allowed x hx)).resolve_left (fun e => hq (e ▸ hx))) pos cap

  let oddProducts : List ℕ := [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,81465286921,40733187301,131071,68718821377,34359869437,20366205193,63463,66545588299,64441789849,33272825881,16636635061,9861071329,8318158873,19423,81465325633,20366433379,19722560929,10183226401,5091681181,3018004009,2545792033,1232641849,7933,68720857981,64442797339,33273151843,8318329609,8055350659,4159168771,2079612151,1232653339,1039786243,503451979,154082659,223,119721297961,61816720129,26072616103,26072317729,14965162273,7482579241,3863544799,3741311809,1931772511,1811514409,935322433,233831779,226439329,116916001,58458781,34650409,29228833,14152249,4331329,1769059,112269791317,34360432957]
  have productTable : subsetProducts 120000000000 bases = oddProducts := by
    have h0 : subsetProducts 120000000000 [] = [1] := rfl
    have h1 : subsetProducts 120000000000 [239447164927] = [1] := by
      rw [subCons,h0]
      decide
    have h2 : subsetProducts 120000000000 [141928988671,239447164927] = [1] := by
      rw [subCons,h1]
      decide
    have h3 : subsetProducts 120000000000 [137437872127,141928988671,239447164927] = [1] := by
      rw [subCons,h2]
      decide
    have h4 : subsetProducts 120000000000 [119723583487,137437872127,141928988671,239447164927] = [1,119723583487] := by
      rw [subCons,h3]
      decide
    have h5 : subsetProducts 120000000000 [119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887] := by
      rw [subCons,h4]
      decide
    have h6 : subsetProducts 120000000000 [68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873] := by
      rw [subCons,h5]
      decide
    have h7 : subsetProducts 120000000000 [68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447] := by
      rw [subCons,h6]
      decide
    have h8 : subsetProducts 120000000000 [61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351] := by
      rw [subCons,h7]
      decide
    have h9 : subsetProducts 120000000000 [59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511] := by
      rw [subCons,h8]
      decide
    have h10 : subsetProducts 120000000000 [39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847] := by
      rw [subCons,h9]
      decide
    have h11 : subsetProducts 120000000000 [34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951] := by
      rw [subCons,h10]
      decide
    have h12 : subsetProducts 120000000000 [34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583] := by
      rw [subCons,h11]
      decide
    have h13 : subsetProducts 120000000000 [33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167] := by
      rw [subCons,h12]
      decide
    have h14 : subsetProducts 120000000000 [28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951] := by
      rw [subCons,h13]
      decide
    have h15 : subsetProducts 120000000000 [17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327] := by
      rw [subCons,h14]
      decide
    have h16 : subsetProducts 120000000000 [16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663] := by
      rw [subCons,h15]
      decide
    have h17 : subsetProducts 120000000000 [16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317] := by
      rw [subCons,h16]
      decide
    have h18 : subsetProducts 120000000000 [15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087] := by
      rw [subCons,h17]
      decide
    have h19 : subsetProducts 120000000000 [7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967] := by
      rw [subCons,h18]
      decide
    have h20 : subsetProducts 120000000000 [7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927] := by
      rw [subCons,h19]
      decide
    have h21 : subsetProducts 120000000000 [5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143] := by
      rw [subCons,h20]
      decide
    have h22 : subsetProducts 120000000000 [4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087] := by
      rw [subCons,h21]
      decide
    have h23 : subsetProducts 120000000000 [4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831] := by
      rw [subCons,h22]
      decide
    have h24 : subsetProducts 120000000000 [3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951] := by
      rw [subCons,h23]
      decide
    have h25 : subsetProducts 120000000000 [2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647] := by
      rw [subCons,h24]
      decide
    have h26 : subsetProducts 120000000000 [2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503] := by
      rw [subCons,h25]
      decide
    have h27 : subsetProducts 120000000000 [2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083] := by
      rw [subCons,h26]
      decide
    have h28 : subsetProducts 120000000000 [1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087] := by
      rw [subCons,h27]
      decide
    have h29 : subsetProducts 120000000000 [1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207] := by
      rw [subCons,h28]
      decide
    have h30 : subsetProducts 120000000000 [1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343] := by
      rw [subCons,h29]
      decide
    have h31 : subsetProducts 120000000000 [636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863] := by
      rw [subCons,h30]
      decide
    have h32 : subsetProducts 120000000000 [554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111] := by
      rw [subCons,h31]
      decide
    have h33 : subsetProducts 120000000000 [536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807] := by
      rw [subCons,h32]
      decide
    have h34 : subsetProducts 120000000000 [277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023] := by
      rw [subCons,h33]
      decide
    have h35 : subsetProducts 120000000000 [116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561] := by
      rw [subCons,h34]
      decide
    have h36 : subsetProducts 120000000000 [116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223] := by
      rw [subCons,h35]
      decide
    have h37 : subsetProducts 120000000000 [67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351] := by
      rw [subCons,h36]
      decide
    have h38 : subsetProducts 120000000000 [33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167] := by
      rw [subCons,h37]
      decide
    have h39 : subsetProducts 120000000000 [17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313] := by
      rw [subCons,h38]
      decide
    have h40 : subsetProducts 120000000000 [16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183] := by
      rw [subCons,h39]
      decide
    have h41 : subsetProducts 120000000000 [8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657] := by
      rw [subCons,h40]
      decide
    have h42 : subsetProducts 120000000000 [8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383] := by
      rw [subCons,h41]
      decide
    have h43 : subsetProducts 120000000000 [4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271] := by
      rw [subCons,h42]
      decide
    have h44 : subsetProducts 120000000000 [1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573] := by
      rw [subCons,h43]
      decide
    have h45 : subsetProducts 120000000000 [1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423] := by
      rw [subCons,h44]
      decide
    have h46 : subsetProducts 120000000000 [524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287] := by
      rw [subCons,h45]
      decide
    have h47 : subsetProducts 120000000000 [262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147] := by
      rw [subCons,h46]
      decide
    have h48 : subsetProducts 120000000000 [155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,81465286921,40733187301] := by
      rw [subCons,h47]
      decide
    have h49 : subsetProducts 120000000000 [131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,81465286921,40733187301,131071,68718821377,34359869437,20366205193] := by
      rw [subCons,h48]
      decide
    have h50 : subsetProducts 120000000000 [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,81465286921,40733187301,131071,68718821377,34359869437,20366205193,63463,66545588299,64441789849,33272825881,16636635061,9861071329,8318158873] := by
      rw [subCons,h49]
      decide
    have h51 : subsetProducts 120000000000 [19423,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,81465286921,40733187301,131071,68718821377,34359869437,20366205193,63463,66545588299,64441789849,33272825881,16636635061,9861071329,8318158873,19423,81465325633,20366433379,19722560929,10183226401,5091681181,3018004009,2545792033,1232641849] := by
      rw [subCons,h50]
      decide
    have h52 : subsetProducts 120000000000 [7933,19423,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,81465286921,40733187301,131071,68718821377,34359869437,20366205193,63463,66545588299,64441789849,33272825881,16636635061,9861071329,8318158873,19423,81465325633,20366433379,19722560929,10183226401,5091681181,3018004009,2545792033,1232641849,7933,68720857981,64442797339,33273151843,8318329609,8055350659,4159168771,2079612151,1232653339,1039786243,503451979,154082659] := by
      rw [subCons,h51]
      decide
    have h53 : subsetProducts 120000000000 [223,7933,19423,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927] = [1,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,81465286921,40733187301,131071,68718821377,34359869437,20366205193,63463,66545588299,64441789849,33272825881,16636635061,9861071329,8318158873,19423,81465325633,20366433379,19722560929,10183226401,5091681181,3018004009,2545792033,1232641849,7933,68720857981,64442797339,33273151843,8318329609,8055350659,4159168771,2079612151,1232653339,1039786243,503451979,154082659,223,119721297961,61816720129,26072616103,26072317729,14965162273,7482579241,3863544799,3741311809,1931772511,1811514409,935322433,233831779,226439329,116916001,58458781,34650409,29228833,14152249,4331329,1769059,112269791317,34360432957] := by
      rw [subCons,h52]
      decide
    exact h53

  let coveredRow (u : ℕ) : Prop := ∀ k ∈ List.range 38, ∀ j ∈ List.range 3,
      let p := 2^k*65537^j*u-1
      0 < k → 40422 < p → p ≤ 240000000000 → p%3=1 →
      p ∈ cands ∨ ∃ d ∈ testDivisors, 1<d ∧ d<p ∧ d∣p
  let checkEntry (u k j : ℕ) : Bool :=
    let p := 2^k*65537^j*u-1
    if k=0 ∨ p≤40422 ∨ 240000000000<p ∨ p%3≠1 then true
    else if p∈cands then true
    else testDivisors.any fun d => decide (1<d ∧ d<p ∧ p%d=0)
  let checkRow (u : ℕ) : Bool :=
    (List.range 38).all fun k => (List.range 3).all fun j => checkEntry u k j
  have rowSound {u : ℕ} (ok : checkRow u = true) : coveredRow u := by
    intro k hk j hj
    dsimp only
    intro kp l h r
    have val : checkEntry u k j = true := List.all_eq_true.mp (List.all_eq_true.mp ok k hk) j hj
    unfold checkEntry at val
    dsimp only at val
    rw [if_neg (by omega)] at val
    by_cases mem : 2^k*65537^j*u-1 ∈ cands
    · exact Or.inl mem
    · rw [if_neg mem] at val
      obtain ⟨d,hd,w⟩ := List.any_eq_true.mp val
      have w' := of_decide_eq_true w
      exact Or.inr ⟨d,hd,w'.1,w'.2.1,Nat.dvd_of_mod_eq_zero w'.2.2⟩
  have coverTable : ∀u∈oddProducts,coveredRow u := by
    intro u hu
    apply rowSound
    simp only [oddProducts,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide

  let a := (p+1)/2
  let k := a.factorization 2
  let m := a / 2^k
  let j := m.factorization 65537
  let t := m / 65537^j
  have odd := hp.eq_two_or_odd.resolve_left (show p≠2 by omega)
  have ha : 2*a=p+1 := by dsimp [a]; omega
  have ha0 : 0<a := by omega
  have em : 2^k*m=a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have dm : m∣a := Nat.ordCompl_dvd a 2
  have hm : m≠0 := (Nat.ordCompl_pos 2 ha0.ne').ne'
  have m2 : ¬2∣m := Nat.not_dvd_ordCompl Nat.prime_two ha0.ne'
  have et : 65537^j*t=m := Nat.ordProj_mul_ordCompl_eq_self m 65537
  have dt : t∣m := Nat.ordCompl_dvd m 65537
  have tz : ¬65537∣t := Nat.not_dvd_ordCompl (by norm_num : Nat.Prime 65537) hm
  have da : a∣p+1 := ha ▸ dvd_mul_left a 2
  have dshift := dt.trans (dm.trans da)
  have t2 : ¬2∣t := fun h => m2 (h.trans dt)
  have ss : Squarefree t := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r hr hd
    have dr := (dvd_mul_right r r).trans hd
    have r2 : r≠2 := by rintro rfl; exact t2 dr
    have rz : r≠65537 := by rintro rfl; exact tz dr
    exact sq r hr r2 rz (by simpa only [pow_two] using hd.trans dshift)
  have allow (r : ℕ) (hr : r∈t.primeFactors) : r∈bases := by
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp hr
    have r2 : r≠2 := by rintro rfl; exact t2 div
    have rz : r≠65537 := by rintro rfl; exact tz div
    rcases List.mem_append.mp (available r pr r2 (div.trans dshift)) with h|h
    · exact List.mem_append_left cands h
    · exact List.mem_append_right slots ((List.mem_cons.mp h).resolve_left rz)
  have eq := Nat.prod_primeFactors_of_squarefree ss
  have bound : ∏r∈t.primeFactors,r ≤ 120000000000 := by
    rw [eq]
    have le := Nat.le_of_dvd ha0 (dt.trans dm)
    clear * - le ha cap
    omega
  have mem := product_mem (L:=bases) allow (fun r hr=>(Nat.mem_primeFactors.mp hr).1.pos) bound
  rw [productTable,eq] at mem
  have hk : k+1<38 := by
    by_contra! h
    have hlarge : (2:ℕ)^37≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have le := Nat.le_of_dvd ha0 (show 2^k∣a from ⟨m,em.symm⟩)
    norm_num at hlarge
    clear * - hlarge le ha cap
    omega
  have hj : j<3 := by
    by_contra! h
    have hlarge : (65537:ℕ)^3≤65537^j := Nat.pow_le_pow_right (by decide) h
    have le := Nat.le_of_dvd ha0 ((show 65537^j∣m from ⟨t,et.symm⟩).trans dm)
    norm_num at hlarge
    clear * - hlarge le ha cap
    omega
  have form : 2^(k+1)*65537^j*t-1=p := by rw [mul_assoc,et,pow_succ',mul_assoc,em,ha]; omega
  have row := coverTable t mem (k+1) (List.mem_range.mpr hk) j (List.mem_range.mpr hj)
  dsimp only at row
  rw [form] at row
  rcases row (by omega) lo cap residue with hc|⟨d,_,hd1,hdp,hd⟩
  · exact hc
  · rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega

set_option maxHeartbeats 1800000 in
theorem pairSimpleGap63463 (X : Finset ℕ)
    (sub : X ⊆ ([131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000201432748:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r≠63463 → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000201432748 lo
  have high := aboveWeightWindow X hi
  by_cases m131071 : 131071∈X
  · by_cases m155383 : 155383∈X
    · by_cases m262147 : 262147∈X
      · by_cases m524287 : 524287∈X
        · by_cases m1015423 : 1015423∈X
          · exact high [131071,155383,262147,524287,1015423] (by simp [m131071, m155383, m262147, m524287, m1015423]) (by decide) (by decide) (by decide)
          · by_cases m1048573 : 1048573∈X
            · exact high [131071,155383,262147,524287,1048573] (by simp [m131071, m155383, m262147, m524287, m1048573]) (by decide) (by decide) (by decide)
            · by_cases m4194271 : 4194271∈X
              · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                by_cases m16777183 : 16777183∈X
                · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                  by_cases m33554167 : 33554167∈X
                  · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) h m4194271 (by decide) pairPrime131071 (by decide) (by decide) (by decide) (by decide) (by decide)
                    exact low [1015423,1048573,8123383,8662657,17325313,67108351] (by simp [m1015423, m1048573, m8123383, m8662657, m17325313, m67108351]) (by decide)
                  · exact low [1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m1015423, m1048573, m8123383, m8662657, m17325313, m33554167]) (by decide)
                · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                  exact low [1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m1015423, m1048573, m8123383, m8662657, m16777183, m17325313]) (by decide)
              · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                exact low [1015423,1048573,4194271,8123383] (by simp [m1015423, m1048573, m4194271, m8123383]) (by decide)
        · by_cases m1015423 : 1015423∈X
          · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
            exact low [524287,1048573] (by simp [m524287, m1048573]) (by decide)
          · exact low [524287,1015423] (by simp [m524287, m1015423]) (by decide)
      · exact low [262147] (by simp [m262147]) (by decide)
    · exact low [155383] (by simp [m155383]) (by decide)
  · exact low [131071] (by simp [m131071]) (by decide)

set_option maxHeartbeats 1800000 in
theorem pairSimpleGap131071 (X : Finset ℕ)
    (sub : X ⊆ ([63463,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000201440931:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([63463,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r≠131071 → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000201440931 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m155383 : 155383∈X
    · exact high [63463,155383] (by simp [m63463, m155383]) (by decide) (by decide) (by decide)
    · by_cases m262147 : 262147∈X
      · by_cases m524287 : 524287∈X
        · exact high [63463,262147,524287] (by simp [m63463, m262147, m524287]) (by decide) (by decide) (by decide)
        · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
          have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
          by_cases m4194271 : 4194271∈X
          · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
            exact low [155383,524287,1015423,1048573,8123383] (by simp [m155383, m524287, m1015423, m1048573, m8123383]) (by decide)
          · exact low [155383,524287,1015423,1048573,4194271] (by simp [m155383, m524287, m1015423, m1048573, m4194271]) (by decide)
      · by_cases m524287 : 524287∈X
        · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
          exact low [155383,262147,1015423] (by simp [m155383, m262147, m1015423]) (by decide)
        · exact low [155383,262147,524287] (by simp [m155383, m262147, m524287]) (by decide)
  · exact low [63463] (by simp [m63463]) (by decide)

set_option maxHeartbeats 1800000 in
theorem pairSimpleGap155383 (X : Finset ℕ)
    (sub : X ⊆ ([63463,131071,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000201441799:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([63463,131071,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r≠155383 → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,131071,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000201441799 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463, m131071]) (by decide) (by decide) (by decide)
    · by_cases m262147 : 262147∈X
      · by_cases m524287 : 524287∈X
        · exact high [63463,262147,524287] (by simp [m63463, m262147, m524287]) (by decide) (by decide) (by decide)
        · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
          have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
          have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) pairPrime131071 (by decide))
          exact low [131071,524287,1015423,1048573,4194271] (by simp [m131071, m524287, m1015423, m1048573, m4194271]) (by decide)
      · by_cases m524287 : 524287∈X
        · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
          exact low [131071,262147,1015423] (by simp [m131071, m262147, m1015423]) (by decide)
        · exact low [131071,262147,524287] (by simp [m131071, m262147, m524287]) (by decide)
  · exact low [63463] (by simp [m63463]) (by decide)

set_option maxHeartbeats 1800000 in
theorem pairSimpleGap262147 (X : Finset ℕ)
    (sub : X ⊆ ([63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000201443405:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (_need : ∀ {p r : ℕ}, p∈X → r∈([63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r≠262147 → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000201443405 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463, m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463, m155383]) (by decide) (by decide) (by decide)
      · by_cases m524287 : 524287∈X
        · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
          exact low [131071,155383,1015423] (by simp [m131071, m155383, m1015423]) (by decide)
        · exact low [131071,155383,524287] (by simp [m131071, m155383, m524287]) (by decide)
  · exact low [63463] (by simp [m63463]) (by decide)

set_option maxHeartbeats 1800000 in
theorem pairSimpleGap524287 (X : Finset ℕ)
    (sub : X ⊆ ([63463,131071,155383,262147,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000202138911:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([63463,131071,155383,262147,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r≠524287 → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,131071,155383,262147,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000202138911 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463, m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463, m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
          by_cases m1048573 : 1048573∈X
          · exact high [63463,262147,1048573] (by simp [m63463, m262147, m1048573]) (by decide) (by decide) (by decide)
          · have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) pairPrime131071 (by decide))
            exact low [131071,155383,1015423,1048573,4194271] (by simp [m131071, m155383, m1015423, m1048573, m4194271]) (by decide)
        · exact low [131071,155383,262147] (by simp [m131071, m155383, m262147]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m1015423 : 1015423∈X
          · by_cases m1048573 : 1048573∈X
            · by_cases m4194271 : 4194271∈X
              · by_cases m8123383 : 8123383∈X
                · have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · exact high [131071,155383,262147,1015423,1048573,4194271,8123383,16777183] (by simp [m131071, m155383, m262147, m1015423, m1048573, m4194271, m8123383, m16777183]) (by decide) (by decide) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) h m4194271 (by decide) pairPrime131071 (by decide) (by decide) (by decide) (by decide) (by decide)
                      by_cases m116916223 : 116916223∈X
                      · exact high [131071,155383,262147,1015423,1048573,4194271,8123383,33554167,116916223] (by simp [m131071, m155383, m262147, m1015423, m1048573, m4194271, m8123383, m33554167, m116916223]) (by decide) (by decide) (by decide)
                      · by_cases m116917561 : 116917561∈X
                        · exact high [131071,155383,262147,1015423,1048573,4194271,8123383,33554167,116917561] (by simp [m131071, m155383, m262147, m1015423, m1048573, m4194271, m8123383, m33554167, m116917561]) (by decide) (by decide) (by decide)
                        · have m277205023 : 277205023∉X := fun h => m8662657 (need (p:=277205023) h (by decide) pairPrime8662657 (by decide))
                          have m536866807 : 536866807∉X := fun h => m67108351 (need (p:=536866807) h (by decide) pairPrime67108351 (by decide))
                          have m554410111 : 554410111∉X := fun h => clash (p:=554410111) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                          have m636452863 : 636452863∉X := fun h => clash (p:=636452863) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                          by_cases m1073733343 : 1073733343∈X
                          · by_cases m1073758207 : 1073758207∈X
                            · by_cases m1108813087 : 1108813087∈X
                              · have m2079620083 : 2079620083∉X := fun h => clash (p:=2079620083) (q:=1015423) h m1015423 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
                                by_cases m2147477503 : 2147477503∈X
                                · by_cases m2147483647 : 2147483647∈X
                                  · have m3741361951 : 3741361951∉X := fun h => m116917561 (need (p:=3741361951) h (by decide) pairPrime116917561 (by decide))
                                    by_cases m4295032831 : 4295032831∈X
                                    · have m4930645087 : 4930645087∉X := fun h => clash (p:=4930645087) (q:=1015423) h m1015423 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      have m5091590143 : 5091590143∉X := fun h => clash (p:=5091590143) (q:=1108813087) h m1108813087 (by decide) pairPrime155383 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      have m7482616927 : 7482616927∉X := fun h => clash (p:=7482616927) (q:=1108813087) h m1108813087 (by decide) pairPrime223 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      have m7482723967 : 7482723967∉X := fun h => clash (p:=7482723967) (q:=1108813087) h m1108813087 (by decide) pairPrime223 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      have m15454180087 : 15454180087∉X := fun h => clash (p:=15454180087) (q:=1108813087) h m1108813087 (by decide) pairPrime223 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      have m16110701317 : 16110701317∉X := fun h => clash (p:=16110701317) (q:=1015423) h m1015423 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      have m16636960663 : 16636960663∉X := fun h => m2079620083 (need (p:=16636960663) h (by decide) pairPrime2079620083 (by decide))
                                      by_cases m17180131327 : 17180131327∈X
                                      · have m28983805951 : 28983805951∉X := fun h => clash (p:=28983805951) (q:=1108813087) h m1108813087 (by decide) pairPrime223 (by decide) (by decide) (by decide) (by decide) (by decide)
                                        have m33273350167 : 33273350167∉X := fun h => clash (p:=33273350167) (q:=1015423) h m1015423 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
                                        by_cases m34360131583 : 34360131583∈X
                                        · by_cases m34360786951 : 34360786951∈X
                                          · have m39444906847 : 39444906847∉X := fun h => clash (p:=39444906847) (q:=1015423) h m1015423 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
                                            have m59860992511 : 59860992511∉X := fun h => clash (p:=59860992511) (q:=1108813087) h m1108813087 (by decide) pairPrime223 (by decide) (by decide) (by decide) (by decide) (by decide)
                                            have m61816720351 : 61816720351∉X := fun h => clash (p:=61816720351) (q:=1108813087) h m1108813087 (by decide) pairPrime223 (by decide) (by decide) (by decide) (by decide) (by decide)
                                            exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,2079620083,3741361951,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,28983805951,33273350167,39444906847,59860992511,61816720351] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m2079620083, m3741361951, m4930645087, m5091590143, m7482616927, m7482723967, m15454180087, m16110701317, m16636960663, m28983805951, m33273350167, m39444906847, m59860992511, m61816720351]) (by decide)
                                          · have m39444906847 : 39444906847∉X := fun h => clash (p:=39444906847) (q:=1015423) h m1015423 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
                                            exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,2079620083,3741361951,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,28983805951,33273350167,34360786951,39444906847] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m2079620083, m3741361951, m4930645087, m5091590143, m7482616927, m7482723967, m15454180087, m16110701317, m16636960663, m28983805951, m33273350167, m34360786951, m39444906847]) (by decide)
                                        · by_cases m34360786951 : 34360786951∈X
                                          · have m39444906847 : 39444906847∉X := fun h => clash (p:=39444906847) (q:=1015423) h m1015423 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
                                            exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,2079620083,3741361951,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,28983805951,33273350167,34360131583,39444906847] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m2079620083, m3741361951, m4930645087, m5091590143, m7482616927, m7482723967, m15454180087, m16110701317, m16636960663, m28983805951, m33273350167, m34360131583, m39444906847]) (by decide)
                                          · exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,2079620083,3741361951,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,28983805951,33273350167,34360131583,34360786951] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m2079620083, m3741361951, m4930645087, m5091590143, m7482616927, m7482723967, m15454180087, m16110701317, m16636960663, m28983805951, m33273350167, m34360131583, m34360786951]) (by decide)
                                      · have m28983805951 : 28983805951∉X := fun h => clash (p:=28983805951) (q:=1108813087) h m1108813087 (by decide) pairPrime223 (by decide) (by decide) (by decide) (by decide) (by decide)
                                        have m33273350167 : 33273350167∉X := fun h => clash (p:=33273350167) (q:=1015423) h m1015423 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
                                        exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,2079620083,3741361951,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m2079620083, m3741361951, m4930645087, m5091590143, m7482616927, m7482723967, m15454180087, m16110701317, m16636960663, m17180131327, m28983805951, m33273350167]) (by decide)
                                    · have m4930645087 : 4930645087∉X := fun h => clash (p:=4930645087) (q:=1015423) h m1015423 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      have m5091590143 : 5091590143∉X := fun h => clash (p:=5091590143) (q:=1108813087) h m1108813087 (by decide) pairPrime155383 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      have m7482616927 : 7482616927∉X := fun h => clash (p:=7482616927) (q:=1108813087) h m1108813087 (by decide) pairPrime223 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      have m7482723967 : 7482723967∉X := fun h => clash (p:=7482723967) (q:=1108813087) h m1108813087 (by decide) pairPrime223 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      have m15454180087 : 15454180087∉X := fun h => clash (p:=15454180087) (q:=1108813087) h m1108813087 (by decide) pairPrime223 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      have m16110701317 : 16110701317∉X := fun h => clash (p:=16110701317) (q:=1015423) h m1015423 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,2079620083,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m2079620083, m3741361951, m4295032831, m4930645087, m5091590143, m7482616927, m7482723967, m15454180087, m16110701317]) (by decide)
                                  · have m3741361951 : 3741361951∉X := fun h => m116917561 (need (p:=3741361951) h (by decide) pairPrime116917561 (by decide))
                                    by_cases m4295032831 : 4295032831∈X
                                    · have m4930645087 : 4930645087∉X := fun h => clash (p:=4930645087) (q:=1015423) h m1015423 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      have m5091590143 : 5091590143∉X := fun h => clash (p:=5091590143) (q:=1108813087) h m1108813087 (by decide) pairPrime155383 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      have m7482616927 : 7482616927∉X := fun h => clash (p:=7482616927) (q:=1108813087) h m1108813087 (by decide) pairPrime223 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,2079620083,2147483647,3741361951,4930645087,5091590143,7482616927] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m2079620083, m2147483647, m3741361951, m4930645087, m5091590143, m7482616927]) (by decide)
                                    · have m4930645087 : 4930645087∉X := fun h => clash (p:=4930645087) (q:=1015423) h m1015423 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      have m5091590143 : 5091590143∉X := fun h => clash (p:=5091590143) (q:=1108813087) h m1108813087 (by decide) pairPrime155383 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,2079620083,2147483647,3741361951,4295032831,4930645087,5091590143] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m2079620083, m2147483647, m3741361951, m4295032831, m4930645087, m5091590143]) (by decide)
                                · by_cases m2147483647 : 2147483647∈X
                                  · have m3741361951 : 3741361951∉X := fun h => m116917561 (need (p:=3741361951) h (by decide) pairPrime116917561 (by decide))
                                    by_cases m4295032831 : 4295032831∈X
                                    · have m4930645087 : 4930645087∉X := fun h => clash (p:=4930645087) (q:=1015423) h m1015423 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      have m5091590143 : 5091590143∉X := fun h => clash (p:=5091590143) (q:=1108813087) h m1108813087 (by decide) pairPrime155383 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      have m7482616927 : 7482616927∉X := fun h => clash (p:=7482616927) (q:=1108813087) h m1108813087 (by decide) pairPrime223 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,2079620083,2147477503,3741361951,4930645087,5091590143,7482616927] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m2079620083, m2147477503, m3741361951, m4930645087, m5091590143, m7482616927]) (by decide)
                                    · have m4930645087 : 4930645087∉X := fun h => clash (p:=4930645087) (q:=1015423) h m1015423 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      have m5091590143 : 5091590143∉X := fun h => clash (p:=5091590143) (q:=1108813087) h m1108813087 (by decide) pairPrime155383 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,2079620083,2147477503,3741361951,4295032831,4930645087,5091590143] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m2079620083, m2147477503, m3741361951, m4295032831, m4930645087, m5091590143]) (by decide)
                                  · have m3741361951 : 3741361951∉X := fun h => m116917561 (need (p:=3741361951) h (by decide) pairPrime116917561 (by decide))
                                    by_cases m4295032831 : 4295032831∈X
                                    · have m4930645087 : 4930645087∉X := fun h => clash (p:=4930645087) (q:=1015423) h m1015423 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,2079620083,2147477503,2147483647,3741361951,4930645087] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m2079620083, m2147477503, m2147483647, m3741361951, m4930645087]) (by decide)
                                    · exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,2079620083,2147477503,2147483647,3741361951,4295032831] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m2079620083, m2147477503, m2147483647, m3741361951, m4295032831]) (by decide)
                              · have m2079620083 : 2079620083∉X := fun h => clash (p:=2079620083) (q:=1015423) h m1015423 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
                                by_cases m2147477503 : 2147477503∈X
                                · by_cases m2147483647 : 2147483647∈X
                                  · have m3741361951 : 3741361951∉X := fun h => m116917561 (need (p:=3741361951) h (by decide) pairPrime116917561 (by decide))
                                    by_cases m4295032831 : 4295032831∈X
                                    · have m4930645087 : 4930645087∉X := fun h => clash (p:=4930645087) (q:=1015423) h m1015423 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1108813087,2079620083,3741361951,4930645087] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m1108813087, m2079620083, m3741361951, m4930645087]) (by decide)
                                    · exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1108813087,2079620083,3741361951,4295032831] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m1108813087, m2079620083, m3741361951, m4295032831]) (by decide)
                                  · exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1108813087,2079620083,2147483647] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m1108813087, m2079620083, m2147483647]) (by decide)
                                · exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1108813087,2079620083,2147477503] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m1108813087, m2079620083, m2147477503]) (by decide)
                            · by_cases m1108813087 : 1108813087∈X
                              · have m2079620083 : 2079620083∉X := fun h => clash (p:=2079620083) (q:=1015423) h m1015423 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
                                by_cases m2147477503 : 2147477503∈X
                                · by_cases m2147483647 : 2147483647∈X
                                  · have m3741361951 : 3741361951∉X := fun h => m116917561 (need (p:=3741361951) h (by decide) pairPrime116917561 (by decide))
                                    by_cases m4295032831 : 4295032831∈X
                                    · have m4930645087 : 4930645087∉X := fun h => clash (p:=4930645087) (q:=1015423) h m1015423 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073758207,2079620083,3741361951,4930645087] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m1073758207, m2079620083, m3741361951, m4930645087]) (by decide)
                                    · exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073758207,2079620083,3741361951,4295032831] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m1073758207, m2079620083, m3741361951, m4295032831]) (by decide)
                                  · exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073758207,2079620083,2147483647] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m1073758207, m2079620083, m2147483647]) (by decide)
                                · exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073758207,2079620083,2147477503] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m1073758207, m2079620083, m2147477503]) (by decide)
                              · exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073758207,1108813087] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m1073758207, m1108813087]) (by decide)
                          · by_cases m1073758207 : 1073758207∈X
                            · by_cases m1108813087 : 1108813087∈X
                              · have m2079620083 : 2079620083∉X := fun h => clash (p:=2079620083) (q:=1015423) h m1015423 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
                                by_cases m2147477503 : 2147477503∈X
                                · by_cases m2147483647 : 2147483647∈X
                                  · have m3741361951 : 3741361951∉X := fun h => m116917561 (need (p:=3741361951) h (by decide) pairPrime116917561 (by decide))
                                    by_cases m4295032831 : 4295032831∈X
                                    · have m4930645087 : 4930645087∉X := fun h => clash (p:=4930645087) (q:=1015423) h m1015423 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
                                      exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,2079620083,3741361951,4930645087] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m1073733343, m2079620083, m3741361951, m4930645087]) (by decide)
                                    · exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,2079620083,3741361951,4295032831] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m1073733343, m2079620083, m3741361951, m4295032831]) (by decide)
                                  · exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,2079620083,2147483647] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m1073733343, m2079620083, m2147483647]) (by decide)
                                · exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,2079620083,2147477503] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m1073733343, m2079620083, m2147477503]) (by decide)
                              · exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1108813087] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m1073733343, m1108813087]) (by decide)
                            · exact low [63463,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207] (by simp [m63463, m8662657, m16777183, m17325313, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m1073733343, m1073758207]) (by decide)
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) h m4194271 (by decide) pairPrime131071 (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,8662657,16777183,17325313,33554167,67108351] (by simp [m63463, m8662657, m16777183, m17325313, m33554167, m67108351]) (by decide)
                · have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    exact low [63463,8123383,8662657,17325313] (by simp [m63463, m8123383, m8662657, m17325313]) (by decide)
                  · exact low [63463,8123383,8662657,16777183] (by simp [m63463, m8123383, m8662657, m16777183]) (by decide)
              · by_cases m8123383 : 8123383∈X
                · have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                  exact low [63463,4194271,8662657] (by simp [m63463, m4194271, m8662657]) (by decide)
                · exact low [63463,4194271,8123383] (by simp [m63463, m4194271, m8123383]) (by decide)
            · exact low [63463,1048573] (by simp [m63463, m1048573]) (by decide)
          · exact low [63463,1015423] (by simp [m63463, m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463, m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463, m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463, m131071]) (by decide)

set_option maxHeartbeats 1800000 in
theorem pairSimpleGap1015423 (X : Finset ℕ)
    (sub : X ⊆ ([63463,131071,155383,262147,524287,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000202126564:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([63463,131071,155383,262147,524287,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r≠1015423 → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,131071,155383,262147,524287,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000202126564 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463, m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463, m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463, m262147, m524287]) (by decide) (by decide) (by decide)
          · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) pairPrime131071 (by decide))
            exact low [131071,155383,524287,1048573,4194271] (by simp [m131071, m155383, m524287, m1048573, m4194271]) (by decide)
        · exact low [131071,155383,262147] (by simp [m131071, m155383, m262147]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1048573 : 1048573∈X
            · exact high [131071,155383,262147,524287,1048573] (by simp [m131071, m155383, m262147, m524287, m1048573]) (by decide) (by decide) (by decide)
            · by_cases m4194271 : 4194271∈X
              · by_cases m8123383 : 8123383∈X
                · have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    by_cases m33554167 : 33554167∈X
                    · exact high [131071,155383,262147,524287,4194271,8123383,16777183,33554167] (by simp [m131071, m155383, m262147, m524287, m4194271, m8123383, m16777183, m33554167]) (by decide) (by decide) (by decide)
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) h m4194271 (by decide) pairPrime131071 (by decide) (by decide) (by decide) (by decide) (by decide)
                      by_cases m116916223 : 116916223∈X
                      · exact high [131071,155383,262147,524287,4194271,8123383,16777183,116916223] (by simp [m131071, m155383, m262147, m524287, m4194271, m8123383, m16777183, m116916223]) (by decide) (by decide) (by decide)
                      · by_cases m116917561 : 116917561∈X
                        · exact high [131071,155383,262147,524287,4194271,8123383,16777183,116917561] (by simp [m131071, m155383, m262147, m524287, m4194271, m8123383, m16777183, m116917561]) (by decide) (by decide) (by decide)
                        · have m277205023 : 277205023∉X := fun h => m8662657 (need (p:=277205023) h (by decide) pairPrime8662657 (by decide))
                          have m536866807 : 536866807∉X := fun h => m67108351 (need (p:=536866807) h (by decide) pairPrime67108351 (by decide))
                          have m554410111 : 554410111∉X := fun h => clash (p:=554410111) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                          have m636452863 : 636452863∉X := fun h => clash (p:=636452863) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                          have m1073733343 : 1073733343∉X := fun h => m33554167 (need (p:=1073733343) h (by decide) pairPrime33554167 (by decide))
                          by_cases m1073758207 : 1073758207∈X
                          · by_cases m1108813087 : 1108813087∈X
                            · by_cases m2079620083 : 2079620083∈X
                              · have m2147477503 : 2147477503∉X := fun h => m1048573 (need (p:=2147477503) h (by decide) pairPrime1048573 (by decide))
                                by_cases m2147483647 : 2147483647∈X
                                · have m3741361951 : 3741361951∉X := fun h => m116917561 (need (p:=3741361951) h (by decide) pairPrime116917561 (by decide))
                                  exact low [63463,1048573,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,2147477503,3741361951] (by simp [m63463, m1048573, m8662657, m17325313, m33554167, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m1073733343, m2147477503, m3741361951]) (by decide)
                                · exact low [63463,1048573,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,2147477503,2147483647] (by simp [m63463, m1048573, m8662657, m17325313, m33554167, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m1073733343, m2147477503, m2147483647]) (by decide)
                              · have m2147477503 : 2147477503∉X := fun h => m1048573 (need (p:=2147477503) h (by decide) pairPrime1048573 (by decide))
                                exact low [63463,1048573,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,2079620083,2147477503] (by simp [m63463, m1048573, m8662657, m17325313, m33554167, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m1073733343, m2079620083, m2147477503]) (by decide)
                            · exact low [63463,1048573,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1108813087] (by simp [m63463, m1048573, m8662657, m17325313, m33554167, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m1073733343, m1108813087]) (by decide)
                          · exact low [63463,1048573,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207] (by simp [m63463, m1048573, m8662657, m17325313, m33554167, m67108351, m116916223, m116917561, m277205023, m536866807, m554410111, m636452863, m1073733343, m1073758207]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) h m4194271 (by decide) pairPrime131071 (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1048573,8662657,16777183,17325313,67108351] (by simp [m63463, m1048573, m8662657, m16777183, m17325313, m67108351]) (by decide)
                    · exact low [63463,1048573,8662657,16777183,17325313,33554167] (by simp [m63463, m1048573, m8662657, m16777183, m17325313, m33554167]) (by decide)
                · have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    exact low [63463,1048573,8123383,8662657,17325313] (by simp [m63463, m1048573, m8123383, m8662657, m17325313]) (by decide)
                  · exact low [63463,1048573,8123383,8662657,16777183] (by simp [m63463, m1048573, m8123383, m8662657, m16777183]) (by decide)
              · by_cases m8123383 : 8123383∈X
                · have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                  exact low [63463,1048573,4194271,8662657] (by simp [m63463, m1048573, m4194271, m8662657]) (by decide)
                · exact low [63463,1048573,4194271,8123383] (by simp [m63463, m1048573, m4194271, m8123383]) (by decide)
          · exact low [63463,524287] (by simp [m63463, m524287]) (by decide)
        · exact low [63463,262147] (by simp [m63463, m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463, m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463, m131071]) (by decide)

set_option maxHeartbeats 1800000 in
theorem pairSimpleGap1048573 (X : Finset ℕ)
    (sub : X ⊆ ([63463,131071,155383,262147,524287,1015423,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000201444687:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([63463,131071,155383,262147,524287,1015423,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r≠1048573 → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,131071,155383,262147,524287,1015423,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000201444687 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463, m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463, m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463, m262147, m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) pairPrime131071 (by decide))
            exact low [131071,155383,524287,1015423,4194271] (by simp [m131071, m155383, m524287, m1015423, m4194271]) (by decide)
        · exact low [131071,155383,262147] (by simp [m131071, m155383, m262147]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071, m155383, m262147, m524287, m1015423]) (by decide) (by decide) (by decide)
            · by_cases m4194271 : 4194271∈X
              · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                by_cases m16777183 : 16777183∈X
                · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                  by_cases m33554167 : 33554167∈X
                  · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) h m4194271 (by decide) pairPrime131071 (by decide) (by decide) (by decide) (by decide) (by decide)
                    exact low [63463,1015423,8123383,8662657,17325313,67108351] (by simp [m63463, m1015423, m8123383, m8662657, m17325313, m67108351]) (by decide)
                  · exact low [63463,1015423,8123383,8662657,17325313,33554167] (by simp [m63463, m1015423, m8123383, m8662657, m17325313, m33554167]) (by decide)
                · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                  exact low [63463,1015423,8123383,8662657,16777183,17325313] (by simp [m63463, m1015423, m8123383, m8662657, m16777183, m17325313]) (by decide)
              · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                exact low [63463,1015423,4194271,8123383] (by simp [m63463, m1015423, m4194271, m8123383]) (by decide)
          · exact low [63463,524287] (by simp [m63463, m524287]) (by decide)
        · exact low [63463,262147] (by simp [m63463, m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463, m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463, m131071]) (by decide)

set_option maxHeartbeats 1800000 in
theorem pairSimpleGap4194271 (X : Finset ℕ)
    (sub : X ⊆ ([63463,131071,155383,262147,524287,1015423,1048573,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000201444931:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([63463,131071,155383,262147,524287,1015423,1048573,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r≠4194271 → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000201444931 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463, m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463, m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463, m262147, m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
            exact low [131071,155383,524287,1015423,1048573] (by simp [m131071, m155383, m524287, m1015423, m1048573]) (by decide)
        · exact low [131071,155383,262147] (by simp [m131071, m155383, m262147]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071, m155383, m262147, m524287, m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071, m155383, m262147, m524287, m1048573]) (by decide) (by decide) (by decide)
              · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                exact low [63463,1015423,1048573,8123383] (by simp [m63463, m1015423, m1048573, m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
              exact low [63463,524287,1048573] (by simp [m63463, m524287, m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463, m524287, m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463, m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463, m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463, m131071]) (by decide)

set_option maxHeartbeats 1800000 in
theorem pairSimpleGap8123383 (X : Finset ℕ)
    (sub : X ⊆ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000201444967:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r≠8123383 → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000201444967 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463, m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463, m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463, m262147, m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
            exact low [131071,155383,524287,1015423,1048573] (by simp [m131071, m155383, m524287, m1015423, m1048573]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071, m155383, m262147, m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071, m155383, m262147, m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071, m155383, m262147, m524287, m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071, m155383, m262147, m524287, m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) h m4194271 (by decide) pairPrime131071 (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8662657,17325313,67108351] (by simp [m63463, m1015423, m1048573, m8662657, m17325313, m67108351]) (by decide)
                    · exact low [63463,1015423,1048573,8662657,17325313,33554167] (by simp [m63463, m1015423, m1048573, m8662657, m17325313, m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    exact low [63463,1015423,1048573,8662657,16777183,17325313] (by simp [m63463, m1015423, m1048573, m8662657, m16777183, m17325313]) (by decide)
                · exact low [63463,1015423,1048573,4194271] (by simp [m63463, m1015423, m1048573, m4194271]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
              exact low [63463,524287,1048573] (by simp [m63463, m524287, m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463, m524287, m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463, m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463, m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463, m131071]) (by decide)

set_option maxHeartbeats 1800000 in
theorem pairSimpleGap8662657 (X : Finset ℕ)
    (sub : X ⊆ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000202126858:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r≠8662657 → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000202126858 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463, m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463, m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463, m262147, m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
            exact low [131071,155383,524287,1015423,1048573] (by simp [m131071, m155383, m524287, m1015423, m1048573]) (by decide)
        · exact low [131071,155383,262147] (by simp [m131071, m155383, m262147]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071, m155383, m262147, m524287, m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071, m155383, m262147, m524287, m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  by_cases m16777183 : 16777183∈X
                  · by_cases m17325313 : 17325313∈X
                    · by_cases m33554167 : 33554167∈X
                      · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) h m4194271 (by decide) pairPrime131071 (by decide) (by decide) (by decide) (by decide) (by decide)
                        exact low [63463,1015423,1048573,8123383,67108351] (by simp [m63463, m1015423, m1048573, m8123383, m67108351]) (by decide)
                      · exact low [63463,1015423,1048573,8123383,33554167] (by simp [m63463, m1015423, m1048573, m8123383, m33554167]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,17325313] (by simp [m63463, m1015423, m1048573, m8123383, m17325313]) (by decide)
                  · exact low [63463,1015423,1048573,8123383,16777183] (by simp [m63463, m1015423, m1048573, m8123383, m16777183]) (by decide)
                · exact low [63463,1015423,1048573,4194271] (by simp [m63463, m1015423, m1048573, m4194271]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
              exact low [63463,524287,1048573] (by simp [m63463, m524287, m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463, m524287, m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463, m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463, m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463, m131071]) (by decide)

set_option maxHeartbeats 1800000 in
theorem pairSimpleGap16777183 (X : Finset ℕ)
    (sub : X ⊆ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000201444987:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r≠16777183 → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000201444987 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463, m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463, m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463, m262147, m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) pairPrime131071 (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071, m155383, m524287, m1015423, m1048573, m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071, m155383, m262147, m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071, m155383, m262147, m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071, m155383, m262147, m524287, m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071, m155383, m262147, m524287, m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                  have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                  exact low [63463,1015423,1048573,8123383,8662657,17325313] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463, m1015423, m1048573, m4194271, m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
              exact low [63463,524287,1048573] (by simp [m63463, m524287, m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463, m524287, m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463, m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463, m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463, m131071]) (by decide)

set_option maxHeartbeats 1800000 in
theorem pairSimpleGap17325313 (X : Finset ℕ)
    (sub : X ⊆ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000201444988:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r≠17325313 → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000201444988 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463, m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463, m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463, m262147, m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) pairPrime131071 (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071, m155383, m524287, m1015423, m1048573, m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071, m155383, m262147, m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071, m155383, m262147, m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071, m155383, m262147, m524287, m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071, m155383, m262147, m524287, m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) h m4194271 (by decide) pairPrime131071 (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8123383,8662657,67108351] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m67108351]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,33554167] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m33554167]) (by decide)
                  · exact low [63463,1015423,1048573,8123383,8662657,16777183] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m16777183]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463, m1015423, m1048573, m4194271, m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
              exact low [63463,524287,1048573] (by simp [m63463, m524287, m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463, m524287, m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463, m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463, m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463, m131071]) (by decide)

set_option maxHeartbeats 1800000 in
theorem pairSimpleGap33554167 (X : Finset ℕ)
    (sub : X ⊆ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000201444996:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r≠33554167 → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000201444996 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463, m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463, m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463, m262147, m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) pairPrime131071 (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071, m155383, m524287, m1015423, m1048573, m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071, m155383, m262147, m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071, m155383, m262147, m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071, m155383, m262147, m524287, m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071, m155383, m262147, m524287, m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,17325313] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313]) (by decide)
                  · exact low [63463,1015423,1048573,8123383,8662657,16777183] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m16777183]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463, m1015423, m1048573, m4194271, m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
              exact low [63463,524287,1048573] (by simp [m63463, m524287, m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463, m524287, m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463, m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463, m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463, m131071]) (by decide)

set_option maxHeartbeats 1800000 in
theorem pairSimpleGap67108351 (X : Finset ℕ)
    (sub : X ⊆ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000201445001:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r≠67108351 → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,116916223,116917561,277205023,536866807,554410111,636452863]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000201445001 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463, m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463, m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463, m262147, m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) pairPrime131071 (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071, m155383, m524287, m1015423, m1048573, m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071, m155383, m262147, m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071, m155383, m262147, m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071, m155383, m262147, m524287, m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071, m155383, m262147, m524287, m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,17325313] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313]) (by decide)
                  · exact low [63463,1015423,1048573,8123383,8662657,16777183] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m16777183]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463, m1015423, m1048573, m4194271, m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
              exact low [63463,524287,1048573] (by simp [m63463, m524287, m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463, m524287, m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463, m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463, m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463, m131071]) (by decide)

set_option maxHeartbeats 1800000 in
theorem pairSimpleGap116916223 (X : Finset ℕ)
    (sub : X ⊆ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116917561,277205023,536866807,554410111,636452863]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000201445003:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116917561,277205023,536866807,554410111,636452863]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r≠116916223 → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116917561,277205023,536866807,554410111,636452863]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000201445003 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463, m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463, m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463, m262147, m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) pairPrime131071 (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071, m155383, m524287, m1015423, m1048573, m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071, m155383, m262147, m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071, m155383, m262147, m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071, m155383, m262147, m524287, m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071, m155383, m262147, m524287, m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) h m4194271 (by decide) pairPrime131071 (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m67108351]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m16777183, m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463, m1015423, m1048573, m4194271, m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
              exact low [63463,524287,1048573] (by simp [m63463, m524287, m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463, m524287, m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463, m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463, m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463, m131071]) (by decide)

set_option maxHeartbeats 1800000 in
theorem pairSimpleGap116917561 (X : Finset ℕ)
    (sub : X ⊆ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,277205023,536866807,554410111,636452863]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000201445003:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,277205023,536866807,554410111,636452863]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r≠116917561 → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,277205023,536866807,554410111,636452863]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000201445003 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463, m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463, m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463, m262147, m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) pairPrime131071 (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071, m155383, m524287, m1015423, m1048573, m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071, m155383, m262147, m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071, m155383, m262147, m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071, m155383, m262147, m524287, m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071, m155383, m262147, m524287, m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) h m4194271 (by decide) pairPrime131071 (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m67108351]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m16777183, m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463, m1015423, m1048573, m4194271, m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
              exact low [63463,524287,1048573] (by simp [m63463, m524287, m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463, m524287, m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463, m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463, m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463, m131071]) (by decide)

set_option maxHeartbeats 1800000 in
theorem pairSimpleGap277205023 (X : Finset ℕ)
    (sub : X ⊆ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,536866807,554410111,636452863]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000201445004:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,536866807,554410111,636452863]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r≠277205023 → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,536866807,554410111,636452863]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000201445004 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463, m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463, m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463, m262147, m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) pairPrime131071 (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071, m155383, m524287, m1015423, m1048573, m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071, m155383, m262147, m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071, m155383, m262147, m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071, m155383, m262147, m524287, m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071, m155383, m262147, m524287, m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) h m4194271 (by decide) pairPrime131071 (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m67108351]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m16777183, m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463, m1015423, m1048573, m4194271, m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
              exact low [63463,524287,1048573] (by simp [m63463, m524287, m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463, m524287, m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463, m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463, m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463, m131071]) (by decide)

set_option maxHeartbeats 1800000 in
theorem pairSimpleGap536866807 (X : Finset ℕ)
    (sub : X ⊆ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,554410111,636452863]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000201445005:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,554410111,636452863]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r≠536866807 → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,554410111,636452863]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000201445005 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463, m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463, m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463, m262147, m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) pairPrime131071 (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071, m155383, m524287, m1015423, m1048573, m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071, m155383, m262147, m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071, m155383, m262147, m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071, m155383, m262147, m524287, m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071, m155383, m262147, m524287, m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) h m4194271 (by decide) pairPrime131071 (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m67108351]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m16777183, m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463, m1015423, m1048573, m4194271, m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
              exact low [63463,524287,1048573] (by simp [m63463, m524287, m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463, m524287, m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463, m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463, m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463, m131071]) (by decide)

set_option maxHeartbeats 1800000 in
theorem pairSimpleGap554410111 (X : Finset ℕ)
    (sub : X ⊆ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,636452863]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000201445005:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,636452863]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r≠554410111 → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,636452863]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000201445005 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463, m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463, m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463, m262147, m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) pairPrime131071 (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071, m155383, m524287, m1015423, m1048573, m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071, m155383, m262147, m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071, m155383, m262147, m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071, m155383, m262147, m524287, m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071, m155383, m262147, m524287, m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) h m4194271 (by decide) pairPrime131071 (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m67108351]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m16777183, m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463, m1015423, m1048573, m4194271, m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
              exact low [63463,524287,1048573] (by simp [m63463, m524287, m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463, m524287, m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463, m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463, m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463, m131071]) (by decide)

set_option maxHeartbeats 1800000 in
theorem pairSimpleGap636452863 (X : Finset ℕ)
    (sub : X ⊆ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000201445005:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r≠636452863 → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000201445005 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463, m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463, m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463, m262147, m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) pairPrime131071 (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071, m155383, m524287, m1015423, m1048573, m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071, m155383, m262147, m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071, m155383, m262147, m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071, m155383, m262147, m524287, m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071, m155383, m262147, m524287, m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) h m4194271 (by decide) pairPrime131071 (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m67108351]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m16777183, m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463, m1015423, m1048573, m4194271, m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
              exact low [63463,524287,1048573] (by simp [m63463, m524287, m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463, m524287, m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463, m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463, m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463, m131071]) (by decide)

theorem pairWindow1000000000 (p : ℕ) (hp : p.Prime) (lo : 40422<p) (cap : p≤1000000000)
    (res : p%3=1) (allowed : ∀q : ℕ, q.Prime → q≠2 → q∣p+1 → q∈[223,7933,19423] ++ 65537 :: ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]: List ℕ))
    (sq : ∀q : ℕ, q.Prime → q≠2 → q≠65537 → ¬q^2∣p+1) : p∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]: List ℕ) := by
  apply oddWindow hp lo cap res allowed
  intro q hq q2
  by_cases z : q=65537
  · subst q; exact noFixedSquare cap
  exact sq q hq q2 z

set_option maxHeartbeats 4000000 in
theorem noListedPartner {n y : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (hz : 65537∈S)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀q : ℕ, q.Prime → q∣n → ¬q^2∣n → q<49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423)
    (pair : S.card=2) (hy : y∈S) (yz : y≠65537) :
    y∉([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ) := by
  intro cand
  have cnt : (S.erase 65537).card=1 := by rw [Finset.card_erase_of_mem hz,pair]
  obtain ⟨u,e⟩ := Finset.card_eq_one.mp cnt
  have hyE := Finset.mem_erase.mpr ⟨yz,hy⟩
  rw [e,Finset.mem_singleton] at hyE
  subst u
  have simple (r : ℕ) (pr : r.Prime) (r2 : r≠2) (rz : r≠65537) (ry : r≠y) : ¬r^2∣n := by
    intro sq
    have er := Finset.mem_erase.mpr ⟨rz,(hS r).mpr ⟨pr,r2,sq⟩⟩
    rw [e,Finset.mem_singleton] at er
    exact ry er
  have nn := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  obtain ⟨yp,y2,ysq⟩ := (hS y).mp hy
  have ey2 := (yp.pow_dvd_iff_le_factorization nn).mp ysq
  have za := (hS 65537).mp hz
  have ez := (za.1.pow_dvd_iff_le_factorization nn).mp za.2.2
  have en2 : 48≤n.factorization 2 := by simpa [Nat.factorization_def _ Nat.prime_two] using ha
  have yl : 40422<y := (show ∀r∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]: List ℕ),40422<r by decide) y cand
  have narrow (q : ℕ) (pr : q.Prime) (n2 : q≠2) (d : q∣n) (sq : ¬q^2∣n) (ub : q<49468) :
      q∈([3,5,7,19,31,223,607,3967,7933,19423]: List ℕ) := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using (gap q pr d sq ub).resolve_left n2
  have eliminate (B floorNat : ℕ) (cands : List ℕ) (b : ℚ)
      (yb : y≤B) (zb : 65537≤B) (ys : B+1<y^2) (yin : y∈cands)
      (opt : ∀r∈cands.erase y, 19423<r ∧ r≤B ∧ r≠65537 ∧ r≠y)
      (budget : 2*((10+(cands.erase y).length:ℕ):ℚ)/(B+1)+12/((B:ℚ)+1)+
        2*((65537:ℚ)/65536*y/(y-1)-1-1/65537-1/y)≤b)
      (small : b<1)
      (floorCheck : (floorNat:ℚ)/10000000000000 *
        ((1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2)) ≤
        (34360432957/34359738368)*(1-b))
      (window : ∀p : ℕ, p.Prime → 40422<p → p≤B → p%3=1 →
        (∀q : ℕ, q.Prime → q≠2 → q∣p+1 → q∈[223,7933,19423] ++ 65537 :: cands) →
        (∀q : ℕ, q.Prime → q≠2 → q≠65537 → ¬q^2∣p+1) → p∈cands)
      (close : ∀X : Finset ℕ, X⊆(cands.erase y).toFinset →
        (∏p∈X,(1+1/(p:ℚ)))≤34360432957/34359738368 →
        (floorNat:ℚ)/10000000000000≤(∏p∈X,(1+1/(p:ℚ))) →
        (∀ {p r : ℕ}, p∈X → r∈cands.erase y → r.Prime → r∣p+1 → r∈X) →
        (∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
          r≠2 → r≠65537 → r≠y → r∣p+1 → r∣q+1 → False) → False) : False := by
    have supp (p : ℕ) (hp : p∈n.primeFactors) (p2 : p≠2) (pz : p≠65537) (py : p≠y) (ub : p≤B) :
        p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ) ∨ p∈cands.erase y := by
      obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
      have sq := simple p pr p2 pz py
      by_cases low : p<49468
      · exact Or.inl (narrow p pr p2 d sq low)
      have fpos := pr.factorization_pos_of_dvd nn d
      have fub := mt (pr.pow_dvd_iff_le_factorization nn).mpr sq
      have f : n.factorization p=1 := by omega
      have member := pairWindowClosure cands hn known narrow simple yl ys yin window p pr d (by simp [f]) (by omega) ub
      exact Or.inr ((List.mem_erase_of_ne py).mpr member)
    obtain ⟨X,sub,hi,lo,need,clash⟩ := pairSimpleConstraints (cands.erase y) hn en2 ez yp ey2 yl yz yb zb
      simple known opt supp budget small floorCheck
    exact close X sub hi lo need clash
  let c0 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
  let c1 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]
  let c2 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cand
  rcases cand with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply eliminate 1000000000 10000201432748 c0 (88274084891997622727/1235585507077425633841840128)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by norm_num) (by norm_num)
      pairWindow1000000000 pairSimpleGap63463
    rw [show (c0.erase 63463).length = 19 by decide]
    norm_num
  · apply eliminate 1000000000 10000201440931 c0 (373226996489820165047/5270458100106532883407503360)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by norm_num) (by norm_num)
      pairWindow1000000000 pairSimpleGap131071
    rw [show (c0.erase 131071).length = 19 by decide]
    norm_num
  · apply eliminate 1000000000 10000201441799 c0 (27579358941391723613/389842390224157873262886912)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by norm_num) (by norm_num)
      pairWindow1000000000 pairSimpleGap155383
    rw [show (c0.erase 155383).length = 19 by decide]
    norm_num
  · apply eliminate 1000000000 10000201443405 c0 (1488675355997090640239/21082717048952999341013139456)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by norm_num) (by norm_num)
      pairWindow1000000000 pairSimpleGap262147
    rw [show (c0.erase 262147).length = 19 by decide]
    norm_num
  · apply eliminate 240000000000 10000202138911 c2 (151986762543662919278593/141672345555229171066690995290112)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by norm_num) (by norm_num)
      pairWindow240000000000 pairSimpleGap524287
    rw [show (c2.erase 524287).length = 49 by decide]
    norm_num
  · apply eliminate 64000000000 10000202126564 c1 (327378255546987871585025/141713110668470789241904258154496)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by norm_num) (by norm_num)
      pairWindow64000000000 pairSimpleGap1015423
    rw [show (c1.erase 1015423).length = 42 by decide]
    norm_num
  · apply eliminate 1000000000 10000201444687 c0 (1251554625336461397173/17753409847966927142213517312)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by norm_num) (by norm_num)
      pairWindow1000000000 pairSimpleGap1048573
    rw [show (c0.erase 1048573).length = 19 by decide]
    norm_num
  · apply eliminate 1000000000 10000201444931 c0 (380342059776519307369847/5396986410334200836754357288960)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by norm_num) (by norm_num)
      pairWindow1000000000 pairSimpleGap4194271
    rw [show (c0.erase 4194271).length = 19 by decide]
    norm_num
  · apply eliminate 1000000000 10000201444967 c0 (1426635696130823559996647/20244742576210926024437040611328)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by norm_num) (by norm_num)
      pairWindow1000000000 pairSimpleGap8123383
    rw [show (c0.erase 8123383).length = 19 by decide]
    norm_num
  · apply eliminate 64000000000 10000202126858 c1 (23533033050261837705059585/10313798768713821832841643448860672)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by norm_num) (by norm_num)
      pairWindow64000000000 pairSimpleGap8662657
    rw [show (c1.erase 8662657).length = 42 by decide]
    norm_num
  · apply eliminate 1000000000 10000201444987 c0 (6085065431326125693443447/86352817117142394949546149347328)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by norm_num) (by norm_num)
      pairWindow1000000000 pairSimpleGap16777183
    rw [show (c0.erase 16777183).length = 19 by decide]
    norm_num
  · apply eliminate 1000000000 10000201444988 c0 (6489167600795052230822327/92087483781823178421292266160128)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by norm_num) (by norm_num)
      pairWindow1000000000 pairSimpleGap17325313
    rw [show (c0.erase 17325313).length = 19 by decide]
    norm_num
  · apply eliminate 1000000000 10000201444996 c0 (24339657757755567926532839/345407181731479950899837340942336)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by norm_num) (by norm_num)
      pairWindow1000000000 pairSimpleGap33554167
    rw [show (c0.erase 33554167).length = 19 by decide]
    norm_num
  · apply eliminate 1000000000 10000201445001 c0 (97358051669703494542602167/1381629447507248547587561958604800)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by norm_num) (by norm_num)
      pairWindow1000000000 pairSimpleGap67108351
    rw [show (c0.erase 67108351).length = 19 by decide]
    norm_num
  · apply eliminate 1000000000 10000201445003 c0 (295506542295425164924277687/4193609649779507596101683093372928)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by norm_num) (by norm_num)
      pairWindow1000000000 pairSimpleGap116916223
    rw [show (c0.erase 116916223).length = 19 by decide]
    norm_num
  · apply eliminate 1000000000 10000201445003 c0 (295513305929665711661411207/4193705634437549201581352142766080)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by norm_num) (by norm_num)
      pairWindow1000000000 pairSimpleGap116917561
    rw [show (c0.erase 116917561).length = 19 by decide]
    norm_num
  · apply eliminate 1000000000 10000201445004 c0 (87430952069920678379272973/1240757877636325947229451499405312)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by norm_num) (by norm_num)
      pairWindow1000000000 pairSimpleGap277205023
    rw [show (c0.erase 277205023).length = 19 by decide]
    norm_num
  · apply eliminate 1000000000 10000201445005 c0 (6230880141595678185326763239/88424285463985539472358950096797696)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by norm_num) (by norm_num)
      pairWindow1000000000 pairSimpleGap536866807
    rw [show (c0.erase 536866807).length = 19 by decide]
    norm_num
  · apply eliminate 1000000000 10000201445005 c0 (6644748734916993777488436407/94297620981678130854980418539028480)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by norm_num) (by norm_num)
      pairWindow1000000000 pairSimpleGap554410111
    rw [show (c0.erase 554410111).length = 19 by decide]
    norm_num
  · apply eliminate 1000000000 10000201445005 c0 (8756866406627419824046003127/124271328459569421473321078280880128)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by norm_num) (by norm_num)
      pairWindow1000000000 pairSimpleGap636452863
    rw [show (c0.erase 636452863).length = 19 by decide]
    norm_num

theorem ordinaryEuler (A : Finset ℕ) (big : ∀r∈A,7933≤r) (card : A.card≤55) :
    (∏r∈insert 2 (insert 223 A),(r:ℚ)/(r-1))≤51/25 := by
  have rpos (r : ℕ) (hr : r∈A) : (7933:ℚ)≤r := by exact_mod_cast big r hr
  have terms (r : ℕ) (hr : r∈A) : 1/((r:ℚ)-1)≤1/7932 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [rpos r hr])
  have sm : (∑r∈A,1/((r:ℚ)-1))≤55/7932 := calc
    _ ≤ ∑_r∈A,(1:ℚ)/7932 := Finset.sum_le_sum terms
    _ = (A.card:ℚ)*(1/7932) := by simp
    _ ≤ _ := by have c : (A.card:ℚ)≤55 := by exact_mod_cast card
                linarith
  have product := prod_one_add_le_inv_one_sub A (fun r => 1/((r:ℚ)-1))
    (fun r hr => one_div_nonneg.mpr (by linarith [rpos r hr])) (by linarith)
  have up : (∏r∈A,(r:ℚ)/(r-1)) ≤ 1/(1-55/7932) := calc
    _ = ∏r∈A,(1+1/((r:ℚ)-1)) := by
      apply Finset.prod_congr rfl
      intro r hr
      field_simp [show (r:ℚ)-1≠0 by linarith [rpos r hr]]
      ring
    _ ≤ _ := product.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have n223 : 223∉A := fun h => (by have := big 223 h; omega)
  have n2 : 2∉insert 223 A := by
    intro h; have := big 2 ((Finset.mem_insert.mp h).resolve_left (by decide)); omega
  rw [Finset.prod_insert n2,Finset.prod_insert n223]
  norm_num at up ⊢
  linarith

theorem repeatedLeafCharge (T A : Finset ℕ) {y : ℕ} (yp : y.Prime) (y2 : y≠2)
    (apr : ∀r∈A,r.Prime) (big : ∀r∈A,7933≤r) (card : A.card≤55)
    (odd : ∀p∈T,p%2=1) (hit : ∀p∈T,y∣p+1)
    (allowed : ∀p∈T,∀r : ℕ,r.Prime → r∣p+1 → r∈insert 2 (insert 223 A)) :
    (∑p∈T,2/((p:ℚ)+1)) ≤ (51/25)*(1/(y:ℚ)) := by
  let u (p : ℕ) := (p+1)/(2*y)
  have eq (p : ℕ) (hp : p∈T) : (2*y)*u p=p+1 := by
    apply Nat.mul_div_cancel'
    have cp := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun d => y2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two yp).mp d).symm)
    exact cp.mul_dvd_of_dvd_of_dvd (by have := odd p hp; omega) (hit p hp)
  have inj : Set.InjOn u T := by
    intro p hp q hq e
    have h := congrArg (fun t => (2*y)*t) e
    simpa only [eq p hp,eq q hq,Nat.add_right_cancel_iff] using h
  have pr {r : ℕ} (hr : r∈insert 2 (insert 223 A)) : r.Prime := by
    rcases Finset.mem_insert.mp hr with rfl|h
    · exact Nat.prime_two
    rcases Finset.mem_insert.mp h with rfl|h
    · norm_num
    exact apr r h
  have smooth (v : ℕ) (hv : v∈T.image u) : v≠0 ∧
      ∀r : ℕ,r.Prime → r∣v → r∈insert 2 (insert 223 A) := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    have e := eq p hp
    refine ⟨?_,fun r rp d => allowed p hp r rp (e ▸ dvd_mul_of_dvd_right d _)⟩
    intro h
    rw [h,mul_zero] at e
    omega
  have sm := (smooth_recip (insert 2 (insert 223 A)) (fun _ h => pr h) (T.image u) smooth).trans (ordinaryEuler A big card)
  have term (p : ℕ) (hp : p∈T) : 2/((p:ℚ)+1)=1/(y:ℚ)*(1/(u p:ℚ)) := by
    have eql : 2*(y:ℚ)*(u p:ℚ)=(p:ℚ)+1 := by exact_mod_cast eq p hp
    rw [←eql]; ring
  calc
    _ = (1/(y:ℚ))*(∑v∈T.image u,1/(v:ℚ)) := by
      rw [Finset.sum_image inj,Finset.mul_sum]
      exact Finset.sum_congr rfl term
    _ ≤ _ := by simpa only [mul_comm (1/(y:ℚ)) (51/25)] using mul_le_mul_of_nonneg_left sm (by positivity : (0:ℚ)≤1/y)

theorem perturbedForestTail (P F A : Finset ℕ) {B y count : ℕ} (yp : y.Prime) (_yz : y≠65537)
    (data : ∀p∈P, p.Prime ∧ p≠2) (fcard : F.card ≤ count)
    (cover : ∀p∈P, ∀ r : ℕ, r.Prime → r≠2 → r∣p+1 → r=65537 ∨ r=y ∨ r∈P∪F)
    (unique : ∀p∈P, ∀q∈P, ∀r∈P∪F, r∣p+1 → r∣q+1 → p=q)
    (y2 : y≠2) (apr : ∀r∈A,r.Prime) (abig : ∀r∈A,7933≤r) (acard : A.card≤55)
    (leafLarge : ∀p∈P,(∀r∈P, ¬r∣p+1) → ¬y∣p+1 → B<p)
    (leafAllowed : ∀p∈P,(∀r∈P, ¬r∣p+1) → ∀r : ℕ,r.Prime → r∣p+1 → r∈insert 2 (insert 223 A))
    {b : ℚ} (budget : 2*(count:ℚ)/(B+1) + 12/((B:ℚ)+1) +
      2*((65537:ℚ)/65536*1048573/1048572-1-1/65537-1/1048573) + (51/25)*(1/(y:ℚ)) ≤ b) (small : b<1) :
    (∏p∈P, (1+1/(p:ℚ)))*(1-b)≤1 := by
  classical
  let child (A : Finset ℕ) (p : ℕ) : Prop := ∃r∈A, r∣p+1
  let pick (A : Finset ℕ) (p : ℕ) := if h : child A p then h.choose else 0
  have spec {A : Finset ℕ} {p : ℕ} (h : child A p) : pick A p∈A ∧ pick A p∣p+1 := by
    dsimp only [pick]; rw [dif_pos h]; exact h.choose_spec
  have inject {A T : Finset ℕ} (hA : A⊆P∪F) (hT : T⊆P) (hc : ∀p∈T,child A p) :
      Set.InjOn (pick A) T := by
    intro p hp q hq he
    have cp := spec (hc p hp)
    have cq := spec (hc q hq)
    exact unique p (hT hp) q (hT hq) _ (hA cp.1) cp.2 (he ▸ cq.2)
  let I := P.filter (child P)
  let L := P \ I
  let D := L.filter (fun p => y∣p+1)
  let U := L \ D
  let K := U.filter (child F)
  let H := U \ K
  have sI : I⊆P := Finset.filter_subset _ _
  have sL : L⊆P := Finset.sdiff_subset
  have sD : D⊆L := Finset.filter_subset _ _
  have sU : U⊆L := Finset.sdiff_subset
  have sK : K⊆U := Finset.filter_subset _ _
  have sH : H⊆U := Finset.sdiff_subset
  have noChild {p : ℕ} (hp : p∈L) : ∀r∈P, ¬r∣p+1 := by
    intro r hr dv
    obtain ⟨hpP,nI⟩ := Finset.mem_sdiff.mp hp
    exact nI (Finset.mem_filter.mpr ⟨hpP,r,hr,dv⟩)
  have high {p : ℕ} (hp : p∈U) : B<p := by
    obtain ⟨hpL,nD⟩ := Finset.mem_sdiff.mp hp
    exact leafLarge p (sL hpL) (noChild hpL) (fun dv => nD (Finset.mem_filter.mpr ⟨hpL,dv⟩))
  have ic (p : ℕ) (hp : p∈I) : child P p := (Finset.mem_filter.mp hp).2
  have kc (p : ℕ) (hp : p∈K) : child F p := (Finset.mem_filter.mp hp).2
  have kcard := (Finset.card_le_card_of_injOn (pick F) (fun p hp => (spec (kc p hp)).1)
    (inject Finset.subset_union_right (sK.trans (sU.trans sL)) kc)).trans fcard
  have kcharge : (∑p∈K,2/((p:ℚ)+1)) ≤ 2*(count:ℚ)/(B+1) := by
    have per (p : ℕ) (hp : p∈K) : (2:ℚ)/(p+1) ≤ 2/(B+1) := by
      have h : (B:ℚ) < p := by exact_mod_cast high (sK hp)
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    calc
      _ ≤ ∑ _p∈K, (2:ℚ)/(B+1) := Finset.sum_le_sum per
      _ = (K.card:ℚ)*(2/(B+1)) := by simp
      _ ≤ (count:ℚ)*(2/(B+1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast kcard) (by positivity)
      _ = _ := by ring
  have far {p : ℕ} (hp : p∈H) : p∈P := sL (sU (sH hp))
  have pure (p : ℕ) (hp : p∈H) (r : ℕ) (hr : r.Prime) (r2 : r≠2) (d : r∣p+1) :
      r=65537 ∨ r=1048573 := by
    obtain ⟨hpU,nK⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpP,nI⟩ := Finset.mem_sdiff.mp (sU hpU)
    rcases cover p hpP r hr r2 d with h|h|h
    · exact Or.inl h
    · subst r
      obtain ⟨hpL,nD⟩ := Finset.mem_sdiff.mp hpU
      exact (nD (Finset.mem_filter.mpr ⟨hpL,d⟩)).elim
    rcases Finset.mem_union.mp h with h|h
    · exact (nI (Finset.mem_filter.mpr ⟨hpP,r,h,d⟩)).elim
    · exact (nK (Finset.mem_filter.mpr ⟨hpU,r,h,d⟩)).elim
  have charge := twoPrimeLeafCharge H (B:=B) (by norm_num : Nat.Prime 65537)
    (by norm_num : Nat.Prime 1048573) (by decide)
    (fun p hp => high (sH hp))
    (fun p hp => (data p (far hp)).1.eq_two_or_odd.resolve_left (data p (far hp)).2) pure
  norm_num only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.reduceSub,
    show (65537:ℚ)-1=65536 by norm_num,show (1048573:ℚ)-1=1048572 by norm_num] at charge
  have hitCharge :=  repeatedLeafCharge D A yp y2 apr abig acard
    (fun p hp => (data p (sL (sD hp))).1.eq_two_or_odd.resolve_left (data p (sL (sD hp))).2)
    (fun _ h => (Finset.mem_filter.mp h).2)
    (fun p hp => leafAllowed p (sL (sD hp)) (noChild (sD hp)))
  have total : (∑p∈L,2/((p:ℚ)+1)) ≤ b := by
    have split : (∑p∈H,2/((p:ℚ)+1)) + (∑p∈K,2/((p:ℚ)+1)) = ∑p∈U,2/((p:ℚ)+1) := Finset.sum_sdiff sK
    have rest : (∑p∈U,2/((p:ℚ)+1)) + (∑p∈D,2/((p:ℚ)+1)) = ∑p∈L,2/((p:ℚ)+1) := Finset.sum_sdiff sD
    rw [←rest,←split]
    linarith only [charge,kcharge,hitCharge,budget]
  have forest := forestLeafBound P I sI (pick P) (fun p hp => (data p hp).1.two_le)
    (fun p hp => (spec (ic p hp)).1) (inject Finset.subset_union_left sI ic)
    (fun p hp =>
      let ch := spec (ic p hp)
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (data _ ch.1).1 (data _ ch.1).2
        (data p (sI hp)).1 (data p (sI hp)).2 ch.2) total small
  have weq : (∏p∈P,(1+1/(p:ℚ))) = ∏p∈P,((p:ℚ)+1)/p := by
    apply Finset.prod_congr rfl
    intro p hp
    have nz : (p:ℚ)≠0 := by exact_mod_cast (data p hp).1.ne_zero
    field_simp
  rwa [weq]

set_option maxHeartbeats 1800000 in
theorem canonicalGap (X : Finset ℕ)
    (sub : X ⊆ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000201301987:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r∈([223,7933,19423]++[63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]:List ℕ) → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000201301987 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463, m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463, m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463, m262147, m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) pairPrime131071 (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071, m155383, m524287, m1015423, m1048573, m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071, m155383, m262147, m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071, m155383, m262147, m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071, m155383, m262147, m524287, m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071, m155383, m262147, m524287, m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) h m4194271 (by decide) pairPrime131071 (by decide) (by decide) (by decide) (by decide) (by decide)
                      by_cases m116916223 : 116916223∈X
                      · have m116917561 : 116917561∉X := fun h => clash (p:=116917561) (q:=116916223) h m116916223 (by decide) pairPrime223 (by decide) (by decide) (by decide) (by decide) (by decide)
                        have m277205023 : 277205023∉X := fun h => m8662657 (need (p:=277205023) h (by decide) pairPrime8662657 (by decide))
                        have m536866807 : 536866807∉X := fun h => m67108351 (need (p:=536866807) h (by decide) pairPrime67108351 (by decide))
                        have m554410111 : 554410111∉X := fun h => clash (p:=554410111) (q:=116916223) h m116916223 (by decide) pairPrime223 (by decide) (by decide) (by decide) (by decide) (by decide)
                        have m636452863 : 636452863∉X := fun h => clash (p:=636452863) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                        exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561,277205023,536866807,554410111,636452863] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m67108351, m116917561, m277205023, m536866807, m554410111, m636452863]) (by decide)
                      · by_cases m116917561 : 116917561∈X
                        · have m277205023 : 277205023∉X := fun h => m8662657 (need (p:=277205023) h (by decide) pairPrime8662657 (by decide))
                          have m536866807 : 536866807∉X := fun h => m67108351 (need (p:=536866807) h (by decide) pairPrime67108351 (by decide))
                          have m554410111 : 554410111∉X := fun h => clash (p:=554410111) (q:=116917561) h m116917561 (by decide) pairPrime223 (by decide) (by decide) (by decide) (by decide) (by decide)
                          have m636452863 : 636452863∉X := fun h => clash (p:=636452863) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                          exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223,277205023,536866807,554410111,636452863] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m67108351, m116916223, m277205023, m536866807, m554410111, m636452863]) (by decide)
                        · exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223,116917561] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m67108351, m116916223, m116917561]) (by decide)
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) h m4194271 (by decide) pairPrime131071 (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m33554167, m67108351]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m16777183, m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463, m1015423, m1048573, m4194271, m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
              exact low [63463,524287,1048573] (by simp [m63463, m524287, m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463, m524287, m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463, m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463, m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463, m131071]) (by decide)

set_option maxHeartbeats 800000 in
theorem canonicalWindowConstraints {n y B floorNat : ℕ} (opts : List ℕ)
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : 48≤n.factorization 2)
    (hz : 2≤n.factorization 65537) (yp : y.Prime) (hy : 2≤n.factorization y)
    (yl : 40422<y) (yz : y≠65537)
    (simple : ∀r : ℕ, r.Prime → r≠2 → r≠65537 → r≠y → ¬r^2∣n)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n)
    (opt : ∀p∈opts, 19423<p ∧ p≤B ∧ p≠65537 ∧ p≠y)
    (length : opts.length≤51)
    (gap : ∀p : ℕ, p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 →
      p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
    (window : ∀p : ℕ, p.Prime → 40422<p → p≤B → p%3=1 →
      (∀q : ℕ, q.Prime → q≠2 → q∣p+1 → q∈[223,7933,19423] ++ 65537 :: opts) →
      (∀q : ℕ, q.Prime → q≠2 → q≠65537 → ¬q^2∣p+1) → p∈opts)
    {b : ℚ} (budget : 2*((10+opts.length:ℕ):ℚ)/(B+1)+12/((B:ℚ)+1)+
      2*((65537:ℚ)/65536*1048573/1048572-1-1/65537-1/1048573)+(51/25)*(1/(y:ℚ))≤b) (small : b<1)
    (floorCheck : (floorNat:ℚ)/10000000000000 *
      ((1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2)) ≤
      (34360432957/34359738368)*(1-b)) :
    ∃X : Finset ℕ, X⊆opts.toFinset ∧
      (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368 ∧
      (floorNat:ℚ)/10000000000000 ≤ (∏p∈X,(1+1/(p:ℚ))) ∧
      (∀ {p r : ℕ}, p∈X → r∈opts → r.Prime → r∣p+1 → r∈X) ∧
      (∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
        r≠2 → r≠65537 → r≠y → r∣p+1 → r∣q+1 → False) := by
  classical
  let core : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423]
  let C := core.toFinset
  let X := opts.toFinset.filter (·∈n.primeFactors)
  let F := C∪X
  let P := n.primeFactors.filter (fun p => p≠2 ∧ p≠65537 ∧ p≠y ∧ p∉F)
  let R (A : Finset ℕ) := ∏p∈A,(1+1/(p:ℚ))
  let f (p : ℕ) := 1+1/(p:ℚ)^n.factorization p
  have hn0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have sval {p : ℕ} (hp : p∈n.primeFactors) (p2 : p≠2) (pz : p≠65537) (py : p≠y) :
      n.factorization p=1 := by
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    have a := pr.factorization_pos_of_dvd hn0 d
    have a' := mt (pr.pow_dvd_iff_le_factorization hn0).mpr (simple p pr p2 pz py)
    omega
  have cdata {p : ℕ} (hp : p∈C) : p∈n.primeFactors ∧ 2<p ∧ p≤19423 := by
    have h : p∈core := List.mem_toFinset.mp hp
    have hpr : ∀q∈core, q.Prime ∧ 2<q ∧ q≤19423 := by
      intro q hq
      simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact ⟨Nat.mem_primeFactors.mpr ⟨(hpr p h).1,known p h,hn0⟩,(hpr p h).2⟩
  have xdata {p : ℕ} (hp : p∈X) : p∈n.primeFactors ∧ 19423<p ∧ p≤B ∧ p≠65537 ∧ p≠y :=
    ⟨(Finset.mem_filter.mp hp).2,opt p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)⟩
  have pdata {p : ℕ} (hp : p∈P) : p∈n.primeFactors ∧ p≠2 ∧ p≠65537 ∧ p≠y ∧ p∉F := Finset.mem_filter.mp hp
  have ordinary {p : ℕ} (hp : p∈P∪F) : p∈n.primeFactors ∧ p≠2 ∧ p≠65537 ∧ p≠y := by
    rcases Finset.mem_union.mp hp with h|h
    · obtain ⟨mem,n2,nz,ny,_⟩ := pdata h
      exact ⟨mem,n2,nz,ny⟩
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨mem,lo,hi⟩ := cdata h
      exact ⟨mem,by omega,by omega,by omega⟩
    obtain ⟨mem,lo,_,hz,hy⟩ := xdata h
    exact ⟨mem,by omega,hz,hy⟩
  have expo {p : ℕ} (hp : p∈P∪F) : n.factorization p=1 :=
    let h:=ordinary hp; sval h.1 h.2.1 h.2.2.1 h.2.2.2
  have cMem {p : ℕ} (hp : p∈C) : p∈P∪F := Finset.mem_union_right _ (Finset.mem_union_left _ hp)
  have xMem {p : ℕ} (hp : p∈X) : p∈P∪F := Finset.mem_union_right _ (Finset.mem_union_right _ hp)
  have pMem {p : ℕ} (hp : p∈P) : p∈P∪F := Finset.mem_union_left _ hp
  have cp {r : ℕ} (hp : r.Prime) (h2 : r≠2) : r.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)).symm
  have succDiv {p r : ℕ} (mem : p∈n.primeFactors) (o : n.factorization p%2=1)
      (hr : r.Prime) (r2 : r≠2) (dv : r∣p+1) : r∈n.primeFactors := by
    have v := Nat.mem_primeFactors.mp mem
    exact Nat.mem_primeFactors.mpr ⟨hr,component_divisor hn v.1 v.2.1 (cp hr r2)
      (dv.trans (by simpa only [pow_one] using odd_multiple_factor (b:=p) (d:=1) o)),hn0⟩
  have cover {p : ℕ} (hp : p∈n.primeFactors) (p2 : p≠2) (pz : p≠65537) (py : p≠y) : p∈P∪F := by
    by_cases knownF : p∈F
    · exact Finset.mem_union_right _ knownF
    exact pMem (Finset.mem_filter.mpr ⟨hp,p2,pz,py,knownF⟩)
  have fcard : F.card ≤ 10+opts.length := by
    have ccard : C.card=10 := by decide
    have xc := (Finset.card_le_card (Finset.filter_subset (·∈n.primeFactors) opts.toFinset)).trans opts.toFinset_card_le
    exact (Finset.card_union_le C X).trans (by rw [ccard]; exact Nat.add_le_add_left xc _)
  let slots : List ℕ := [223,7933,19423]
  have spent : ∀r∈core,r∉slots → ∃t∈core,r∣t+1 := by
    intro r hr free
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨5,by decide,by decide⟩
    · exact ⟨19,by decide,by decide⟩
    · exact ⟨223,by decide,by decide⟩
    · exact ⟨607,by decide,by decide⟩
    · exact ⟨3967,by decide,by decide⟩
    · exact (free (by decide)).elim
    · exact ⟨19423,by decide,by decide⟩
    · exact ⟨7933,by decide,by decide⟩
    · exact (free (by decide)).elim
    · exact (free (by decide)).elim
  have openSlot {p r : ℕ} (hp : p∈P) (hr : r∈C) (d : r∣p+1) : r∈slots := by
    by_contra bad
    obtain ⟨t,ht,dr⟩ := spent r (List.mem_toFinset.mp hr) bad
    have htC : t∈C := List.mem_toFinset.mpr ht
    obtain ⟨rm,r2,rz,ry⟩ := ordinary (cMem hr)
    have pr := (Nat.mem_primeFactors.mp rm).1
    have eq := pairOddCollision hn (pdata hp).1 (cdata htC).1 (by simp [expo (pMem hp)])
      (by simp [expo (cMem htC)]) (cp pr r2) (simple r pr r2 rz ry) d dr
    exact (pdata hp).2.2.2.2 (eq ▸ Finset.mem_union_left _ htC)
  have divCover (p : ℕ) (hp : p∈P) (r : ℕ) (pr : r.Prime) (r2 : r≠2) (dv : r∣p+1) :
      r=65537 ∨ r=y ∨ r∈P∪F := by
    by_cases z : r=65537
    · exact Or.inl z
    by_cases e : r=y
    · exact Or.inr (Or.inl e)
    exact Or.inr (Or.inr (cover (succDiv (pdata hp).1 (by simp [expo (pMem hp)]) pr r2 dv) r2 z e))
  have leafOpts {p : ℕ} (hp : p∈P) (leaf : ∀r∈P,¬r∣p+1)
      {r : ℕ} (pr : r.Prime) (r2 : r≠2) (dv : r∣p+1) : r=65537 ∨ r=y ∨ r∈slots++opts := by
    rcases divCover p hp r pr r2 dv with z|e|h
    · exact Or.inl z
    · exact Or.inr (Or.inl e)
    rcases Finset.mem_union.mp h with h|h
    · exact (leaf r h dv).elim
    rcases Finset.mem_union.mp h with h|h
    · exact Or.inr (Or.inr (List.mem_append_left opts (openSlot hp h dv)))
    · exact Or.inr (Or.inr (List.mem_append_right slots (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)))
  let names : List ℕ := [7933,19423,65537,y]++opts
  let A := names.toFinset.filter (·∈n.primeFactors)
  have ap (r : ℕ) (hr : r∈A) := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).2).1
  have abig (r : ℕ) (hr : r∈A) : 7933≤r := by
    rcases List.mem_append.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hr).1) with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      omega
    · have := (opt r h).1; omega
  have acard : A.card≤55 := by
    have le : A.card≤names.length := (Finset.card_le_card (Finset.filter_subset (·∈n.primeFactors) names.toFinset)).trans names.toFinset_card_le
    have len : names.length=4+opts.length := by simp [names]; omega
    clear * - le len length
    omega
  have sufficient (p : ℕ) (hp : p∈P) (leaf : ∀r∈P,¬r∣p+1) (miss : ¬y∣p+1) : B<p := by
    by_contra! bound
    obtain ⟨pm,p2,pz,py,pf⟩ := pdata hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
    have lo : 49468≤p := by
      by_contra! low
      exact pf (Finset.mem_union_left _ (List.mem_toFinset.mpr (gap p pr p2 dv (simple p pr p2 pz py) low)))
    have residue : p%3=1 := by
      have np : ¬3∣p := by intro d; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d; omega
      have ns : ¬3∣p+1 := fun h => (show (3:ℕ)∉slots by decide) (openSlot hp (show 3∈C by decide) h)
      omega
    have inL := window p pr (by omega) bound residue (by
      intro r rpr r2 d
      rcases leafOpts hp leaf rpr r2 d with rz|ry|rs
      · exact List.mem_append_right slots (List.mem_cons.mpr (Or.inl rz))
      · exact (miss (ry ▸ d)).elim
      rcases List.mem_append.mp rs with h|h
      · exact List.mem_append_left (65537::opts) h
      · exact List.mem_append_right slots (List.mem_cons_of_mem _ h)) (by
      intro q hq q2 qz ds
      by_cases qy : q=y
      · subst q; exact miss ((dvd_pow_self y (by decide : 2≠0)).trans ds)
      exact simple q hq q2 qz qy (component_divisor hn pr dv ((cp hq q2).pow_left 2)
        (by simpa only [expo (pMem hp),pow_one] using ds)))
    exact pf (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr inL,pm⟩))
  have allowed (p : ℕ) (hp : p∈P) (leaf : ∀r∈P,¬r∣p+1)
      (r : ℕ) (rpr : r.Prime) (d : r∣p+1) : r∈insert 2 (insert 223 A) := by
    by_cases r2 : r=2
    · exact Finset.mem_insert.mpr (Or.inl r2)
    by_cases rc : r=223
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl rc))
    apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
    have inNames : r∈names := by
      rcases leafOpts hp leaf rpr r2 d with rz|ry|rs
      · exact List.mem_append_left opts (by simp [rz])
      · exact List.mem_append_left opts (by simp [ry])
      rcases List.mem_append.mp rs with rs|rs
      · simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at rs
        rcases rs with bad|h|h
        · exact (rc bad).elim
        · exact List.mem_append_left opts (by simp [h])
        · exact List.mem_append_left opts (by simp [h])
      · exact List.mem_append_right _ rs
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr inNames,succDiv (pdata hp).1 (by simp [expo (pMem hp)]) rpr r2 d⟩
  have tail := perturbedForestTail P F A yp yz
    (fun p hp => ⟨(Nat.mem_primeFactors.mp (pdata hp).1).1,(ordinary (pMem hp)).2.1⟩) fcard
    divCover
    (by
      intro p hp q hq r hr dp dq
      obtain ⟨rm,r2,rz,ry⟩ := ordinary hr
      have prime := (Nat.mem_primeFactors.mp rm).1
      exact pairOddCollision hn (pdata hp).1 (pdata hq).1 (by simp [expo (pMem hp)])
        (by simp [expo (pMem hq)]) (cp prime r2) (simple r prime r2 rz ry) dp dq) (by omega) ap abig acard sufficient allowed budget small
  have memOf {p : ℕ} (pr : p.Prime) (pos : 0<n.factorization p) : p∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_of_factorization_pos pos.ne',hn0⟩
  have zmem := memOf (by norm_num : Nat.Prime 65537) (by omega)
  have ymem := memOf yp (by omega)
  have tmem := memOf Nat.prime_two (by omega)
  have allFac : n.primeFactors=insert 2 (insert 65537 (insert y (P∪F))) := by
    ext p
    simp only [Finset.mem_insert]
    constructor
    · intro hp
      by_cases t : p=2
      · exact Or.inl t
      by_cases z : p=65537
      · exact Or.inr (Or.inl z)
      by_cases u : p=y
      · exact Or.inr (Or.inr (Or.inl u))
      exact Or.inr (Or.inr (Or.inr (cover hp t z u)))
    · rintro (rfl|rfl|rfl|h)
      · exact tmem
      · exact zmem
      · exact ymem
      · exact (ordinary h).1
  have noY : y∉P∪F := fun h => (ordinary h).2.2.2 rfl
  have noZ : 65537∉insert y (P∪F) := by
    intro h; exact (ordinary ((Finset.mem_insert.mp h).resolve_left yz.symm)).2.2.1 rfl
  have no2 : 2∉insert 65537 (insert y (P∪F)) := by
    intro h
    exact (ordinary ((Finset.mem_insert.mp ((Finset.mem_insert.mp h).resolve_left (by decide))).resolve_left (by omega))).2.1 rfl
  have pc : Disjoint P F := Finset.disjoint_left.mpr (fun _ hp => (pdata hp).2.2.2.2)
  have cx : Disjoint C X := Finset.disjoint_left.mpr (fun _ hc hx => (Nat.not_lt_of_ge (cdata hc).2.2) (xdata hx).2.1)
  have red (A : Finset ℕ) (sub : A⊆P∪F) : (∏p∈A,f p)=R A := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [f,expo (sub hp)]
  have bal : (∏p∈n.primeFactors,f p)=2 := unitComponentBalance hn
  change (∏p∈n.primeFactors,f p)=2 at bal
  rw [allFac,Finset.prod_insert no2,Finset.prod_insert noZ,Finset.prod_insert noY,
    Finset.prod_union pc,Finset.prod_union cx,red P (fun _ h=>pMem h),red C (fun _ h=>cMem h),
    red X (fun _ h=>xMem h),show R C=68719476736/34360432957 from coreRatioValue] at bal
  have exactG : f 2*f 65537*f y*R X*R P=34360432957/34359738368 := by
    linear_combination (34360432957/68719476736:ℚ)*bal
  have one (p : ℕ) : 1≤f p := le_add_of_nonneg_right (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg p) _))
  have rone (A : Finset ℕ) : 1≤R A := by simpa only [Finset.prod_empty] using weightsBySubset (Finset.empty_subset A)
  have componentBound {p e : ℕ} (pr : p.Prime) (le : e≤n.factorization p) : f p≤1+1/(p:ℚ)^e := by
    have h : (1:ℚ)≤p := by exact_mod_cast pr.one_le
    have pos : (0:ℚ)<p := by exact_mod_cast pr.pos
    exact add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (pow_pos pos _) (pow_le_pow_right₀ h le))
  have co1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one 2) (one 65537)) (one y)
  have cnon := zero_le_one.trans co1
  have amax := componentBound Nat.prime_two ha
  have zmax := componentBound (by norm_num : Nat.Prime 65537) hz
  have ymax := componentBound yp hy
  have cmax := mul_le_mul (mul_le_mul amax zmax (zero_le_one.trans (one 65537)) (by norm_num))
    ymax (zero_le_one.trans (one y)) (by norm_num)
  let M : ℚ := (1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2)
  have Mpos : 0<M := lt_of_lt_of_le zero_lt_one (co1.trans cmax)
  have boundHi : R X ≤ 34360432957/34359738368 := by
    rw [←exactG]
    calc
      R X = R X*1 := by ring
      _ ≤ R X*((f 2*f 65537*f y)*R P) := mul_le_mul_of_nonneg_left
        (one_le_mul_of_one_le_of_one_le co1 (rone P)) (zero_le_one.trans (rone X))
      _ = _ := by ring
  have lhs : M*((floorNat:ℚ)/10000000000000) ≤ M*R X := by
    calc
      _ = (floorNat:ℚ)/10000000000000*M := mul_comm _ _
      _ ≤ _ := floorCheck
      _ = (f 2*f 65537*f y*R X)*(R P*(1-b)) := by rw [←exactG]; ring
      _ ≤ (f 2*f 65537*f y*R X)*1 := mul_le_mul_of_nonneg_left tail (mul_nonneg cnon (zero_le_one.trans (rone X)))
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right cmax (zero_le_one.trans (rone X))
  have oddData {p : ℕ} (h : p∈X) : p∈n.primeFactors ∧ n.factorization p%2=1 :=
    ⟨(xdata h).1,by simp [expo (xMem h)]⟩
  refine ⟨X,Finset.filter_subset _ _,boundHi,(mul_le_mul_iff_right₀ Mpos).mp lhs,?_,?_⟩
  · intro p r hp hr pr d
    have rlo := (opt r hr).1
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr,
      succDiv (oddData hp).1 (oddData hp).2 pr (by omega) d⟩
  · intro p q r hp hq ne pr r2 rz ry dp dq
    exact ne (pairOddCollision hn (oddData hp).1 (oddData hq).1 (oddData hp).2 (oddData hq).2
      (cp pr r2) (simple r pr r2 rz ry) dp dq)

set_option maxHeartbeats 1000000 in
theorem smallUnlistedPartner {n y : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (hz : 65537∈S)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀q : ℕ, q.Prime → q∣n → ¬q^2∣n → q<49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423)
    (pair : S.card=2) (hy : y∈S) (yz : y≠65537) : y<25000000 := by
  by_contra! large
  obtain ⟨yp,y2,ysq⟩ := (hS y).mp hy
  have cnt : (S.erase 65537).card=1 := by rw [Finset.card_erase_of_mem hz,pair]
  obtain ⟨u,e⟩ := Finset.card_eq_one.mp cnt
  have hyE := Finset.mem_erase.mpr ⟨yz,hy⟩
  rw [e,Finset.mem_singleton] at hyE
  subst u
  have mass := otherRepeatedMass hn hS hz known ha gap
  rw [e,Finset.sum_singleton] at mass
  have ypos : (0:ℚ)<y := by exact_mod_cast yp.pos
  have lt := (div_lt_div_iff₀ (by norm_num : (0:ℚ)<1000000000) ypos).mp mass
  have ycap : y<1000000000 := by exact_mod_cast (by linarith : (y:ℚ)<1000000000)
  have excluded := noListedPartner hn hS hz known ha gap pair hy yz
  let opts : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]
  have notOpt : y∉opts := fun h => excluded ((show ∀p∈opts,p<1000000000 → p∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ) by decide) y h ycap)
  have opt (r : ℕ) (hr : r∈opts) : 19423<r ∧ r≤64000000000 ∧ r≠65537 ∧ r≠y := by
    obtain ⟨l,b,z⟩ := (show ∀p∈opts,19423<p ∧ p≤64000000000 ∧ p≠65537 by decide) r hr
    exact ⟨l,b,z,fun eq=>notOpt (eq ▸ hr)⟩
  have simple (r : ℕ) (pr : r.Prime) (r2 : r≠2) (rz : r≠65537) (ry : r≠y) : ¬r^2∣n := by
    intro sq
    have er := Finset.mem_erase.mpr ⟨rz,(hS r).mpr ⟨pr,r2,sq⟩⟩
    rw [e,Finset.mem_singleton] at er
    exact ry er
  have nn := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have za := (hS 65537).mp hz
  have ez := (za.1.pow_dvd_iff_le_factorization nn).mp za.2.2
  have ey := (yp.pow_dvd_iff_le_factorization nn).mp ysq
  have en2 : 48≤n.factorization 2 := by simpa [Nat.factorization_def _ Nat.prime_two] using ha
  have narrow (q : ℕ) (pr : q.Prime) (n2 : q≠2) (d : q∣n) (sq : ¬q^2∣n) (ub : q<49468) :
      q∈([3,5,7,19,31,223,607,3967,7933,19423]: List ℕ) := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using (gap q pr d sq ub).resolve_left n2
  have yl : (25000000:ℚ)≤y := by exact_mod_cast large
  have i1 := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<25000000) yl
  have i2 := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<(25000000:ℚ)^2) (pow_le_pow_left₀ (by norm_num) yl 2)
  have budget : 2*((10+opts.length:ℕ):ℚ)/64000000001+12/64000000001+
      2*((65537:ℚ)/65536*1048573/1048572-1-1/65537-1/1048573)+(51/25)*(1/(y:ℚ))≤84/1000000000 := by
    rw [show opts.length=43 by decide]
    norm_num at i1 ⊢
    linarith
  have floorCheck : (10000201301987:ℚ)/10000000000000 *
      ((1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2)) ≤
      (34360432957/34359738368)*(1-84/1000000000) := by
    norm_num at i2 ⊢
    linarith only [i2]
  obtain ⟨X,sub,hi,lo,need,clash⟩ := canonicalWindowConstraints opts hn en2 ez yp ey (by omega) yz simple known opt
    (by decide) narrow pairWindow64000000000 (b:=84/1000000000)
    (by simpa only [Nat.cast_ofNat,show (64000000000:ℚ)+1=64000000001 by norm_num] using budget) (by norm_num) floorCheck
  apply canonicalGap X sub hi lo need
  intro p q r hp hq ne pr r2 rz mem dp dq
  have ry : r≠y := by
    intro eq
    subst r
    rcases List.mem_append.mp mem with hs|ho
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs; omega
    · exact notOpt ho
  exact clash hp hq ne pr r2 rz ry dp dq

lemma evenFixedExponent {k : ℕ} (h : k%32=16 ∨ 128∣k) : Even k := by
  apply Nat.even_iff.mpr
  rcases h with h|h <;> omega

end Window1052

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    padicValNat 2 n % 32 = 16 →
    65537 ^ 16 ∣ n → (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    (∀ d ∈ ([3,7,17,31,41,43] : List ℕ), ¬ d ∣ padicValNat 2 n / 16) →
    (∏ z ∈ S.erase 65537, (1 + 5 / (z : ℚ))) ≤ 5001/5000 / (1 + 5/(65537:ℚ)) →
    2 ≤ S.card → S.card ≤ 121 →
    (1:ℚ)/1000000000 < (∑ p ∈ S.erase 65537, 1/(p:ℚ)) →
    (∃ p ∈ S, p ≠ 65537 ∧ 40423 ≤ p ∧ p < 1000000000*(S.card-1) ∧ p < 120000000000) →
    (S.card=2 → ∀ p ∈ S, Even (n.factorization p) ∧ p<25000000 ∧
      p ∉ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] : List ℕ)) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    padicValNat 2 n % 128 = 64 →
    67280421310721 ^ 8 ∣ n → (274177 ^ 8 ∣ n ∨ 137089 ^ 8 ∣ n) → 2 ≤ S.card →
    (∀ d ∈ ([3,13,23,31] : List ℕ), ¬ d ∣ padicValNat 2 n / 64) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    128 ∣ padicValNat 2 n →
    (∃ k t z : ℕ, 7 ≤ k ∧ Odd t ∧ padicValNat 2 n = 2 ^ k * t ∧ z ∈ S ∧
      z % 3 = 2 ∧ z ∣ Nat.fermatNumber k ∧ 2 ^ (k + 2) ∣ z - 1) →
    (padicValNat 2 n % 256 = 128 → ∀ d ∈ ([7,9,15,19] : List ℕ), ¬ d ∣ padicValNat 2 n / 128) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hns S hS hadm hweight h4 h3 h5 h7 h19 hres h16 hnot32 h31 h223 h607
    h3967 h48 hthin hge h8191 h7933 h19423 hgap
  specialize hA n hn hns S hS hadm hweight h4 h3 h5 h7 h19 hres h16 hnot32 h31 h223 h607
    h3967 h48 hthin hge h8191 h7933 h19423 hgap
  specialize hB n hn hns S hS hadm hweight h4 h3 h5 h7 h19 hres h16 hnot32 h31 h223 h607
    h3967 h48 hthin hge h8191 h7933 h19423 hgap
  specialize hC n hn hns S hS hadm hweight h4 h3 h5 h7 h19 hres h16 hnot32 h31 h223 h607
    h3967 h48 hthin hge h8191 h7933 h19423 hgap
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide) h48)
  have forbidden : ∀ q ∈ ([11,8681,17,257,1409,641,109,13,9337,2617,13709,313,193,449,5441,5953,7873,2753,769,3329,11777,7937,10753,18433,7681,19457] : List ℕ), ¬ q ∣ n := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact prime_gap hS hge hgap (by norm_num) (by decide) (by decide)
  have sublist (l : List ℕ) (hl : l ⊆ ([11,8681,17,257,1409,641,109,13,9337,2617,13709,313,193,449,5441,5953,7873,2753,769,3329,11777,7937,10753,18433,7681,19457] : List ℕ)) :
      ∀ q ∈ l, ¬ q ∣ n := fun _ hq => forbidden _ (hl hq)
  by_cases hm4 : padicValNat 2 n % 32 = 16
  · obtain ⟨hpow, he⟩ := valuation_four hn h2 hm4 (sublist _ (by decide))
    have hs := (hS 65537).mpr ⟨by norm_num, by decide, Nat.pow_dvd_of_le_of_pow_dvd (by decide : 2 ≤ 16) hpow⟩
    have known : ∀ t ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ), t ∣ n := by
      intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    have mass := Window1052.otherRepeatedMass hn hS hs known h48 hgap
    obtain ⟨card,upper,second⟩ := Window1052.additionalPrimeBounds hs (fun p hp => ((hS p).mp hp).1) hthin
      (fun p hp => (hadm p hp).2) hweight mass
    have parity (pair : S.card=2) (p : ℕ) (hp : p∈S) : Even (n.factorization p) ∧ p<25000000 ∧
        p∉([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ) := by
      by_cases fixed : p=65537
      · subst p
        exact ⟨Window1052.evenFixedExponent he,by decide,by decide⟩
      have excluded := Window1052.noListedPartner hn hS hs known h48 hgap pair hp fixed
      refine ⟨?_,Window1052.smallUnlistedPartner hn hS hs known h48 hgap pair hp fixed,excluded⟩
      by_contra h
      exact excluded (Window1052.oddPartner hn hS hs known h48 hgap hthin pair hp fixed (Nat.not_even_iff_odd.mp h))
    exact (hA hm4 hpow he (odd_part_16 hn h2 hm4 (sublist _ (by decide)))
      (budget_without_fermat hs hthin) card upper mass second parity).trans (le_max_left _ _)
  by_cases hm6 : padicValNat 2 n % 128 = 64
  · obtain ⟨hbig, hmore⟩ := valuation_six hn h2 hm6 (sublist _ (by decide))
    exact (hB hm6 hbig hmore (two_repeated hS hbig hmore)
      (odd_part_64 hn h2 hm6 (sublist _ (by decide)))).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hm32 := lift_power_of_two (by decide) h16 hm4
  have hm64 := lift_power_of_two (by decide) hm32 hnot32
  have hm7 := lift_power_of_two (by decide) hm64 hm6
  exact (hC hm7 (high_fermat_factor hn hS hge h2 h5 hm7 (Nat.ne_zero_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 48) h48)))
    (fun h => odd_part_128 hn h2 h (sublist _ (by decide)))).trans
    ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
