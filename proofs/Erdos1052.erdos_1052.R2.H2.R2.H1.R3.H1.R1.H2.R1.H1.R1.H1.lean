import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

/-!
Step H1 of Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1.R1.H2.R1.H1.R1: if every prime factor of the
fixed core c is 1 mod 3, every prime factor of the smaller index d is at most c.
3 is forced to be a simple prime; the 3-adic ledger (through seed_divisibility of R2.H2.R2) makes
every other simple prime 1 mod 3 and keeps 3 out of a. A prime q = 2 mod 3 of a gives a prime
2 mod 3 in (2^a+1)/(2^(a/q)+1), which can be neither simple nor in c. A prime q = 1 mod 3 of a gives
a prime s = 3 mod 8 of (2^q+1)/3 with q | s - 1 (minus two is a square modulo the seed primes);
s is not simple since (1+s)/4 would be 2 mod 3, so s divides c.
-/
-- Credit: @sarrazola

open Finset

namespace H1Partial

/-- A prime dividing a product of distinct primes is one of them. -/
theorem mem_of_prime_dvd_prod {S : Finset ℕ} (hS : ∀ t ∈ S, t.Prime) {s : ℕ} (hs : s.Prime)
    (h : s ∣ ∏ t ∈ S, t) : s ∈ S := by
  obtain ⟨t, ht, hst⟩ := (hs.prime.dvd_finsetProd_iff (fun t : ℕ => t)).mp h
  have := ((hS t ht).dvd_iff_eq hs.ne_one).mp hst
  exact this ▸ ht

/-- If 3 is a simple prime, the 3-adic valuation of c times the product of S is exactly one. -/
theorem not_nine_dvd {c : ℕ} {S : Finset ℕ} (hS : ∀ t ∈ S, t.Prime) (h3 : 3 ∈ S)
    (h3c : ¬ 3 ∣ c) : ¬ 9 ∣ c * ∏ t ∈ S, t := by
  intro h9
  rw [← Finset.mul_prod_erase S (fun t : ℕ => t) h3] at h9
  have h3' : ¬ 3 ∣ ∏ t ∈ S.erase 3, t := by
    intro hd
    have hm := mem_of_prime_dvd_prod (fun t ht => hS t (Finset.mem_of_mem_erase ht)) Nat.prime_three hd
    simp at hm
  have : 3 ∣ c * ∏ t ∈ S.erase 3, t := by
    have e : c * (3 * ∏ t ∈ S.erase 3, t) = 3 * (c * ∏ t ∈ S.erase 3, t) := by ring
    rw [e] at h9
    exact Nat.dvd_of_mul_dvd_mul_left (show 0 < 3 by norm_num) (show 3 * 3 ∣ 3 * (c * ∏ t ∈ S.erase 3, t) from h9)
  rcases (Nat.prime_three.dvd_mul).mp this with h | h
  · exact h3c h
  · exact h3' h

/-- With 3 simple, no other simple prime is 2 mod 3, and 3 does not divide a. -/
theorem three_simple {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hodd : Odd a) (hc : Odd c)
    (hS : ∀ t ∈ S, t.Prime ∧ ¬ t ∣ 2^a*c)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) * (∏ t ∈ S, (1+t)) =
      2*(2^a*c)*(∏ t ∈ S, t))
    (h3 : 3 ∈ S) : (∀ t ∈ S, t ≠ 3 → t % 3 = 1) ∧ ¬ 3 ∣ a := by
  have key := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  have hP : ∀ t ∈ S, t.Prime := fun t ht => (hS t ht).1
  have h3c : ¬ 3 ∣ c := fun h => (hS 3 h3).2 (dvd_mul_of_dvd_right h _)
  have hnine := not_nine_dvd hP h3 h3c
  have hseed : 3 ∣ 2^a+1 := by
    have := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.twoPowOddModThree hodd
    omega
  have hsplit : 2^a+1 ∣ c * ∏ t ∈ S, t := (dvd_mul_right _ _).trans key
  refine ⟨fun t ht hne => ?_, fun h3a => ?_⟩
  · by_contra hres
    have tp := hP t ht
    have t2 : t % 3 = 2 := by
      have h0 : t % 3 ≠ 0 := fun h0 => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three tp).mp
        (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
    have h3t : 3 ∣ ordCompl[2] (1+t) := by
      have : 3 ∣ 1 + t := by omega
      exact (Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_right _ (by norm_num : Nat.Coprime 3 2))
        (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact this))
    have hprodt : ordCompl[2] (1+t) ∣ ∏ q ∈ S, ordCompl[2] (1+q) :=
      Finset.dvd_prod_of_mem (fun q => ordCompl[2] (1+q)) ht
    apply hnine
    exact (Nat.mul_dvd_mul hseed (h3t.trans hprodt)).trans key
  · obtain ⟨k, rfl⟩ := h3a
    have hk : Odd k := Nat.Odd.of_mul_right hodd
    have h9 : 9 ∣ 2^(3*k)+1 := by
      have e : 2^(3*k)+1 = (2^k)^3 + 1 := by rw [mul_comm 3 k, pow_mul]
      have hx := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.twoPowOddModThree hk
      rw [e]
      obtain ⟨y, hy⟩ : ∃ y, 2^k = 3*y + 2 := ⟨2^k/3, by omega⟩
      rw [hy]
      exact ⟨3*y^3 + 6*y^2 + 4*y + 1, by ring⟩
    exact hnine (h9.trans hsplit)

/-- A number that is 2 mod 3 has a prime factor that is 2 mod 3. -/
theorem exists_prime_two_mod_three (n : ℕ) (hn : n % 3 = 2) :
    ∃ s, s.Prime ∧ s ∣ n ∧ s % 3 = 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    by_cases h : p % 3 = 2
    · exact ⟨p, hp, hpn, h⟩
    · obtain ⟨k, rfl⟩ := hpn
      have hp3 : p % 3 = 1 := by
        have h0 : p % 3 ≠ 0 := by
          intro h0
          have : 3 ∣ p * k := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) k
          omega
        omega
      have hk : k % 3 = 2 := by
        rw [Nat.mul_mod, hp3, one_mul, Nat.mod_mod] at hn
        exact hn
      have hk0 : k ≠ 0 := by rintro rfl; simp at hn
      have hlt : k < p * k := by
        have := hp.two_le
        nlinarith [Nat.pos_of_ne_zero hk0]
      obtain ⟨s, hs, hsk, hs3⟩ := ih k hlt hk
      exact ⟨s, hs, dvd_mul_of_dvd_right hsk p, hs3⟩

/-- With 3 simple, every prime factor of a that is 2 mod 3 is at most c. -/
theorem two_mod_three_le_core {a c q : ℕ} {S : Finset ℕ} (ha : 0 < a) (hodd : Odd a) (hc : Odd c)
    (hS : ∀ t ∈ S, t.Prime ∧ ¬ t ∣ 2^a*c)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) * (∏ t ∈ S, (1+t)) =
      2*(2^a*c)*(∏ t ∈ S, t))
    (h3 : 3 ∈ S) (hq : q.Prime) (hq3 : q % 3 = 2) (hqa : q ∣ a) : q ≤ c := by
  obtain ⟨hone, -⟩ := three_simple ha hodd hc hS hbal h3
  have key := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  have hsplit : 2^a+1 ∣ c * ∏ t ∈ S, t := (dvd_mul_right _ _).trans key
  obtain ⟨k, rfl⟩ := hqa
  obtain ⟨hqo, hk⟩ := Nat.odd_mul.mp hodd
  have hx : 2^k % 3 = 2 := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.twoPowOddModThree hk
  obtain ⟨Q, hQ, hQ3⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.oddPowerPlusOneFactor hx hqo
  rw [hq3] at hQ3
  obtain ⟨s, hs, hsQ, hs3⟩ := exists_prime_two_mod_three Q hQ3
  have hpow : (2^k)^q = 2^(q*k) := by rw [← pow_mul, mul_comm]
  have hsA : s ∣ 2^(q*k) + 1 := by rw [← hpow, hQ]; exact dvd_mul_of_dvd_right hsQ _
  have hs2 : s ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2^(q*k) := dvd_pow_self 2 (by omega)
    omega
  have hsc : s ∣ c := by
    rcases hs.dvd_mul.mp (hsA.trans hsplit) with h | h
    · exact h
    · have hmem := mem_of_prime_dvd_prod (fun t ht => (hS t ht).1) hs h
      have := hone s hmem (by omega)
      omega
  have hsle : s ≤ c := Nat.le_of_dvd hc.pos hsc
  suffices q ≤ s by omega
  have : Fact s.Prime := ⟨hs⟩
  have hso : Odd s := hs.odd_of_ne_two hs2
  have hsx : ¬ s ∣ 2^k := fun h => hs2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp (hs.dvd_of_dvd_pow h))
  by_cases hdx : s ∣ 2^k + 1
  · have lte := padicValNat.pow_add_pow (x := 2^k) (y := 1) hso (by simpa using hdx) hsx hqo
    rw [one_pow, hQ, padicValNat.mul (by positivity) (by rintro rfl; simp at hQ3)] at lte
    have h1 : 1 ≤ padicValNat s Q := one_le_padicValNat_of_dvd (by rintro rfl; simp at hQ3) hsQ
    have h2 : 1 ≤ padicValNat s q := by omega
    have hsq : s ∣ q := dvd_of_one_le_padicValNat h2
    exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hs hq).mp hsq).symm
  · have hz : ((2:ZMod s)^k)^q + 1 = 0 := by
      have := (ZMod.natCast_eq_zero_iff ((2^k)^q + 1) s).mpr (by rw [hpow]; exact hsA)
      push_cast at this
      exact this
    have hy : (-(2:ZMod s)^k)^q = 1 := by
      rw [hqo.neg_pow]
      linear_combination -hz
    have hord := orderOf_dvd_of_pow_eq_one hy
    rcases (Nat.dvd_prime hq).mp hord with h1 | hqq
    · exfalso
      rw [orderOf_eq_one_iff] at h1
      apply hdx
      apply (ZMod.natCast_eq_zero_iff (2^k + 1) s).mp
      push_cast
      linear_combination -h1
    · have hne : (-(2:ZMod s)^k) ≠ 0 := by
        intro h0
        rw [h0, zero_pow hq.ne_zero] at hy
        exact zero_ne_one hy
      have hdvd := ZMod.orderOf_dvd_card_sub_one hne
      rw [hqq] at hdvd
      have := Nat.le_of_dvd (by have := hs.two_le; omega) hdvd
      omega

/-- Primes dividing 2^a+1 with a odd are 1 or 3 mod 8 (minus two is a square). -/
theorem seed_mod_eight {a s : ℕ} (ha : Odd a) (hs : s.Prime) (hd : s ∣ 2^a+1) :
    s % 8 = 1 ∨ s % 8 = 3 := by
  obtain ⟨k, hk⟩ := ha
  have hne : s ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
    omega
  have : Fact s.Prime := ⟨hs⟩
  have hz : (2:ZMod s)^a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2^a+1) s).2 hd
  apply (ZMod.exists_sq_eq_neg_two_iff hne).mp
  refine ⟨(2:ZMod s)^(k+1), ?_⟩
  rw [← pow_add, show k+1+(k+1) = a+1 by omega, pow_succ]
  linear_combination -2*hz

/-- A number that is 3 mod 8, all of whose prime factors are 1 or 3 mod 8, has a prime factor 3 mod 8. -/
theorem exists_prime_three_mod_eight (n : ℕ) (hn : n % 8 = 3)
    (hall : ∀ p, p.Prime → p ∣ n → p % 8 = 1 ∨ p % 8 = 3) :
    ∃ s, s.Prime ∧ s ∣ n ∧ s % 8 = 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    rcases hall p hp hpn with h1 | h3
    · obtain ⟨k, rfl⟩ := hpn
      have hk : k % 8 = 3 := by
        rw [Nat.mul_mod, h1, one_mul, Nat.mod_mod] at hn
        exact hn
      have hk0 : k ≠ 0 := by rintro rfl; simp at hn
      have hlt : k < p * k := by
        have := hp.two_le
        nlinarith [Nat.pos_of_ne_zero hk0]
      obtain ⟨s, hs, hsk, hs3⟩ := ih k hlt hk (fun r hr hrk => hall r hr (dvd_mul_of_dvd_right hrk p))
      exact ⟨s, hs, dvd_mul_of_dvd_right hsk p, hs3⟩
    · exact ⟨p, hp, hpn, h3⟩

/-- Nine does not divide 2^q+1 when 3 does not divide q. -/
theorem not_nine_dvd_pow_add_one {q : ℕ} (hq : ¬ 3 ∣ q) : ¬ 9 ∣ 2^q+1 := by
  intro h
  have e : 2^q = 64^(q/6) * 2^(q%6) := by
    rw [show (64:ℕ) = 2^6 by norm_num, ← pow_mul, ← pow_add, Nat.div_add_mod]
  have hm : (2^q+1) % 9 = (2^(q%6) + 1) % 9 := by
    rw [e, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hr : q % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have h3 : q % 6 ≠ 0 ∧ q % 6 ≠ 3 := by omega
  interval_cases hq6 : q % 6 <;> simp_all <;> omega

/-- If every prime of c is 1 mod 3, every prime q = 1 mod 3 dividing a is below c. -/
theorem one_mod_three_le_core {a c q : ℕ} {S : Finset ℕ} (ha : 0 < a) (hodd : Odd a) (hc : Odd c)
    (hc1 : ∀ t ∈ c.primeFactors, t % 3 = 1)
    (hS : ∀ t ∈ S, t.Prime ∧ ¬ t ∣ 2^a*c)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) * (∏ t ∈ S, (1+t)) =
      2*(2^a*c)*(∏ t ∈ S, t))
    (h3 : 3 ∈ S) (hq : q.Prime) (hq3 : q % 3 = 1) (hqa : q ∣ a) : q ≤ c := by
  obtain ⟨hone, -⟩ := three_simple ha hodd hc hS hbal h3
  have key := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  have hsplit : 2^a+1 ∣ c * ∏ t ∈ S, t := (dvd_mul_right _ _).trans key
  have hP : ∀ t ∈ S, t.Prime := fun t ht => (hS t ht).1
  have hq2 : q ≠ 2 := by rintro rfl; norm_num at hq3
  have hqo : Odd q := hq.odd_of_ne_two hq2
  have hq3' : ¬ 3 ∣ q := by omega
  have hqge : 3 ≤ q := by have := hq.two_le; omega
  obtain ⟨k, rfl⟩ := hqa
  obtain ⟨-, hk⟩ := Nat.odd_mul.mp hodd
  -- 2^q+1 divides 2^a+1
  have hdivq : 2^q+1 ∣ 2^(q*k)+1 := by
    have := hk.nat_add_dvd_pow_add_pow (2^q) 1
    simpa [← pow_mul] using this
  -- W = (2^q+1)/3 is 3 mod 8
  have h3q : 3 ∣ 2^q+1 := by
    have := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.twoPowOddModThree hqo
    omega
  obtain ⟨W, hW⟩ := h3q
  have h8 : (2^q+1) % 8 = 1 := by
    have h83 : 2^3 ∣ 2^q := pow_dvd_pow 2 hqge
    norm_num at h83
    omega
  have hW8 : W % 8 = 3 := by omega
  have hWall : ∀ p, p.Prime → p ∣ W → p % 8 = 1 ∨ p % 8 = 3 := fun p hp hpW =>
    seed_mod_eight hodd hp ((dvd_mul_of_dvd_right hpW 3).trans (hW ▸ hdivq))
  obtain ⟨s, hs, hsW, hs8⟩ := exists_prime_three_mod_eight W hW8 hWall
  have hsq : s ∣ 2^q+1 := hW ▸ dvd_mul_of_dvd_right hsW 3
  have hsA : s ∣ 2^(q*k)+1 := hsq.trans hdivq
  have hs3 : s ≠ 3 := by
    rintro rfl
    exact not_nine_dvd_pow_add_one hq3' (hW ▸ Nat.mul_dvd_mul_left 3 hsW)
  -- q < s by the order of -2 mod s
  have hqs : q < s := by
    have : Fact s.Prime := ⟨hs⟩
    have hz : (2:ZMod s)^q + 1 = 0 := by simpa using (ZMod.natCast_eq_zero_iff (2^q+1) s).2 hsq
    have hy : (-2 : ZMod s)^q = 1 := by rw [hqo.neg_pow]; linear_combination -hz
    rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hy) with h1 | hqq
    · exfalso
      rw [orderOf_eq_one_iff] at h1
      have h3s : ((3 : ℕ) : ZMod s) = 0 := by push_cast; linear_combination -h1
      have := (ZMod.natCast_eq_zero_iff 3 s).mp h3s
      exact hs3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp this)
    · have hne : (-2 : ZMod s) ≠ 0 := by
        intro h0; rw [h0, zero_pow hq.ne_zero] at hy; exact zero_ne_one hy
      have hdvd := ZMod.orderOf_dvd_card_sub_one hne
      rw [hqq] at hdvd
      have := Nat.le_of_dvd (by have := hs.two_le; omega) hdvd
      omega
  -- s is not a simple prime
  have hsS : s ∉ S := by
    intro hsS
    have hs1 : s % 3 = 1 := hone s hsS hs3
    obtain ⟨z, hz⟩ : ∃ z, 1 + s = 4 * z := ⟨(1+s)/4, by omega⟩
    have hz3 : z % 3 = 2 := by omega
    obtain ⟨s', hs', hs'z, hs'3⟩ := exists_prime_two_mod_three z hz3
    have hs'2 : s' ≠ 2 := by rintro rfl; omega
    have hs'1 : s' ∣ ordCompl[2] (1+s) := by
      have h1 : s' ∣ 1 + s := hz ▸ dvd_mul_of_dvd_right hs'z 4
      exact Nat.Coprime.dvd_of_dvd_mul_left
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes hs' Nat.prime_two).mpr hs'2))
        (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact h1)
    have hprod : ordCompl[2] (1+s) ∣ ∏ t ∈ S, ordCompl[2] (1+t) :=
      Finset.dvd_prod_of_mem (fun t => ordCompl[2] (1+t)) hsS
    have hc' : s' ∣ c * ∏ t ∈ S, t := (hs'1.trans hprod).trans ((dvd_mul_left _ _).trans key)
    rcases hs'.dvd_mul.mp hc' with h | h
    · have := hc1 s' (Nat.mem_primeFactors.mpr ⟨hs', h, hc.pos.ne'⟩)
      omega
    · have hmem := mem_of_prime_dvd_prod hP hs' h
      have := hone s' hmem (by omega)
      omega
  have hsc : s ∣ c := by
    rcases hs.dvd_mul.mp (hsA.trans hsplit) with h | h
    · exact h
    · exact absurd (mem_of_prime_dvd_prod hP hs h) hsS
  exact hqs.le.trans (Nat.le_of_dvd hc.pos hsc)

/-- H1 for every core whose prime factors are all 1 mod 3, with L = c. -/
theorem special_case : ∀ c : ℕ, Odd c → (∀ t ∈ c.primeFactors, 2 ≤ c.factorization t) →
    (∀ t ∈ c.primeFactors, t % 3 = 1) →
    ∀ m : ℕ, ∃ L : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2^a*c
    let u := ∏ t ∈ b.primeFactors, (1+t^b.factorization t)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ t ∈ S, t.Prime ∧ ¬ t ∣ b) →
    u*(∏ t ∈ S, (1+t)) = (2*b)*(∏ t ∈ S, t) →
    a%2 = 1 → a.primeFactors.card = m → ¬ a.Prime →
    ∀ p r : ℕ, p ∈ S → r ∈ S → p*r ∣ 2^a+1 →
    let d := orderOf (-2 : ZMod p)
    1 < d → d < orderOf (-2 : ZMod r) →
    ∀ q ∈ d.primeFactors, q ≤ L := by
  intro c hc _ hc1 m
  refine ⟨c, ?_⟩
  intro a S b u ha _ hsub hS hbal hodd _ _ p r hp _ hpr d _ _ q hq
  have hao : Odd a := Nat.odd_iff.mpr hodd
  have ha0 : 0 < a := by omega
  have key := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha0 hc S hbal
  have hP : ∀ t ∈ S, t.Prime := fun t ht => (hS t ht).1
  have h3S : 3 ∈ S := by
    have h3a : 3 ∣ 2^a+1 := by
      have := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.twoPowOddModThree hao
      omega
    rcases Nat.prime_three.dvd_mul.mp (h3a.trans ((dvd_mul_right _ _).trans key)) with h | h
    · have := hc1 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h, hc.pos.ne'⟩)
      norm_num at this
    · exact mem_of_prime_dvd_prod hP Nat.prime_three h
  have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (hsub hp)).1
  obtain ⟨hda, -, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.odd_index hao (hP p hp)
    (by omega) ((dvd_mul_right p r).trans hpr)
  have hqP := Nat.prime_of_mem_primeFactors hq
  have hqa : q ∣ a := (Nat.dvd_of_mem_primeFactors hq).trans hda
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨j, hj⟩ := hao
    omega
  have hmod : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · exfalso
    have hq3 : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqP).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    exact (three_simple ha0 hao hc hS hbal h3S).2 (hq3 ▸ hqa)
  · exact one_mod_three_le_core ha0 hao hc hc1 hS hbal h3S hqP h1 hqa
  · exact two_mod_three_le_core ha0 hao hc hS hbal h3S hqP h2 hqa

end H1Partial

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1_H1_R1.H1 :=
  H1Partial.special_case
