import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1

-- Credit: @ptc-prover-bot
/-!
Erdos1052 leaf R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1, case k = 1: the balance
(2^p+1) * prod (r+1) = 2^(p-3) * 9 * prod r has no solution (p prime, 400 < p, p % 3 = 2).

Proof idea.
* Every prime of T divides the left side exactly once; odd primes other than 3 dividing a factor lie in T.
* v3 of the left side is 2, and 3 divides 2^p+1, so at most one r in T has 3 | r+1.
* (2^p+1)/3 is 2 mod 3, so a prime q = 2 mod 3 divides it; q is in T, 3 | q+1, and 2p | q-1, so q > 800.
* Child map: for r with some c in T dividing r+1 choose one; it is injective (c^2 would divide the left side)
  and r-1 >= 2(c-1).  Hence sum over T of 1/(r-1) <= 2 * sum over leaves.
* A leaf has r+1 = 2^a (so r = 31, 127 or r >= 511) or r = q.  Leaf sum <= 1/30+1/126+1/128+1/802.
* So sum 1/r < 0.101, giving prod (1+1/r) <= 1/(1-0.101) < 1.12, but the balance forces prod (1+1/r) >= 1.12.
-/

namespace Erdos1052KOne

open Finset

theorem exists_prime_mod3_two : ∀ n : ℕ, n % 3 = 2 → ∃ q, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hn1 : n ≠ 1 := by omega
    have hq := Nat.minFac_prime hn1
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have hq3 : n.minFac % 3 ≠ 0 := by
      intro h
      have h3 : 3 ∣ n.minFac := Nat.dvd_of_mod_eq_zero h
      have : 3 ∣ n := h3.trans ⟨m, hm⟩
      omega
    by_cases h2 : n.minFac % 3 = 2
    · exact ⟨n.minFac, hq, ⟨m, hm⟩, h2⟩
    · have h1 : n.minFac % 3 = 1 := by omega
      have hm3 : m % 3 = 2 := by
        have : (n.minFac * m) % 3 = 2 := by rw [← hm]; exact hn
        rw [Nat.mul_mod, h1] at this
        omega
      have hmlt : m < n := by
        have h2le := hq.two_le
        have hm0 : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · rw [h] at hm3; simp at hm3
          · exact h
        rw [hm]; nlinarith
      obtain ⟨q, hqp, hqd, hq2⟩ := ih m hmlt hm3
      exact ⟨q, hqp, hqd.trans (Dvd.intro_left _ hm.symm), hq2⟩

theorem two_pow_add_one_mod_nine (p : ℕ) (hp : p % 6 = 5) : (2 ^ p + 1) % 9 = 6 := by
  have h : p = 6 * (p / 6) + 5 := by omega
  rw [h, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem prime_factor_order (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
    (hd : q ∣ 2 ^ p + 1) : 2 * p ∣ q - 1 := by
  have := Fact.mk hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
    omega
  have hz : ((2 ^ p + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod q) ^ p = -1 := by linear_combination hz
  have hone : (2 : ZMod q) ^ (2 * p) = 1 := by
    rw [pow_mul', hneg]; norm_num
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  have hm1 : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod q) = 0 := by linear_combination -h
    exact h2ne h2
  have hdvd : orderOf (2 : ZMod q) ∣ 2 * p := orderOf_dvd_of_pow_eq_one hone
  have hndp : ¬ orderOf (2 : ZMod q) ∣ p := by
    intro h
    have := (orderOf_dvd_iff_pow_eq_one).mp h
    rw [hneg] at this
    exact hm1 this
  have hpow := pow_orderOf_eq_one (2 : ZMod q)
  have hd2p : orderOf (2 : ZMod q) = 2 * p := by
    obtain ⟨y, z, hy, hz', hyz⟩ := Nat.dvd_mul.mp hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hy with h1 | h1
    · subst h1
      rw [one_mul] at hyz
      exact absurd (hyz ▸ hz') hndp
    · subst h1
      rcases (Nat.dvd_prime hp).mp hz' with h2 | h2
      · subst h2
        exfalso
        rw [← hyz] at hpow
        have h3z : ((3 : ℕ) : ZMod q) = 0 := by
          push_cast
          linear_combination hpow
        rw [ZMod.natCast_eq_zero_iff] at h3z
        exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3z)
      · rw [← hyz, h2]
  have := ZMod.orderOf_dvd_card_sub_one h2ne
  rw [hd2p] at this
  exact this

/-- Product inequality: prod (1 + x_i) * (1 - sum x_i) ≤ 1 and 1 ≤ prod (1 + x_i) for x_i ≥ 0. -/
theorem prod_mul_le (s : Finset ℕ) (x : ℕ → ℚ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    1 ≤ (∏ i ∈ s, (1 + x i)) ∧ (∏ i ∈ s, (1 + x i)) * (1 - ∑ i ∈ s, x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hxa : 0 ≤ x a := hx a (mem_insert_self a s)
    obtain ⟨h1, h2⟩ := ih (fun i hi => hx i (mem_insert_of_mem hi))
    rw [prod_insert ha, sum_insert ha]
    set P := ∏ i ∈ s, (1 + x i)
    set S := ∑ i ∈ s, x i
    refine ⟨by nlinarith, ?_⟩
    have : (1 + x a) * P * (1 - (x a + S)) = (1 + x a) * (P * (1 - S) - P * x a) := by ring
    rw [this]
    have hPx : x a ≤ P * x a := by nlinarith
    have : P * (1 - S) - P * x a ≤ 1 - x a := by linarith
    calc (1 + x a) * (P * (1 - S) - P * x a) ≤ (1 + x a) * (1 - x a) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ ≤ 1 := by nlinarith

/-- Distinct powers of two from 2^9 on: the sum of their reciprocals is at most 1/256. -/
theorem pow_two_recip_sum (B : Finset ℕ) (g : ℕ → ℕ) (hg : ∀ r ∈ B, r + 1 = 2 ^ g r ∧ 9 ≤ g r) :
    ∑ r ∈ B, (1 : ℚ) / ((r : ℚ) + 1) ≤ 1 / 256 := by
  have hinj : Set.InjOn g B := by
    intro r1 h1 r2 h2 h
    have e1 := (hg r1 h1).1
    have e2 := (hg r2 h2).1
    have : r1 + 1 = r2 + 1 := by rw [e1, e2, h]
    omega
  have hpt : ∀ r ∈ B, (1 : ℚ) / ((r : ℚ) + 1) = (1 / 2 : ℚ) ^ g r := by
    intro r hr
    have e : ((r : ℚ) + 1) = (2 : ℚ) ^ g r := by exact_mod_cast (hg r hr).1
    rw [e, one_div_pow, one_div]
  rw [sum_congr rfl hpt, ← sum_image (f := fun a => (1 / 2 : ℚ) ^ a) hinj]
  set A := B.image g
  have hA : A ⊆ Ico 9 (A.sup id + 1) := by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ha
    refine mem_Ico.mpr ⟨(hg r hr).2, Nat.lt_succ_of_le ?_⟩
    exact le_sup (f := id) ha
  calc ∑ a ∈ A, (1 / 2 : ℚ) ^ a ≤ ∑ a ∈ Ico 9 (A.sup id + 1), (1 / 2 : ℚ) ^ a :=
        sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => by positivity)
    _ ≤ (1 / 2 : ℚ) ^ 9 / (1 - 1 / 2) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = 1 / 256 := by norm_num

section Main

variable {p : ℕ} {T : Finset ℕ}

/-- No square of a member of T divides the left side. -/
theorem no_sq (hT : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 3) * 9 * (∏ r ∈ T, r)) {c : ℕ} (hc : c ∈ T)
    (h : c * c ∣ (2 ^ p + 1) * (∏ r ∈ T, (r + 1))) : False := by
  have hcp := (hT c hc).1
  have hc3 := (hT c hc).2
  have hR : ∏ r ∈ T, r = c * ∏ r ∈ T.erase c, r := (mul_prod_erase T (fun r => r) hc).symm
  rw [E, hR] at h
  have h' : c ∣ 2 ^ (p - 3) * 9 * ∏ r ∈ T.erase c, r := by
    have : c * c ∣ c * (2 ^ (p - 3) * 9 * ∏ r ∈ T.erase c, r) := by
      have e : 2 ^ (p - 3) * 9 * (c * ∏ r ∈ T.erase c, r) =
          c * (2 ^ (p - 3) * 9 * ∏ r ∈ T.erase c, r) := by ring
      rw [← e]; exact h
    exact Nat.dvd_of_mul_dvd_mul_left hcp.pos this
  rcases hcp.dvd_mul.mp h' with h1 | h1
  · rcases hcp.dvd_mul.mp h1 with h2 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hcp Nat.prime_two).mp (hcp.dvd_of_dvd_pow h2)
      omega
    · have h9 : c ∣ 3 ^ 2 := by norm_num; exact h2
      have := (Nat.prime_dvd_prime_iff_eq hcp Nat.prime_three).mp (hcp.dvd_of_dvd_pow h9)
      omega
  · obtain ⟨r, hr, hcr⟩ := (Prime.dvd_finsetProd_iff hcp.prime _).mp h1
    have hrT := mem_of_mem_erase hr
    have := (Nat.prime_dvd_prime_iff_eq hcp (hT r hrT).1).mp hcr
    exact ne_of_mem_erase hr this.symm

/-- Odd primes other than 3 dividing the left side lie in T. -/
theorem force (hT : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 3) * 9 * (∏ r ∈ T, r)) {d : ℕ}
    (hd : d.Prime) (hd2 : d ≠ 2) (hd3 : d ≠ 3) (h : d ∣ (2 ^ p + 1) * (∏ r ∈ T, (r + 1))) : d ∈ T := by
  rw [E] at h
  rcases hd.dvd_mul.mp h with h1 | h1
  · rcases hd.dvd_mul.mp h1 with h2 | h2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp (hd.dvd_of_dvd_pow h2)) hd2
    · have h9 : d ∣ 3 ^ 2 := by norm_num; exact h2
      exact absurd ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_three).mp (hd.dvd_of_dvd_pow h9)) hd3
  · obtain ⟨r, hr, hdr⟩ := (Prime.dvd_finsetProd_iff hd.prime _).mp h1
    rwa [(Nat.prime_dvd_prime_iff_eq hd (hT r hr).1).mp hdr]

/-- 27 does not divide the left side. -/
theorem no_27 (hT : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 3) * 9 * (∏ r ∈ T, r))
    (h : 27 ∣ (2 ^ p + 1) * (∏ r ∈ T, (r + 1))) : False := by
  rw [E] at h
  have h' : 3 ∣ 2 ^ (p - 3) * ∏ r ∈ T, r := by
    have : 9 * 3 ∣ 9 * (2 ^ (p - 3) * ∏ r ∈ T, r) := by
      have e : 2 ^ (p - 3) * 9 * (∏ r ∈ T, r) = 9 * (2 ^ (p - 3) * ∏ r ∈ T, r) := by ring
      rw [← e]; exact h
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) this
  rcases Nat.prime_three.dvd_mul.mp h' with h1 | h1
  · have := Nat.prime_three.dvd_of_dvd_pow h1
    omega
  · obtain ⟨r, hr, h3r⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h1
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hT r hr).1).mp h3r
    have := (hT r hr).2
    omega

theorem pair_dvd {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    (a + 1) * (b + 1) ∣ ∏ r ∈ T, (r + 1) := by
  have hsub : ({a, b} : Finset ℕ) ⊆ T := by simp [insert_subset_iff, ha, hb]
  have h := prod_dvd_prod_of_subset _ _ (fun r => r + 1) hsub
  rwa [prod_pair hab] at h

end Main

theorem k_one_false (p : ℕ) (hp : p.Prime) (hp400 : 400 < p) (hp3 : p % 3 = 2) (T : Finset ℕ)
    (hT' : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
    (E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 3) * 9 * (∏ r ∈ T, r)) : False := by
  classical
  have hT : ∀ r ∈ T, r.Prime ∧ 3 < r := fun r hr => ⟨(hT' r hr).1, (hT' r hr).2.1⟩
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  -- 3 divides 2^p + 1
  have h3s : 3 ∣ 2 ^ p + 1 := by
    have ho : Odd p := Nat.odd_iff.mpr hodd
    simpa using ho.nat_add_dvd_pow_add_pow 2 1
  -- the seed prime q
  have h9 := two_pow_add_one_mod_nine p (by omega)
  obtain ⟨q, hq, hqd, hq3⟩ := exists_prime_mod3_two ((2 ^ p + 1) / 3) (by omega)
  have hqs : q ∣ 2 ^ p + 1 := hqd.trans (Nat.div_dvd_of_dvd h3s)
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
    omega
  have hqne3 : q ≠ 3 := by rintro rfl; norm_num at hq3
  have hqT : q ∈ T := force hT E hq hq2 hqne3 (hqs.mul_right _)
  have hqbig : 803 ≤ q := by
    have h2p := prime_factor_order p q hp hq hqne3 hqs
    have hq1 : 0 < q - 1 := by have := hq.two_le; omega
    have := Nat.le_of_dvd hq1 h2p
    omega
  -- q is the only element of T with 3 | r + 1
  have huniq : ∀ r ∈ T, 3 ∣ r + 1 → r = q := by
    intro r hr h3r
    by_contra hne
    apply no_27 hT E
    have h3q : 3 ∣ q + 1 := by omega
    have hpair := pair_dvd hr hqT hne
    have : 3 * (3 * 3) ∣ (2 ^ p + 1) * ((r + 1) * (q + 1)) :=
      mul_dvd_mul h3s (mul_dvd_mul h3r h3q)
    exact this.trans (mul_dvd_mul_left _ hpair)
  -- child structure
  let hasChild : ℕ → Prop := fun r => ∃ c ∈ T, c ∣ r + 1
  have hch : ∀ r ∈ T.filter hasChild, ∃ c, c ∈ T ∧ c ∣ r + 1 := by
    intro r hr
    obtain ⟨c, hc, hcd⟩ := (mem_filter.mp hr).2
    exact ⟨c, hc, hcd⟩
  choose! f hfT hfd using hch
  have hfinj : Set.InjOn f (T.filter hasChild) := by
    intro r1 h1 r2 h2 heq
    by_contra hne
    have hr1 := (mem_filter.mp h1).1
    have hr2 := (mem_filter.mp h2).1
    apply no_sq hT E (hfT r1 h1)
    have hpair := pair_dvd hr1 hr2 hne
    have hd2 : f r1 ∣ r2 + 1 := heq ▸ hfd r2 h2
    have : f r1 * f r1 ∣ (r1 + 1) * (r2 + 1) := mul_dvd_mul (hfd r1 h1) hd2
    exact (this.trans hpair).mul_left _
  have hfle : ∀ r ∈ T.filter hasChild, 2 * f r ≤ r + 1 := by
    intro r hr
    have hrT := (mem_filter.mp hr).1
    have hcT := hfT r hr
    have hc := hT _ hcT
    have hr' := hT r hrT
    have hcodd : Nat.Coprime 2 (f r) :=
      (Nat.coprime_primes Nat.prime_two hc.1).mpr (by omega)
    have h2r : 2 ∣ r + 1 := by
      have := Nat.odd_iff.mp (hr'.1.odd_of_ne_two (by omega))
      omega
    exact Nat.le_of_dvd (by omega) (hcodd.mul_dvd_of_dvd_of_dvd h2r (hfd r hr))
  -- weights
  let w : ℕ → ℚ := fun r => 1 / ((r : ℚ) - 1)
  have hwpos : ∀ r ∈ T, 0 ≤ w r := by
    intro r hr
    have : (3 : ℚ) < r := by exact_mod_cast (hT r hr).2
    have : (0 : ℚ) < (r : ℚ) - 1 := by linarith
    exact le_of_lt (one_div_pos.mpr this)
  have hwchild : ∀ r ∈ T.filter hasChild, w r ≤ w (f r) / 2 := by
    intro r hr
    have hle := hfle r hr
    have hc3 : (3 : ℚ) < f r := by exact_mod_cast (hT _ (hfT r hr)).2
    have hleQ : (2 : ℚ) * f r ≤ r + 1 := by exact_mod_cast hle
    have h1 : (0 : ℚ) < (f r : ℚ) - 1 := by linarith
    have h2 : (0 : ℚ) < (r : ℚ) - 1 := by linarith
    show 1 / ((r : ℚ) - 1) ≤ 1 / ((f r : ℚ) - 1) / 2
    rw [div_div, div_le_div_iff₀ h2 (by positivity)]
    linarith
  set W := ∑ r ∈ T, w r
  set Lv := T.filter (fun r => ¬ hasChild r)
  have hsplit : W = ∑ r ∈ T.filter hasChild, w r + ∑ r ∈ Lv, w r :=
    (sum_filter_add_sum_filter_not T hasChild w).symm
  have hNL : ∑ r ∈ T.filter hasChild, w r ≤ W / 2 := by
    calc ∑ r ∈ T.filter hasChild, w r ≤ ∑ r ∈ T.filter hasChild, w (f r) / 2 :=
          sum_le_sum hwchild
      _ = (∑ c ∈ (T.filter hasChild).image f, w c) / 2 := by
          rw [sum_image hfinj, sum_div]
      _ ≤ W / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          apply sum_le_sum_of_subset_of_nonneg
          · intro c hc
            obtain ⟨r, hr, rfl⟩ := mem_image.mp hc
            exact hfT r hr
          · intro c hc _; exact hwpos c hc
  have hW : W ≤ 2 * ∑ r ∈ Lv, w r := by linarith
  -- classification of leaves
  have hleaf : ∀ r ∈ Lv, r = q ∨ ∃ a, r + 1 = 2 ^ a := by
    intro r hr
    have hrT := (mem_filter.mp hr).1
    have hnc := (mem_filter.mp hr).2
    obtain ⟨a, m, hm, hrm⟩ := Nat.exists_eq_two_pow_mul_odd (n := r + 1) (by omega)
    by_cases hm1 : m = 1
    · right; exact ⟨a, by rw [hrm, hm1, mul_one]⟩
    · have hmf := Nat.minFac_prime hm1
      have hdm : m.minFac ∣ r + 1 := (Nat.minFac_dvd m).trans (Dvd.intro_left _ hrm.symm)
      have hd2 : m.minFac ≠ 2 := by
        intro h2
        have : 2 ∣ m := h2 ▸ Nat.minFac_dvd m
        exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr this)
      by_cases hd3 : m.minFac = 3
      · left; exact huniq r hrT (hd3 ▸ hdm)
      · exfalso
        apply hnc
        refine ⟨m.minFac, force hT E hmf hd2 hd3 ?_, hdm⟩
        exact (hdm.trans (dvd_prod_of_mem (fun r => r + 1) hrT)).mul_left _
  have hpow : ∀ r ∈ Lv, r ≠ q → r = 31 ∨ r = 127 ∨ ∃ a, r + 1 = 2 ^ a ∧ 9 ≤ a := by
    intro r hr hrq
    have hrT := (mem_filter.mp hr).1
    obtain ⟨hrp, hr3, hrex⟩ := hT' r hrT
    rcases hleaf r hr with h | ⟨a, ha⟩
    · exact absurd h hrq
    · by_cases ha9 : 9 ≤ a
      · exact Or.inr (Or.inr ⟨a, ha, ha9⟩)
      · have hr' : r = 2 ^ a - 1 := by omega
        interval_cases a <;> norm_num at hr' <;> subst hr' <;>
          first
          | omega
          | (simp at hrex; done)
          | (revert hrp; norm_num; done)
  -- leaf sum bound
  set Big := Lv.filter (fun r => r ≠ q ∧ 500 ≤ r)
  have hLsplit : ∑ r ∈ Lv, w r = ∑ r ∈ Big, w r + ∑ r ∈ Lv.filter (fun r => ¬ (r ≠ q ∧ 500 ≤ r)), w r :=
    (sum_filter_add_sum_filter_not Lv _ w).symm
  have hsmall : ∑ r ∈ Lv.filter (fun r => ¬ (r ≠ q ∧ 500 ≤ r)), w r ≤ w q + w 31 + w 127 := by
    have hsub : Lv.filter (fun r => ¬ (r ≠ q ∧ 500 ≤ r)) ⊆ {q, 31, 127} := by
      intro r hr
      obtain ⟨hrL, hnot⟩ := mem_filter.mp hr
      by_cases hrq : r = q
      · simp [hrq]
      · rcases hpow r hrL hrq with h | h | ⟨a, ha, ha9⟩
        · simp [h]
        · simp [h]
        · exfalso; apply hnot; refine ⟨hrq, ?_⟩
          have : 2 ^ 9 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha9
          omega
    have hq31 : q ≠ 31 := by omega
    have hq127 : q ≠ 127 := by omega
    calc _ ≤ ∑ r ∈ ({q, 31, 127} : Finset ℕ), w r := by
          apply sum_le_sum_of_subset_of_nonneg hsub
          intro r hr _
          simp only [mem_insert, mem_singleton] at hr
          rcases hr with rfl | rfl | rfl
          · exact hwpos r hqT
          · show (0 : ℚ) ≤ 1 / ((31 : ℕ) - 1 : ℚ); norm_num
          · show (0 : ℚ) ≤ 1 / ((127 : ℕ) - 1 : ℚ); norm_num
      _ = w q + w 31 + w 127 := by
          rw [sum_insert (by simp [hq31, hq127]), sum_insert (by simp), sum_singleton]; ring
  have hbig : ∑ r ∈ Big, w r ≤ 1 / 128 := by
    have hg : ∀ r ∈ Big, ∃ a, r + 1 = 2 ^ a ∧ 9 ≤ a := by
      intro r hr
      obtain ⟨hrL, hrq, h500⟩ := mem_filter.mp hr
      rcases hpow r hrL hrq with h | h | h
      · omega
      · omega
      · exact h
    choose! g hg' using hg
    have hle : ∀ r ∈ Big, w r ≤ 2 * (1 / ((r : ℚ) + 1)) := by
      intro r hr
      have h500 : (500 : ℚ) ≤ r := by exact_mod_cast (mem_filter.mp hr).2.2
      show 1 / ((r : ℚ) - 1) ≤ 2 * (1 / ((r : ℚ) + 1))
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    calc ∑ r ∈ Big, w r ≤ ∑ r ∈ Big, 2 * (1 / ((r : ℚ) + 1)) := sum_le_sum hle
      _ = 2 * ∑ r ∈ Big, (1 / ((r : ℚ) + 1)) := by rw [mul_sum]
      _ ≤ 2 * (1 / 256) := by
          have := pow_two_recip_sum Big g hg'
          linarith
      _ = 1 / 128 := by norm_num
  have hwq : w q ≤ 1 / 802 := by
    have : (803 : ℚ) ≤ q := by exact_mod_cast hqbig
    show 1 / ((q : ℚ) - 1) ≤ 1 / 802
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hw31 : w 31 = 1 / 30 := by show 1 / ((31 : ℕ) - 1 : ℚ) = 1 / 30; norm_num
  have hw127 : w 127 = 1 / 126 := by show 1 / ((127 : ℕ) - 1 : ℚ) = 1 / 126; norm_num
  have hWb : W ≤ 2 * (1 / 128 + (1 / 802 + 1 / 30 + 1 / 126)) := by
    rw [hw31, hw127] at hsmall
    linarith
  -- sum of 1/r is at most W
  set S := ∑ r ∈ T, (1 : ℚ) / r
  have hSW : S ≤ W := by
    apply sum_le_sum
    intro r hr
    have : (3 : ℚ) < r := by exact_mod_cast (hT r hr).2
    show 1 / (r : ℚ) ≤ 1 / ((r : ℚ) - 1)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  -- abundance identity
  set X := ∏ r ∈ T, (r + 1)
  set Y := ∏ r ∈ T, r
  have hY0 : 0 < Y := prod_pos (fun r hr => (hT r hr).1.pos)
  have h8 : 8 * (2 ^ p + 1) * X = 9 * 2 ^ p * Y := by
    have e : 2 ^ p = 2 ^ (p - 3) * 8 := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, Nat.sub_add_cancel (by omega)]
    calc 8 * (2 ^ p + 1) * X = 8 * ((2 ^ p + 1) * X) := by ring
      _ = 8 * (2 ^ (p - 3) * 9 * Y) := by rw [E]
      _ = 9 * (2 ^ (p - 3) * 8) * Y := by ring
      _ = 9 * 2 ^ p * Y := by rw [← e]
  have hbigp : 224 ≤ 2 ^ p := by
    have : 2 ^ 8 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hXY : 112 * Y ≤ 100 * X := by
    have key : 112 * Y * (8 * (2 ^ p + 1)) ≤ 100 * X * (8 * (2 ^ p + 1)) := by
      have : 100 * X * (8 * (2 ^ p + 1)) = 900 * 2 ^ p * Y := by
        calc 100 * X * (8 * (2 ^ p + 1)) = 100 * (8 * (2 ^ p + 1) * X) := by ring
          _ = 100 * (9 * 2 ^ p * Y) := by rw [h8]
          _ = 900 * 2 ^ p * Y := by ring
      rw [this]
      nlinarith
    exact Nat.le_of_mul_le_mul_right key (by positivity)
  -- product of (1 + 1/r)
  obtain ⟨hP1, hP2⟩ := prod_mul_le T (fun r => (1 : ℚ) / r) (fun r _ => by positivity)
  have hPXY : (∏ r ∈ T, (1 + (1 : ℚ) / r)) * (Y : ℚ) = (X : ℚ) := by
    simp only [X, Y]
    push_cast
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro r hr
    have : (r : ℚ) ≠ 0 := by exact_mod_cast (hT r hr).1.ne_zero
    field_simp
  set P := ∏ r ∈ T, (1 + (1 : ℚ) / r)
  have hYQ : (0 : ℚ) < Y := by exact_mod_cast hY0
  have hXYQ : (112 : ℚ) * Y ≤ 100 * X := by exact_mod_cast hXY
  have hPge : (112 : ℚ) / 100 ≤ P := by
    rw [← hPXY] at hXYQ
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  have hS : S ≤ 2 * (1 / 128 + (1 / 802 + 1 / 30 + 1 / 126)) := hSW.trans hWb
  change P * (1 - S) ≤ 1 at hP2
  nlinarith

end Erdos1052KOne

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro p hp h400 h3 T hT E
  rw [Nat.mul_one, pow_one] at E
  exact Erdos1052KOne.k_one_false p hp h400 h3 T hT E

