import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1

/-! A sieved geometric bound excludes the singleton kernel 65537. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.Erdos1052C19

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.Erdos1052C21

namespace Singleton65537

-- The geometric fiber estimates follow the sibling single-prime reduction.
private theorem primeZ : Nat.Prime 65537 := by norm_num

theorem B_nonneg {q : ℕ} (hq : 1 ≤ q) : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
  have : (1 : ℚ) ≤ q := by exact_mod_cast hq
  exact div_nonneg (by linarith) (by linarith)

theorem zleaf_bound {z : ℕ} (hz : 4 ≤ z) (i : ℕ) (hi : 1 ≤ i) (L : Finset ℕ)
    (hL : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ i ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((z : ℚ) ^ i) / ((z : ℚ) ^ i - 3) := by
  choose! K J hKJ using hL
  have hzi : ∀ j, i ≤ j → 4 ≤ z ^ j := fun j hj => by
    calc 4 ≤ z := hz
      _ = z ^ 1 := (pow_one z).symm
      _ ≤ z ^ j := Nat.pow_le_pow_right (by omega) (by omega)
  rw [← Finset.prod_fiberwise_of_maps_to (g := J) (t := L.image J)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have hfib : ∀ j ∈ L.image J, ∏ q ∈ L.filter (fun q => J q = j),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((z : ℚ) ^ j) / ((z : ℚ) ^ j - 2) := by
    intro j hj
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hj
    have h3 : 3 ≤ z ^ (J q0) := by have := hzi _ (hKJ q0 hq0).2.1; omega
    have h := fiber_bound h3 (L.filter (fun q => J q = J q0)) (fun q hq => by
      obtain ⟨hqL, hJ⟩ := Finset.mem_filter.mp hq
      exact ⟨K q, (hKJ q hqL).1, by rw [← hJ]; exact (hKJ q hqL).2.2⟩)
    push_cast at h
    exact h
  refine (Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun q hq => ?_) hfib).trans ?_
  · obtain ⟨hk, hj, he⟩ := hKJ q (Finset.mem_filter.mp hq).1
    have h1 : 2 ^ 1 ≤ 2 ^ K q := Nat.pow_le_pow_right (by norm_num) hk
    have h2 : 1 ≤ z ^ J q := Nat.one_le_pow _ _ (by omega)
    have h3 := Nat.mul_le_mul h1 h2
    exact B_nonneg (by omega)
  · have hg := geom_bound (z := z) (c := 2) (v := 1) (by omega) (L.image J).card (L.image J) i rfl
      (by have := hzi i le_rfl; omega)
      (fun j hj => by
        obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hj
        exact (hKJ q0 hq0).2.1)
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hg
    norm_num at hg ⊢
    exact hg

set_option maxHeartbeats 1200000 in
private theorem kernelLeaves {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 65537) :
    ∏ x ∈ L.filter (fun x => 65537 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (4295098369 / 4295098366) * ((262148 / 262146) * (16777472 / 16777470)) := by
  classical
  have hform : ∀ x ∈ L.filter (fun x => 65537 ∣ x + 1), ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 65537 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
    have h2 : 2 ∣ x + 1 := by
      obtain ⟨v, hv⟩ := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      exact ⟨v + 1, by omega⟩
    have hx0 := Nat.succ_ne_zero x
    have hodd := Nat.not_dvd_ordCompl Nat.prime_two hx0
    have hu := Nat.eq_prime_pow_of_unique_prime_dvd (p := 65537)
      (Nat.ordCompl_pos 2 hx0).ne' (fun {r} hr hd =>
        hleaf x hxL r hr (fun e => hodd (e ▸ hd)) (hd.trans (Nat.ordCompl_dvd (x+1) 2)))
    obtain ⟨j, he⟩ : ∃ j, x + 1 = 2 ^ (x+1).factorization 2 * 65537 ^ j :=
      ⟨_, by rw [← hu]; exact (Nat.ordProj_mul_ordCompl_eq_self (x+1) 2).symm⟩
    refine ⟨_, _, Nat.prime_two.factorization_pos_of_dvd hx0 h2, ?_, he⟩
    by_contra h
    have hj : j = 0 := by omega
    rw [hj, pow_zero, mul_one] at he
    rw [he] at hxz
    exact (by decide : (65537 : ℕ) ≠ 2)
      ((Nat.prime_dvd_prime_iff_eq primeZ Nat.prime_two).mp (primeZ.dvd_of_dvd_pow hxz))
  have hB0 : ∀ x ∈ L, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x hx).1.one_lt.le
  -- j ≥ 2
  have hA : ∏ x ∈ (L.filter (fun x => 65537 ∣ x + 1)).filter (fun x => 4295098369 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 4295098369 / 4295098366 := by
    have h := zleaf_bound (z := 65537) (by norm_num) 2 (by norm_num)
      ((L.filter (fun x => 65537 ∣ x + 1)).filter (fun x => 4295098369 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, hsq⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj2
        have hj1 : j = 1 := by omega
        subst hj1
        rw [hkj, pow_one, show (4295098369 : ℕ) = 65537 * 65537 by norm_num] at hsq
        have h7 : 65537 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (by norm_num) hsq
        have := (Nat.prime_dvd_prime_iff_eq primeZ Nat.prime_two).mp
          (primeZ.dvd_of_dvd_pow h7)
        omega)
    norm_num at h ⊢
    exact h
  -- j = 1
  have hj1 : ∀ x ∈ (L.filter (fun x => 65537 ∣ x + 1)).filter (fun x => ¬ 4295098369 ∣ x + 1),
      ∃ k, 1 ≤ k ∧ x + 1 = 2 ^ k * 65537 := by
    intro x hx
    obtain ⟨hx1, hsq⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
    refine ⟨k, hk, ?_⟩
    have hj1 : j = 1 := by
      by_contra hne
      apply hsq
      rw [hkj, show (4295098369 : ℕ) = 65537 ^ 2 by norm_num]
      exact Dvd.dvd.mul_left (pow_dvd_pow 65537 (by omega)) _
    rw [hkj, hj1, pow_one]
  have hsmall : ∏ x ∈ ((L.filter (fun x => 65537 ∣ x + 1)).filter (fun x => ¬ 4295098369 ∣ x + 1)).filter
      (fun x => x < 33554943), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 262148 / 262146 := by
    have hsub : ((L.filter (fun x => 65537 ∣ x + 1)).filter (fun x => ¬ 4295098369 ∣ x + 1)).filter
        (fun x => x < 33554943) ⊆ ({262147} : Finset ℕ) := by
      intro x hx
      obtain ⟨hx2, hlt⟩ := Finset.mem_filter.mp hx
      obtain ⟨k, hk, hkx⟩ := hj1 x hx2
      have hxL : x ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).1
      have hxp := (hLp x hxL).1
      have hk9 : k < 9 := by
        by_contra h5
        have : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at this
        omega
      rw [Finset.mem_singleton]
      have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
      rcases hcases with h | h | h | h | h | h | h | h <;> subst k <;> norm_num at hkx
      · have he : x = 131073 := by omega
        exact absurd (he ▸ hxp) (not_prime_of_mul (a := 3) (b := 43691) (by decide) (by decide) (by decide))
      · omega
      · have he : x = 524295 := by omega
        exact absurd (he ▸ hxp) (not_prime_of_mul (a := 3) (b := 174765) (by decide) (by decide) (by decide))
      · have he : x = 1048591 := by omega
        exact absurd (he ▸ hxp) (not_prime_of_mul (a := 19) (b := 55189) (by decide) (by decide) (by decide))
      · have he : x = 2097183 := by omega
        exact absurd (he ▸ hxp) (not_prime_of_mul (a := 3) (b := 699061) (by decide) (by decide) (by decide))
      · have he : x = 4194367 := by omega
        exact absurd (he ▸ hxp) (not_prime_of_mul (a := 53) (b := 79139) (by decide) (by decide) (by decide))
      · have he : x = 8388735 := by omega
        exact absurd (he ▸ hxp) (not_prime_of_mul (a := 3) (b := 2796245) (by decide) (by decide) (by decide))
      · have he : x = 16777471 := by omega
        exact absurd (he ▸ hxp) (not_prime_of_mul (a := 3079) (b := 5449) (by decide) (by decide) (by decide))
    have h := Finset.prod_le_prod_of_subset_of_one_le
      (f := fun x : ℕ => ((x : ℚ) + 1) / ((x : ℚ) - 1)) hsub
      (fun x hx => hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hx).1).1).1) (fun x hx _ => by
        rw [Finset.mem_singleton.mp hx]
        norm_num)
    rw [Finset.prod_singleton] at h
    norm_num at h ⊢
    exact h
  have hlarge : ∏ x ∈ ((L.filter (fun x => 65537 ∣ x + 1)).filter (fun x => ¬ 4295098369 ∣ x + 1)).filter
      (fun x => ¬ x < 33554943), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 16777472 / 16777470 := by
    have h := fiber_bound (u := 16777472) (by norm_num)
      (((L.filter (fun x => 65537 ∣ x + 1)).filter (fun x => ¬ 4295098369 ∣ x + 1)).filter
        (fun x => ¬ x < 33554943)) (fun x hx => by
        obtain ⟨hx2, hge⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, hk, hkx⟩ := hj1 x hx2
        have hk9 : 9 ≤ k := by
          by_contra h5
          have : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
          norm_num at this
          omega
        refine ⟨k - 8, by omega, ?_⟩
        rw [hkx, show (16777472 : ℕ) = 2 ^ 8 * 65537 by norm_num, ← mul_assoc, ← pow_add]
        congr 2
        omega)
    norm_num at h ⊢
    exact h
  have hB' : ∏ x ∈ (L.filter (fun x => 65537 ∣ x + 1)).filter (fun x => ¬ 4295098369 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ (262148 / 262146) * (16777472 / 16777470) := by
    rw [← Finset.prod_filter_mul_prod_filter_not
      ((L.filter (fun x => 65537 ∣ x + 1)).filter (fun x => ¬ 4295098369 ∣ x + 1)) (fun x => x < 33554943)]
    refine mul_le_mul hsmall hlarge (Finset.prod_nonneg fun x hx => ?_) (by norm_num)
    exact hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
  rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun x => 65537 ∣ x + 1))
    (fun x => 4295098369 ∣ x + 1)]
  refine mul_le_mul hA hB' (Finset.prod_nonneg fun x hx => ?_) (by norm_num)
  exact hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1

-- The ancestor path and supplier bounds, with a hypothesis on actual prime leaves.
set_option maxHeartbeats 1000000 in
private theorem masterLeaves {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000))
    (D : ℚ) (hD1 : D < 1)
    (hZ : ∀ L : Finset ℕ, (∀ x ∈ L, x.Prime ∧ x ≠ 2) →
      (∀ x ∈ L, (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1) →
      (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c ∈ N) →
      ∏ x ∈ L, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 1 / (1 - D))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 281474976710657 / 281474976710656 * (β 3 * β 7 * β 31 * β 127) *
      (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (125000 * 5000)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    exact hZ _ (fun q hq => hP q (hLP q (Finset.mem_filter.mp hq).1))
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => hleaf q (Finset.mem_filter.mp hq).1)
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) *
      (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1.1]
    have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1.2.1]
    have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1.2.2.1]
    have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1.2.2.2]
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have h17' : (0 : ℚ) ≤ β 131071 := by linarith
    have h19' : (0 : ℚ) ≤ β 524287 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) *
        (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 281474976710657 / 281474976710656 := by
    have h2 : (2 : ℚ) ^ 48 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have hinv : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 48 := one_div_le_one_div_of_le (by positivity) h2
    have h48 : (2 : ℚ) ^ 48 = 281474976710656 := by norm_num
    rw [h48] at hinv
    linarith
  have hP0 : (0 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := Finset.prod_nonneg fun p _ => by positivity
  have hP_le : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      (1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) *
        (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) :=
    hpath.trans hprodL
  have hstep1 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
      281474976710657 / 281474976710656 * (1 + 1 / (125000 * 5000)) :=
    mul_le_mul hT hKr (div_nonneg (Nat.cast_nonneg _) hKq.le) (by norm_num)
  have hstep2 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      (281474976710657 / 281474976710656 * (1 + 1 / (125000 * 5000))) *
        ((1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) *
          (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) :=
    mul_le_mul hstep1 hP_le hP0 (by norm_num)
  linarith

set_option maxHeartbeats 1000000 in
private theorem contradiction16381 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hN25 : ∀ z ∈ N, 25000 ≤ z)
    (hZ : ∀ L : Finset ℕ, (∀ x ∈ L, x.Prime ∧ x ≠ 2) →
      (∀ x ∈ L, (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1) →
      (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c ∈ N) →
      ∏ x ∈ L, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 1 / (1 - (843 / 100000000 : ℚ)))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h8191 : 8191 ∈ P)
    (h16 : 16381 ∈ P) (h19423 : 19423 ∉ P) (h126 : 126943 ∉ P) (h131 : 131071 ∉ P) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    rcases hs 127 h (by norm_num) with e | e | e | e | e <;> norm_num at e
  have h3967N : 3967 ∉ N := fun h => by have := hN25 3967 h; omega
  have h8191N : 8191 ∉ N := fun h => by have := hN25 8191 h; omega
  have h16N : 16381 ∉ N := fun h => by have := hN25 16381 h; omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 3967 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 3967 h3967 hd (by norm_num)
  have T8191 : ∀ p ∈ P, 8191 ∣ p + 1 → p = 16381 := fun p hp hd =>
    S2 8191 (by norm_num) (by norm_num) h8191N p hp 16381 h16 hd (by decide)
  have gap := gap9_8191 hP hN hK hKK1 E m3 m5 m7 m19 m31 h223 h607 h3967 h8191
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      25000 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨
        r = 3967 ∨ r = 8191 ∨ 13215 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hN25 r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      by_cases e3967 : r = 3967; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e3967)))))))
      by_cases e8191 : r = 8191; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e8191))))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (gap r hrP e3 e5 e7 e19 e31 e223 e607 e3967 e8191)))))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872))) else
      if p = 19 then 20 / 19 * (608 / 607 * (9943874 / 9943872)) else
      if p = 607 then 608 / 607 * (9943874 / 9943872) else
      if p = 7 then 8 / 7 * (224 / 223 * (1769282 / 1769280)) else
      if p = 223 then 224 / 223 * (1769282 / 1769280) else
      if p = 31 then 32 / 31 * (3968 / 3967 * (2031104 / 2031102)) else
      if p = 3967 then 3968 / 3967 * (2031104 / 2031102) else
      if p = 127 then 1 else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) else
      if p = 16381 then 16382 / 16381 * (33548288 / 33548286) else
      if p = 131071 then 1 else
      if p = 524287 then 524288 / 524287 * (1048574 / 1048572) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (9943874 / 9943872)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (9943874 / 9943872) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1769282 / 1769280)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1769282 / 1769280) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3967 * (2031104 / 2031102)) := by rw [hβ]; norm_num
  have b3967 : β 3967 = 3968 / 3967 * (2031104 / 2031102) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (33548288 / 33548286) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 1 := by rw [hβ]; norm_num
  have b524287 : β 524287 = 524288 / 524287 * (1048574 / 1048572) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 3967 →
      c ≠ 127 → c ≠ 8191 → c ≠ 16381 → c ≠ 131071 → c ≠ 524287 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31,
        if_neg e3967, if_neg e127, if_neg e8191, if_neg e16, if_neg e131, if_neg e524]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e3967 : p = 3967; · subst e3967; rw [b3967]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191; · subst e8191; rw [b8191]; norm_num
    by_cases e16 : p = 16381; · subst e16; rw [b16381]; norm_num
    by_cases e131 : p = 131071; · subst e131; exact absurd hp h131
    by_cases e524 : p = 524287; · subst e524; rw [b524287]; norm_num
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine masterLeaves hP hN hK hKr (843 / 100000000) (by norm_num) hZ E
    hm β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 9943873 ≤ p := T607_9943873 (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
        (fun h => h19423 (h ▸ hp))
      rw [b607]
      exact step_ge (c := 607) (t := 9943873) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 1769281 ≤ p := T223_1769281 (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
      rw [b223]
      exact step_ge (c := 223) (t := 1769281) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31; · subst e31; obtain rfl : p = 3967 := T31 p hp hd; rw [b31, b3967]; norm_num
    by_cases e3967 : c = 3967
    · subst e3967
      have hge : 2031103 ≤ p := T3967_2031103 (hP p hp).1 hd
        (S4b 3967 (by norm_num) (by norm_num) h3967N p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
        (fun h => by
          have := gap 7933 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
        (fun h => h126 (h ▸ hp))
      rw [b3967]
      exact step_ge (c := 3967) (t := 2031103) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    by_cases e8191 : c = 8191; · subst e8191; obtain rfl : p = 16381 := T8191 p hp hd; rw [b8191, b16381]; norm_num
    by_cases e16 : c = 16381
    · subst e16
      have hge : 33548287 ≤ p := T16381_33548287 (hP p hp).1 hd
        (S4b 16381 (by norm_num) (by norm_num) h16N p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b16381]
      exact step_ge (c := 16381) (t := 33548287) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e131 : c = 131071; · subst e131; exact absurd hc h131
    by_cases e524 : c = 524287
    · subst e524
      have hge : 1048573 ≤ p := by
        have := two_mul_le (hP 524287 hc).1 (by norm_num) (hP p hp).1 (hP p hp).2 hd
        omega
      rw [b524287]
      exact step_ge (c := 524287) (t := 1048573) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b131071]
  · rw [b524287]; norm_num
  · rw [b3, b7, b31, b127, b8191, b131071, b524287]; norm_num

end Singleton65537

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hchar _ h48 h3 h5 h7 h19 h31 h223 h607 h3967 h8191 h16381 _ hn19 hn126 hn131 hgap
  let S : Finset ℕ := {65537}
  have hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n := by
    intro p
    change p ∈ ({65537} : Finset ℕ) ↔ _
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      have hp : Nat.Prime 65537 := by norm_num
      exact ⟨hp, by decide, (hchar _ hp (by decide)).2 rfl⟩
    · rintro ⟨hp, hp2, hs⟩
      exact (hchar _ hp hp2).1 hs
  have hge : ∀ z ∈ S, 25000 ≤ z := by simp [S]
  have hNb : ∀ z ∈ S, 2100 ≤ z := by simp [S]
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := by
    norm_num [S]
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000) := by
    apply hKr0.trans
    norm_num [S]
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 25000 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, fun hx => absurd (hge q hx) (not_le.mpr hlt)⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m607 := mem 607 (by norm_num) h607 (by norm_num) (by norm_num)
  have m3967 := mem 3967 (by norm_num) h3967 (by norm_num) (by norm_num)
  have m8191 := mem 8191 (by norm_num) h8191 (by norm_num) (by norm_num)
  have m16 := mem 16381 (by norm_num) h16381 (by norm_num) (by norm_num)
  have n19423 : 19423 ∉ P := fun hx => hn19 ((hmem 19423).mp hx).2.2.1
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := fun q hq hlt => by
    obtain ⟨hqp, hq2, hqn, hqS⟩ := (hmem q).mp hq
    have hnsq : ¬ q ^ 2 ∣ n := fun hsq => hqS ((hS q).mpr ⟨hqp, hq2, hsq⟩)
    rcases hgap q hqp hqn hnsq (lt_trans hlt (by norm_num)) with
      e | e | e | e | e | e | e | e | e | e | e
    · exact absurd e hq2
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)

  apply False.elim
  refine Singleton65537.contradiction16381 hP hNS hK hKr hKK1 hNb hge ?_ E h48 T3 T5 hs m3 m5 m7 m19 m31 m223 m607 m3967 m8191 m16 n19423
    (fun hx => hn126 ((hmem _).mp hx).2.2.1) (fun hx => hn131 ((hmem _).mp hx).2.2.1)
  intro L hLp hne hleaf
  have heq : L.filter (fun q => 65537 ∣ q + 1) = L := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    obtain ⟨r, hr, hru⟩ := Nat.exists_prime_and_dvd (hne q hq)
    have huodd := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q)
    have hd := hru.trans (Nat.ordCompl_dvd (q + 1) 2)
    have hrS := hleaf q hq r hr (fun he => huodd (he ▸ hru)) hd
    have hrz : r = 65537 := Finset.mem_singleton.mp hrS
    exact hrz ▸ hd
  have hz := Singleton65537.kernelLeaves hLp (fun q hq r hr hr2 hd =>
    Finset.mem_singleton.mp (hleaf q hq r hr hr2 hd))
  rw [heq] at hz
  exact hz.trans (by norm_num)
