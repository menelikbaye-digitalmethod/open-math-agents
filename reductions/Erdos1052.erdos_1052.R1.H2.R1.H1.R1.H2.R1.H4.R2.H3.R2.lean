import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2

/-!
Reduce the five-small-core H3 to uniform bounds for the even-branch nonseed
count and for nonseed component charge below the repeated-component cutoff.
The original family restrictions are preserved in both hypotheses.

Credits: @adammcarter's registered target and product identity (PR #13718);
@krezojh's forest idea (desk note #206895); @Rexarrior's odd bound (PR #43426,
head502cf428f6948abf4780cfdb9404c7a062a5d9da), with credits below to
@aroth01 (#33850) and @DPS0340 (#40482). The bounded-total-support theorem used by the supplied helpers is due to
@justusklocke-cloud (PR #19978). Goto (2007) established a stronger explicit
fixed-total-support bound; no claim to that result is made here.
@AtTheGallows independently treats the even 7/31 branches in PR #44492.
-/

open scoped BigOperators

/-
Odd two-adic valuation with a single repeated odd prime.

Credit: @Rexarrior
Graham weight and kernel machinery by @adammcarter. Leaf estimates, table
comparison and the z = 7 case adapted from @aroth01's reduction, PR 33850.
The sharp 7 weight and four small-prime estimates are from @DPS0340,
PR 40482. Its comparison for e >= 4 already works at e = 2 for odd a.
-/
namespace OMA.Odd1052

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one kernel_balance_one
  master_gen mersenne_bound zleaf_bound fiber_bound two_pow_of_no_odd_prime
  two_pow_mul_pow_of_odd_primes_eq one_add_le_B B_anti B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem kk_le {z e a b : ℕ} (ha : 1 ≤ a) (hz : a ≤ z) (he : b ≤ e) :
    (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) ≤ ((1 + a ^ b : ℕ) : ℚ) / ((a ^ b : ℕ) : ℚ) := by
  have hab : a ^ b ≤ z ^ e :=
    (Nat.pow_le_pow_left hz b).trans (Nat.pow_le_pow_right (by omega) he)
  have ha0 : 0 < a ^ b := pow_pos (by omega) b
  have hab' : ((a ^ b : ℕ) : ℚ) ≤ ((z ^ e : ℕ) : ℚ) := by exact_mod_cast hab
  have ha0' : (0 : ℚ) < ((a ^ b : ℕ) : ℚ) := by exact_mod_cast ha0
  rw [div_le_div_iff₀ (lt_of_lt_of_le ha0' hab') ha0', Nat.cast_add, Nat.cast_add, Nat.cast_one]
  linarith

theorem zleaves_generic {z : ℕ} (hz : z.Prime) (hz5 : 5 ≤ z) {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) :
    ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)) * ((z : ℚ) / ((z : ℚ) - 2)) := by
  classical
  have hzpow : ∀ k : ℕ, ¬ z ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  have hform : ∀ x ∈ L.filter (fun x => z ∣ x + 1),
      ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * z ^ j := by
    intro x hx
    obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := z) (by omega)
      (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (z ^ j) := Odd.pow (hz.odd_of_ne_two (by omega))
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩
      rcases hzo with ⟨v, hv⟩
      omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [pow_zero, mul_one] at hkj
      rw [hkj] at hxz
      exact hzpow k hxz
  have hB0 : ∀ x ∈ L, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x hx).1.one_lt.le
  have hA : ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => z ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ (z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3) :=
    zleaf_bound (z := z) (by omega) 2 (by norm_num) _ (fun x hx => by
      obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
      obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
      refine ⟨k, j, hk, ?_, hkj⟩
      by_contra hj2
      have hj1 : j = 1 := by omega
      subst hj1
      rw [hkj, pow_one, pow_two] at hzz
      exact hzpow k (Nat.dvd_of_mul_dvd_mul_right hz.pos hzz))
  have hB' : ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => ¬ z ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ (z : ℚ) / ((z : ℚ) - 2) :=
    fiber_bound (u := z) (by omega) _ (fun x hx => by
      obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
      obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
      refine ⟨k, hk, ?_⟩
      have hj1 : j = 1 := by
        by_contra hne
        apply hzz
        rw [hkj]
        exact Dvd.dvd.mul_left (pow_dvd_pow z (by omega)) _
      rw [hkj, hj1, pow_one])
  rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun x => z ∣ x + 1))
    (fun x => z ^ 2 ∣ x + 1)]
  refine mul_le_mul hA hB' (Finset.prod_nonneg fun x hx => ?_) ?_
  · exact hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  · have h5 : (5 : ℚ) ≤ z := by exact_mod_cast hz5
    exact div_nonneg (by positivity) (by nlinarith)

theorem far_step {c N p : ℕ} {wp bc : ℚ} (hN : 2 ≤ N) (hNp : N ≤ p)
    (hwp : wp ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hw : (1 + 1 / (c : ℚ)) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ≤ bc) :
    (1 + 1 / (c : ℚ)) * wp ≤ bc :=
  (mul_le_mul_of_nonneg_left (hwp.trans (B_anti hN hNp)) (by positivity)).trans hw

theorem table_close {m a0 : ℕ} {KK C Z KKb Zb : ℚ} (hm : a0 ≤ m)
    (hmain : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * KK * (C * Z))
    (hKK0 : 0 ≤ KK) (hKK : KK ≤ KKb) (hC : 0 ≤ C) (hZ0 : 0 ≤ Z) (hZ : Z ≤ Zb)
    (hnum : (1 + 1 / (2 : ℚ) ^ a0) * KKb * (C * Zb) < 2) : False := by
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ a0 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * KK * (C * Z) ≤ (1 + 1 / (2 : ℚ) ^ a0) * KKb * (C * Zb) := by
    apply mul_le_mul _ (mul_le_mul_of_nonneg_left hZ hC) (mul_nonneg hC hZ0) _
    · exact mul_le_mul (by linarith) hKK hKK0 (by positivity)
    · exact mul_nonneg (by positivity) (hKK0.trans hKK)
  linarith

theorem table_finish {m e z a0 Z0 e0 : ℕ} {P : Finset ℕ} {C : ℚ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime) (hZ5 : 5 ≤ Z0) (hzZ : Z0 ≤ z) (hm : a0 ≤ m) (he : e0 ≤ e) (hC : 0 ≤ C)
    (hex : ∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
        (C * ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1))))
    (hnum : (1 + 1 / (2 : ℚ) ^ a0) * (((1 + Z0 ^ e0 : ℕ) : ℚ) / ((Z0 ^ e0 : ℕ) : ℚ)) *
      (C * (((Z0 : ℚ) ^ 2 / ((Z0 : ℚ) ^ 2 - 3)) * ((Z0 : ℚ) / ((Z0 : ℚ) - 2)))) < 2) : False := by
  obtain ⟨L, hLP, hleaf, hmain⟩ := hex
  have hZ := zleaves_generic hz (by omega) (fun x hx => hP x (hLP hx)) hleaf
  have h5 : (5 : ℚ) ≤ (Z0 : ℚ) := by exact_mod_cast hZ5
  have hzq : (Z0 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hzZ
  have h1 : (z : ℚ) / ((z : ℚ) - 2) ≤ (Z0 : ℚ) / ((Z0 : ℚ) - 2) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h2 : (z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3) ≤ (Z0 : ℚ) ^ 2 / ((Z0 : ℚ) ^ 2 - 3) := by
    rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith
  have h10 : (0 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - 2) := div_nonneg (by linarith) (by linarith)
  have h20 : (0 : ℚ) ≤ (Z0 : ℚ) ^ 2 / ((Z0 : ℚ) ^ 2 - 3) := div_nonneg (by positivity) (by nlinarith)
  exact table_close hm hmain (by positivity) (kk_le (by omega) hzZ he) hC
    (Finset.prod_nonneg fun x hx =>
      B_nonneg (hP x (hLP (Finset.mem_filter.mp hx).1)).1.one_lt.le)
    (hZ.trans (mul_le_mul h2 h1 h10 h20)) hnum

theorem zleaves_skip {z s : ℕ} (hz : z.Prime) (hz5 : 5 ≤ z)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ s → ¬ (2 ^ k * z - 1).Prime) {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) :
    ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)) *
        (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2)) := by
  classical
  have hzpow : ∀ k : ℕ, ¬ z ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  have hform : ∀ x ∈ L.filter (fun x => z ∣ x + 1),
      ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * z ^ j := by
    intro x hx
    obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := z) (by omega)
      (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (z ^ j) := Odd.pow (hz.odd_of_ne_two (by omega))
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩
      rcases hzo with ⟨v, hv⟩
      omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [pow_zero, mul_one] at hkj
      rw [hkj] at hxz
      exact hzpow k hxz
  have hB0 : ∀ x ∈ L, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x hx).1.one_lt.le
  have hA : ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => z ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ (z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3) :=
    zleaf_bound (z := z) (by omega) 2 (by norm_num) _ (fun x hx => by
      obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
      obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
      refine ⟨k, j, hk, ?_, hkj⟩
      by_contra hj2
      have hj1 : j = 1 := by omega
      subst hj1
      rw [hkj, pow_one, pow_two] at hzz
      exact hzpow k (Nat.dvd_of_mul_dvd_mul_right hz.pos hzz))
  have hB' : ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => ¬ z ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        ((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2) :=
    fiber_bound (u := 2 ^ s * z)
      (le_trans (by omega : 3 ≤ z) (Nat.le_mul_of_pos_left z (pow_pos (by norm_num) s))) _
      (fun x hx => by
        obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
        have hj1 : j = 1 := by
          by_contra hne
          apply hzz
          rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow z (by omega)) _
        rw [hj1, pow_one] at hkj
        have hxL : x ∈ L := (Finset.mem_filter.mp hx1).1
        have hks : s < k := by
          by_contra hle
          have hx' : x = 2 ^ k * z - 1 := by omega
          exact hs k hk (by omega) (hx' ▸ (hLp x hxL).1)
        refine ⟨k - s, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]
        congr 2
        omega)
  rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun x => z ∣ x + 1))
    (fun x => z ^ 2 ∣ x + 1)]
  refine mul_le_mul hA hB' (Finset.prod_nonneg fun x hx => ?_) ?_
  · exact hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  · have h5 : (5 : ℚ) ≤ z := by exact_mod_cast hz5
    exact div_nonneg (by positivity) (by nlinarith)

theorem seven_leaves {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 7) :
    ∏ x ∈ L.filter (fun x => 7 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (49 / 46) * ((14 / 12) * (112 / 110)) := by
  classical
  have hform : ∀ x ∈ L.filter (fun x => 7 ∣ x + 1), ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 7 ^ j := by
    intro x hx
    obtain ⟨hxL, hx7⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 7) (by omega)
      (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have h7 : Odd (7 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at h7
      rcases hodd with ⟨u, hu⟩
      rcases h7 with ⟨v, hv⟩
      omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [pow_zero, mul_one] at hkj
      rw [hkj] at hx7
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 7) Nat.prime_two).mp
        ((by norm_num : Nat.Prime 7).dvd_of_dvd_pow hx7)
      omega
  have hB0 : ∀ x ∈ L, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x hx).1.one_lt.le

  have hA : ∏ x ∈ (L.filter (fun x => 7 ∣ x + 1)).filter (fun x => 49 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 49 / 46 := by
    have h := zleaf_bound (z := 7) (by norm_num) 2 (by norm_num)
      ((L.filter (fun x => 7 ∣ x + 1)).filter (fun x => 49 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h49⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj2
        have hj1 : j = 1 := by omega
        subst hj1
        rw [hkj, pow_one, show (49 : ℕ) = 7 * 7 by norm_num] at h49
        have h7 : 7 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (by norm_num) h49
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 7) Nat.prime_two).mp
          ((by norm_num : Nat.Prime 7).dvd_of_dvd_pow h7)
        omega)
    norm_num at h ⊢
    exact h

  have hj1 : ∀ x ∈ (L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ 49 ∣ x + 1),
      ∃ k, 1 ≤ k ∧ x + 1 = 2 ^ k * 7 := by
    intro x hx
    obtain ⟨hx1, h49⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
    refine ⟨k, hk, ?_⟩
    have hj1 : j = 1 := by
      by_contra hne
      apply h49
      rw [hkj, show (49 : ℕ) = 7 ^ 2 by norm_num]
      exact Dvd.dvd.mul_left (pow_dvd_pow 7 (by omega)) _
    rw [hkj, hj1, pow_one]
  have hsmall : ∏ x ∈ ((L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ 49 ∣ x + 1)).filter
      (fun x => x < 223), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 14 / 12 := by
    have hsub : ((L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ 49 ∣ x + 1)).filter
        (fun x => x < 223) ⊆ ({13} : Finset ℕ) := by
      intro x hx
      obtain ⟨hx2, hlt⟩ := Finset.mem_filter.mp hx
      obtain ⟨k, hk, hkx⟩ := hj1 x hx2
      have hxL : x ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).1
      have hxp := (hLp x hxL).1
      have hk5 : k < 5 := by
        by_contra h5
        have : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at this
        omega
      rw [Finset.mem_singleton]
      interval_cases k <;> norm_num at hkx <;>
        first
        | omega
        | (have hx' : x = 27 := by omega
           subst hx'; exact absurd hxp (by norm_num))
        | (have hx' : x = 55 := by omega
           subst hx'; exact absurd hxp (by norm_num))
        | (have hx' : x = 111 := by omega
           subst hx'; exact absurd hxp (by norm_num))
    have h := Finset.prod_le_prod_of_subset_of_one_le
      (f := fun x : ℕ => ((x : ℚ) + 1) / ((x : ℚ) - 1)) hsub
      (fun x hx => hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hx).1).1).1) (fun x hx _ => by
        rw [Finset.mem_singleton.mp hx]
        norm_num)
    rw [Finset.prod_singleton] at h
    norm_num at h ⊢
    exact h
  have hlarge : ∏ x ∈ ((L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ 49 ∣ x + 1)).filter
      (fun x => ¬ x < 223), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 112 / 110 := by
    have h := fiber_bound (u := 112) (by norm_num)
      (((L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ 49 ∣ x + 1)).filter
        (fun x => ¬ x < 223)) (fun x hx => by
        obtain ⟨hx2, hge⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, hk, hkx⟩ := hj1 x hx2
        have hk5 : 5 ≤ k := by
          by_contra h5
          have : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
          norm_num at this
          omega
        refine ⟨k - 4, by omega, ?_⟩
        rw [hkx, show (112 : ℕ) = 2 ^ 4 * 7 by norm_num, ← mul_assoc, ← pow_add]
        congr 2
        omega)
    norm_num at h ⊢
    exact h
  have hB' : ∏ x ∈ (L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ 49 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ (14 / 12) * (112 / 110) := by
    rw [← Finset.prod_filter_mul_prod_filter_not
      ((L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ 49 ∣ x + 1)) (fun x => x < 223)]
    refine mul_le_mul hsmall hlarge (Finset.prod_nonneg fun x hx => ?_) (by norm_num)
    exact hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
  rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun x => 7 ∣ x + 1))
    (fun x => 49 ∣ x + 1)]
  refine mul_le_mul hA hB' (Finset.prod_nonneg fun x hx => ?_) (by norm_num)
  exact hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1

theorem nx13_103 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1) : 103 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 8 := by omega
  obtain rfl : p = 13 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem fiber_split {u0 k0 q0 : ℕ} (hu : 3 ≤ u0) (hq0 : 2 ≤ q0) (S : Finset ℕ)
    (hS : ∀ x ∈ S, ∃ k, 1 ≤ k ∧ x + 1 = 2 ^ k * u0)
    (hsmall : ∀ x ∈ S, ∀ k, 1 ≤ k → k ≤ k0 → x + 1 = 2 ^ k * u0 → x = q0) :
    ∏ x ∈ S, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (((q0 : ℚ) + 1) / ((q0 : ℚ) - 1)) *
        (((2 ^ k0 * u0 : ℕ) : ℚ) / (((2 ^ k0 * u0 : ℕ) : ℚ) - 2)) := by
  classical
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => by
    obtain ⟨k, hk, hkx⟩ := hS x hx
    have h2 : 2 ^ 1 * u0 ≤ 2 ^ k * u0 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk)
    exact B_nonneg (by omega)
  have h1 : ∏ x ∈ S.filter (fun x => x = q0), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1) := by
    have hsub : S.filter (fun x => x = q0) ⊆ ({q0} : Finset ℕ) := fun x hx => by
      rw [Finset.mem_singleton]
      exact (Finset.mem_filter.mp hx).2
    have h := Finset.prod_le_prod_of_subset_of_one_le
      (f := fun x : ℕ => ((x : ℚ) + 1) / ((x : ℚ) - 1)) hsub
      (fun x hx => hB0 x (Finset.mem_filter.mp hx).1) (fun x hx _ => by
        rw [Finset.mem_singleton.mp hx]
        show (1 : ℚ) ≤ ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1)
        have h2 : (2 : ℚ) ≤ q0 := by exact_mod_cast hq0
        rw [le_div_iff₀ (by linarith)]
        linarith)
    rwa [Finset.prod_singleton] at h
  have h2 : ∏ x ∈ S.filter (fun x => ¬ x = q0), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((2 ^ k0 * u0 : ℕ) : ℚ) / (((2 ^ k0 * u0 : ℕ) : ℚ) - 2) :=
    fiber_bound (u := 2 ^ k0 * u0)
      (le_trans hu (Nat.le_mul_of_pos_left u0 (pow_pos (by norm_num) k0))) _ (fun x hx => by
        obtain ⟨hxS, hne⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, hk, hkx⟩ := hS x hxS
        have hk0 : k0 < k := by
          by_contra hle
          exact hne (hsmall x hxS k hk (by omega) hkx)
        refine ⟨k - k0, by omega, ?_⟩
        rw [hkx, ← mul_assoc, ← pow_add]
        congr 2
        omega)
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => x = q0)]
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (B_nonneg (by omega))

theorem zleaves_one {z s q0 : ℕ} (hz : z.Prime) (hz5 : 5 ≤ z) (hq0 : 2 ≤ q0)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 = q0) {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) :
    ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)) *
        ((((q0 : ℚ) + 1) / ((q0 : ℚ) - 1)) *
          (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2))) := by
  classical
  have hzpow : ∀ k : ℕ, ¬ z ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  have hform : ∀ x ∈ L.filter (fun x => z ∣ x + 1),
      ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * z ^ j := by
    intro x hx
    obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := z) (by omega)
      (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (z ^ j) := Odd.pow (hz.odd_of_ne_two (by omega))
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩
      rcases hzo with ⟨v, hv⟩
      omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [pow_zero, mul_one] at hkj
      rw [hkj] at hxz
      exact hzpow k hxz
  have hB0 : ∀ x ∈ L, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x hx).1.one_lt.le
  have hA : ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => z ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ (z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3) :=
    zleaf_bound (z := z) (by omega) 2 (by norm_num) _ (fun x hx => by
      obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
      obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
      refine ⟨k, j, hk, ?_, hkj⟩
      by_contra hj2
      have hj1 : j = 1 := by omega
      subst hj1
      rw [hkj, pow_one, pow_two] at hzz
      exact hzpow k (Nat.dvd_of_mul_dvd_mul_right hz.pos hzz))
  have hj1 : ∀ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => ¬ z ^ 2 ∣ x + 1),
      ∃ k, 1 ≤ k ∧ x + 1 = 2 ^ k * z := by
    intro x hx
    obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
    refine ⟨k, hk, ?_⟩
    have hj1 : j = 1 := by
      by_contra hne
      apply hzz
      rw [hkj]
      exact Dvd.dvd.mul_left (pow_dvd_pow z (by omega)) _
    rw [hkj, hj1, pow_one]
  have hB' : ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => ¬ z ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        (((q0 : ℚ) + 1) / ((q0 : ℚ) - 1)) *
          (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2)) :=
    fiber_split (u0 := z) (k0 := s) (q0 := q0) (by omega) hq0 _ hj1 (fun x hx k hk hks hkx => by
      have hxL : x ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      have hx' : x = 2 ^ k * z - 1 := by omega
      rw [hx']
      exact hs k hk hks (hx' ▸ (hLp x hxL).1))
  rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun x => z ∣ x + 1))
    (fun x => z ^ 2 ∣ x + 1)]
  refine mul_le_mul hA hB' (Finset.prod_nonneg fun x hx => ?_) ?_
  · exact hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  · have h5 : (5 : ℚ) ≤ z := by exact_mod_cast hz5
    exact div_nonneg (by positivity) (by nlinarith)

theorem odd_master_b {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hz5 : 5 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hmo : m % 2 = 1) (b7 b31 : ℚ)
    (h7 : 1 ≤ b7 ∧ (7 ∈ P → 8 / 7 ≤ b7 ∧ b7 ≤ 4 / 3 ∧ (b7 ≠ 4 / 3 → ∀ p ∈ P, ¬ 7 ∣ p + 1)))
    (h31 : 1 ≤ b31 ∧
      (31 ∈ P → 32 / 31 ≤ b31 ∧ b31 ≤ 16 / 15 ∧ (b31 ≠ 16 / 15 → ∀ p ∈ P, ¬ 31 ∣ p + 1))) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
        ((4 / 3 * b7 * b31 * (64 / 63) * (2048 / 2047)) *
          ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, -, -, F4, -, -, -, -⟩ := facts hP hK E
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    omega
  have hno3 : ∀ p ∈ P, ¬ 3 ∣ p + 1 :=
    F4 3 Nat.prime_three (by norm_num) h3z (three_dvd_two_pow_add_one hmo)
  obtain ⟨β, hβ3, hβ7, hβ31, hβ⟩ : ∃ β : ℕ → ℚ, β 3 = 4 / 3 ∧ β 7 = b7 ∧ β 31 = b31 ∧
      ∀ x : ℕ, x ≠ 3 → x ≠ 7 → x ≠ 31 → β x = ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
    ⟨fun x => if x = 3 then 4 / 3 else if x = 7 then b7 else if x = 31 then b31
      else ((x : ℚ) + 1) / ((x : ℚ) - 1), by simp, by simp, by simp,
      fun x h1 h2 h3 => by simp [h1, h2, h3]⟩
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3
      rw [hβ3]
      norm_num
    by_cases e7 : p = 7
    · subst e7
      obtain ⟨hlo, hhi, -⟩ := h7.2 hp
      rw [hβ7]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e31 : p = 31
    · subst e31
      obtain ⟨hlo, hhi, -⟩ := h31.2 hp
      rw [hβ31]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    rw [hβ p e3 e7 e31]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hsp : ∀ c : ℕ, β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → c = 3 ∨ c = 7 ∨ c = 31 := by
    intro c hc
    by_contra hcon
    push Not at hcon
    exact hc (hβ c hcon.1 hcon.2.1 hcon.2.2)
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    rcases hsp c hne with rfl | rfl | rfl
    · exact absurd hd (hno3 p hp)
    · have hne' : b7 ≠ 4 / 3 := by
        intro hb
        apply hne
        rw [hβ7, hb]
        norm_num
      exact absurd hd ((h7.2 hc).2.2 hne' p hp)
    · have hne' : b31 ≠ 16 / 15 := by
        intro hb
        apply hne
        rw [hβ31, hb]
        norm_num
      exact absurd hd ((h31.2 hc).2.2 hne' p hp)
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  refine ⟨L, hLP, hleaf, ?_⟩
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hBq : ∀ x ∈ L, β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hBd x (hLP hx)).2
  have hd127 := hβ 127 (by norm_num) (by norm_num) (by norm_num)
  have e127 : (((127 : ℕ) : ℚ) + 1) / (((127 : ℕ) : ℚ) - 1) = 64 / 63 := by norm_num
  rw [e127] at hd127
  have hM : ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    apply mersenne_bound
    · intro x hx
      exact (hP x (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxz (hleaf x hxL c hc h2 hd ▸ hd))
    · intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      exact ⟨hpos x hxL, hBq x hxL⟩
    · rw [hβ3, hβ7, hβ31, hd127]
      exact ⟨by norm_num, h7.1, h31.1, by norm_num⟩
  rw [hβ3, hβ7, hβ31, hd127] at hM
  have hZ : ∏ x ∈ L.filter (fun x => z ∣ x + 1), β x ≤
      ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => hBq x (Finset.mem_filter.mp hx).1)
  have hX : ∏ x ∈ L, β x ≤ (4 / 3 * b7 * b31 * (64 / 63) * (2048 / 2047)) *
      ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (by
        have := h7.1
        have := h31.1
        positivity)
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

theorem odd_seven {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 7 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 7 ^ e * ∏ p ∈ P, p)
    (hzP : 7 ∉ P) (hmo : m % 2 = 1) (hm : 5 ≤ m) (he : 2 ≤ e) : False := by
  have hz : Nat.Prime 7 := by norm_num
  obtain ⟨L, hLP, hleaf, hmain⟩ := odd_master_b hP hz (by norm_num) E hmo 1 (16 / 15)
    ⟨le_refl _, fun h => absurd h hzP⟩
    ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, fun h => absurd rfl h⟩⟩
  have hZ := seven_leaves (fun x hx => hP x (hLP hx)) hleaf
  refine table_close hm hmain (by positivity)
    (kk_le (a := 7) (b := 2) (by norm_num) (le_refl _) he) (by norm_num)
    (Finset.prod_nonneg fun x hx =>
      B_nonneg (hP x (hLP (Finset.mem_filter.mp hx).1)).1.one_lt.le) hZ ?_
  norm_num

theorem nx7_small {z p : ℕ} (hz : 11 ≤ z) (hp : p.Prime) (hd : 7 ∣ p + 1) (hsq : ¬ 7 * 7 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 7 ≤ c') :
    p = 13 ∨ 181 ≤ p := by
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h5z : (5 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk26 : k < 26 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) h3z (by decide); omega)
    | (have := hl 5 (by norm_num) (by norm_num) h5z (by decide); omega)

theorem b3_b7_master {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hz11 : 11 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (b3 : ℚ) (hb3lo : 4 / 3 ≤ b3) (hb3hi : b3 ≤ 2)
    (hb3 : ∀ p ∈ P, 3 ∣ p + 1 → (4 / 3 : ℚ) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ b3) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
        ((b3 * (64 / 51) * (16 / 15) * (64 / 63) * (2048 / 2047)) *
          ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have h7z : (7 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  obtain ⟨β, hβ3, hβ7, hβ13, hβ⟩ : ∃ β : ℕ → ℚ, β 3 = b3 ∧ β 7 = 64 / 51 ∧
      β 13 = 14 / 13 * (104 / 102) ∧
      ∀ x : ℕ, x ≠ 3 → x ≠ 7 → x ≠ 13 → β x = ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
    ⟨fun x => if x = 3 then b3 else if x = 7 then 64 / 51 else if x = 13 then 14 / 13 * (104 / 102)
      else ((x : ℚ) + 1) / ((x : ℚ) - 1), by simp, by simp, by simp,
      fun x h1 h2 h3 => by simp [h1, h2, h3]⟩
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3
      rw [hβ3]
      exact ⟨by norm_num; exact hb3lo, by norm_num; exact hb3hi⟩
    by_cases e7 : p = 7
    · subst e7
      rw [hβ7]
      norm_num
    by_cases e13 : p = 13
    · subst e13
      rw [hβ13]
      norm_num
    rw [hβ p e3 e7 e13]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hsp : ∀ c : ℕ, β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → c = 3 ∨ c = 7 ∨ c = 13 := by
    intro c hc
    by_contra hcon
    push Not at hcon
    exact hc (hβ c hcon.1 hcon.2.1 hcon.2.2)
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl _
    have hpp := (hP p hp).1
    have hwp := (hBd p hp).2
    rcases hsp c ‹_› with rfl | rfl | rfl
    · rw [hβ3]
      have hmul : (1 + 1 / ((3 : ℕ) : ℚ)) * β p ≤ (4 / 3 : ℚ) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) := by
        rw [show (1 + 1 / ((3 : ℕ) : ℚ)) = 4 / 3 by norm_num]
        exact mul_le_mul_of_nonneg_left hwp (by norm_num)
      exact hmul.trans (hb3 p hp hd)
    · rw [hβ7]
      rcases nx7_small hz11 hpp hd (F6 7 (by norm_num) (by norm_num) h7z p hp) hl with rfl | hfar
      · rw [hβ13]
        norm_num
      · exact far_step (c := 7) (N := 181) (by norm_num) hfar hwp (by norm_num)
    · rw [hβ13]
      exact far_step (c := 13) (N := 103) (by norm_num) (nx13_103 hpp hd) hwp (by norm_num)
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  refine ⟨L, hLP, hleaf, ?_⟩
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hBq : ∀ x ∈ L, β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hBd x (hLP hx)).2
  have hd31 := hβ 31 (by norm_num) (by norm_num) (by norm_num)
  have e31 : (((31 : ℕ) : ℚ) + 1) / (((31 : ℕ) : ℚ) - 1) = 16 / 15 := by norm_num
  rw [e31] at hd31
  have hd127 := hβ 127 (by norm_num) (by norm_num) (by norm_num)
  have e127 : (((127 : ℕ) : ℚ) + 1) / (((127 : ℕ) : ℚ) - 1) = 64 / 63 := by norm_num
  rw [e127] at hd127
  have hM : ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    apply mersenne_bound
    · intro x hx
      exact (hP x (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxz (hleaf x hxL c hc h2 hd ▸ hd))
    · intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      exact ⟨hpos x hxL, hBq x hxL⟩
    · rw [hβ3, hβ7, hd31, hd127]
      exact ⟨by linarith, by norm_num, by norm_num, by norm_num⟩
  rw [hβ3, hβ7, hd31, hd127] at hM
  have hZ : ∏ x ∈ L.filter (fun x => z ∣ x + 1), β x ≤
      ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => hBq x (Finset.mem_filter.mp hx).1)
  have hX : ∏ x ∈ L, β x ≤ (b3 * (64 / 51) * (16 / 15) * (64 / 63) * (2048 / 2047)) *
      ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (by
        have : (0 : ℚ) ≤ b3 := by linarith
        positivity)
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

theorem b3_b7_close {m e z a0 : ℕ} {P : Finset ℕ} {b3 Zb : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (hz11 : 11 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : a0 ≤ m) (he2 : 2 ≤ e)
    (hb3lo : 4 / 3 ≤ b3) (hb3hi : b3 ≤ 2)
    (hb3 : ∀ p ∈ P, 3 ∣ p + 1 → (4 / 3 : ℚ) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ b3)
    (hZ : ∀ L : Finset ℕ, (∀ x ∈ L, x.Prime ∧ x ≠ 2) →
      (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) →
      ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ Zb)
    (hnum : (1 + 1 / (2 : ℚ) ^ a0) * (((1 + z ^ 2 : ℕ) : ℚ) / ((z ^ 2 : ℕ) : ℚ)) *
      ((b3 * (64 / 51) * (16 / 15) * (64 / 63) * (2048 / 2047)) * Zb) < 2) : False := by
  obtain ⟨L, hLP, hleaf, hmain⟩ := b3_b7_master hP hz hz11 E b3 hb3lo hb3hi hb3
  exact table_close hm hmain (by positivity) (kk_le (by omega) (le_refl z) he2)
    (by have : (0 : ℚ) ≤ b3 := (by linarith); positivity)
    (Finset.prod_nonneg fun x hx =>
      B_nonneg (hP x (hLP (Finset.mem_filter.mp hx).1)).1.one_lt.le)
    (hZ L (fun x hx => hP x (hLP hx)) hleaf) hnum

theorem zleaves_11 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 11) :
    ∏ x ∈ L.filter (fun x => 11 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((11 : ℚ) ^ 2 / ((11 : ℚ) ^ 2 - 3)) *
        ((((43 : ℚ) + 1) / ((43 : ℚ) - 1)) *
          (((2 ^ 5 * 11 : ℕ) : ℚ) / (((2 ^ 5 * 11 : ℕ) : ℚ) - 2))) :=
  zleaves_one (z := 11) (s := 5) (q0 := 43) (by norm_num) (by norm_num) (by norm_num)
    (fun k h1 h2 hp => by
      by_cases hk : k = 2
      · subst hk; norm_num
      · exfalso; interval_cases k <;> first | omega | (norm_num at hp)) hLp hleaf

theorem zleaves_13 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 13) :
    ∏ x ∈ L.filter (fun x => 13 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((13 : ℚ) ^ 2 / ((13 : ℚ) ^ 2 - 3)) *
        (((2 ^ 2 * 13 : ℕ) : ℚ) / (((2 ^ 2 * 13 : ℕ) : ℚ) - 2)) :=
  zleaves_skip (z := 13) (s := 2) (by norm_num) (by norm_num)
    (fun k h1 h2 => by interval_cases k <;> norm_num) hLp hleaf

theorem zleaves_17 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 17) :
    ∏ x ∈ L.filter (fun x => 17 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((17 : ℚ) ^ 2 / ((17 : ℚ) ^ 2 - 3)) *
        (((2 ^ 1 * 17 : ℕ) : ℚ) / (((2 ^ 1 * 17 : ℕ) : ℚ) - 2)) :=
  zleaves_skip (z := 17) (s := 1) (by norm_num) (by norm_num)
    (fun k h1 h2 => by obtain rfl : k = 1 := (by omega); norm_num) hLp hleaf

theorem zleaves_19 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 19) :
    ∏ x ∈ L.filter (fun x => 19 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((19 : ℚ) ^ 2 / ((19 : ℚ) ^ 2 - 3)) *
        ((((37 : ℚ) + 1) / ((37 : ℚ) - 1)) *
          (((2 ^ 2 * 19 : ℕ) : ℚ) / (((2 ^ 2 * 19 : ℕ) : ℚ) - 2))) :=
  zleaves_one (z := 19) (s := 2) (q0 := 37) (by norm_num) (by norm_num) (by norm_num)
    (fun k h1 h2 hp => by
      by_cases hk : k = 1
      · subst hk; norm_num
      · exfalso; interval_cases k <;> first | omega | (norm_num at hp)) hLp hleaf

theorem odd_bound {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz7 : 7 ≤ z)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (ho : Odd (padicValNat 2 n)) :
    padicValNat 2 n ≤ 7 := by
  classical
  by_contra hgt
  have c := Nat.odd_iff.mp ho
  have hm : 9 ≤ padicValNat 2 n := by omega
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hz2 : z ≠ 2 := ((hS z).mpr rfl).2.1
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS z).mpr rfl).2.2
  by_cases seven : z = 7
  · subst z
    exact odd_seven hP E (by simp) c (by omega) he2
  have hz11 : 11 ≤ z := by
    by_contra hh
    interval_cases z <;> contradiction
  have hK : ∀ q : ℕ, q.Prime → q ∣ z ^ n.factorization z → q ∈ ({z} : Finset ℕ) := fun q hq hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨-, -, -, F4, -, -, -, -⟩ := facts hP hK E
  have no3 := F4 3 Nat.prime_three (by norm_num) (by simp; omega) (three_dvd_two_pow_add_one c)
  by_cases big : 29 ≤ z
  · exact table_finish hP hz (by norm_num) big hm he2 (by norm_num)
      (b3_b7_master hP hz hz11 E (4/3) (le_refl _) (by norm_num)
        (fun p hp hd => absurd hd (no3 p hp))) (by norm_num)
  have zcases : z = 11 ∨ z = 13 ∨ z = 17 ∨ z = 19 ∨ z = 23 := by
    interval_cases z <;> first | omega | norm_num at hz
  rcases zcases with rfl | rfl | rfl | rfl | rfl
  · exact b3_b7_close hP hz hz11 E hm he2 (b3 := 4/3) (le_refl _) (by norm_num)
      (fun p hp hd => absurd hd (no3 p hp)) (fun L hLp hleaf => zleaves_11 hLp hleaf) (by norm_num)
  · exact b3_b7_close hP hz hz11 E hm he2 (b3 := 4/3) (le_refl _) (by norm_num)
      (fun p hp hd => absurd hd (no3 p hp)) (fun L hLp hleaf => zleaves_13 hLp hleaf) (by norm_num)
  · exact b3_b7_close hP hz hz11 E hm he2 (b3 := 4/3) (le_refl _) (by norm_num)
      (fun p hp hd => absurd hd (no3 p hp)) (fun L hLp hleaf => zleaves_17 hLp hleaf) (by norm_num)
  · exact b3_b7_close hP hz hz11 E hm he2 (b3 := 4/3) (le_refl _) (by norm_num)
      (fun p hp hd => absurd hd (no3 p hp)) (fun L hLp hleaf => zleaves_19 hLp hleaf) (by norm_num)
  · exact b3_b7_close hP hz hz11 E hm he2 (b3 := 4/3) (le_refl _) (by norm_num)
      (fun p hp hd => absurd hd (no3 p hp)) (fun L hLp hleaf => zleaves_skip (s := 2) hz (by norm_num) (fun k h1 h2 => by interval_cases k <;> norm_num) hLp hleaf) (by norm_num)

end OMA.Odd1052


namespace UnitaryParity

theorem odd_power_valuation {p e : ℕ} (hp : Odd p) (he : Odd e) :
    padicValNat 2 (p ^ e + 1) = padicValNat 2 (p + 1) := by
  have hpn : ¬ (2 : ℤ) ∣ (p : ℤ) := by
    exact_mod_cast hp.not_two_dvd_nat
  have hen : ¬ (2 : ℤ) ∣ (e : ℤ) := by
    exact_mod_cast he.not_two_dvd_nat
  have hsum : (2 : ℤ) ∣ (p : ℤ) - (-1) := by
    simpa using (show (2 : ℤ) ∣ ((p + 1 : ℕ) : ℤ) by
      exact_mod_cast hp.add_one.two_dvd)
  have h := emultiplicity_pow_sub_pow_of_prime Int.prime_two hsum hpn hen
  have hcast : emultiplicity (2 : ℕ) (p ^ e + 1) =
      emultiplicity (2 : ℕ) (p + 1) := by
    rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
    simpa [he.neg_pow] using h
  have hleft : p ^ e + 1 ≠ 0 := by omega
  have hright : p + 1 ≠ 0 := by omega
  rw [← padicValNat_eq_emultiplicity hleft,
    ← padicValNat_eq_emultiplicity hright] at hcast
  exact_mod_cast hcast

theorem even_power_valuation {p e : ℕ} (hp : Odd p) (he : Even e) :
    padicValNat 2 (p ^ e + 1) = 1 := by
  obtain ⟨k, rfl⟩ := he
  have hsq : (p ^ k) ^ 2 % 4 = 1 := by
    exact_mod_cast Int.sq_mod_four_eq_one_of_odd
      (show Odd ((p ^ k : ℕ) : ℤ) by exact_mod_cast hp.pow)
  have hmod : (p ^ (k + k) + 1) % 4 = 2 := by
    rw [show k + k = k * 2 by omega, pow_mul, Nat.add_mod, hsq]
  have h0 : p ^ (k + k) + 1 ≠ 0 := by omega
  have hlo : 1 ≤ padicValNat 2 (p ^ (k + k) + 1) :=
    (padicValNat_dvd_iff_le h0).mp (by simpa using hp.pow.add_one.two_dvd)
  have hhi : ¬ 2 ≤ padicValNat 2 (p ^ (k + k) + 1) := by
    intro h
    have hd : 4 ∣ p ^ (k + k) + 1 := (padicValNat_dvd_iff_le h0).mpr h
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  omega

end UnitaryParity


namespace Erdos1052Supply

open OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem seed_prime_mod_four {n p : ℕ} (ha : Even (n.factorization 2))
    (hp : p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))) : p % 4 = 1 := by
  obtain ⟨hpn, hp2, hd⟩ := Finset.mem_filter.mp hp
  exact mod_four_of_dvd_one_add_pow_even (Nat.prime_of_mem_primeFactors hpn) hp2 ha
    (by simpa only [Nat.add_comm] using hd)

theorem seed_component_charge {n p : ℕ} (ha : Even (n.factorization 2))
    (hp : p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))) : padicValNat 2 (1 + p ^ n.factorization p) = 1 := by
  have hpow : p ^ n.factorization p % 4 = 1 := by
    have h : p ≡ 1 [MOD 4] := seed_prime_mod_four ha hp
    simpa [Nat.ModEq] using h.pow (n.factorization p)
  have hmod : (1 + p ^ n.factorization p) % 4 = 2 := by
    simp [Nat.add_mod, hpow]
  have h0 : 1 + p ^ n.factorization p ≠ 0 := by omega
  have hlo : 1 ≤ padicValNat 2 (1 + p ^ n.factorization p) :=
    (padicValNat_dvd_iff_le h0).mp (by simpa using (show 2 ∣ 1 + p ^ n.factorization p by omega))
  have hhi : ¬ 2 ≤ padicValNat 2 (1 + p ^ n.factorization p) := by
    intro ht
    have hd : 4 ∣ 1 + p ^ n.factorization p := (padicValNat_dvd_iff_le h0).mpr ht
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  omega

theorem seed_complement_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Even (n.factorization 2)) (ha0 : 0 < n.factorization 2) :
    n.factorization 2 + 1 = ((n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card +
      ∑ q ∈ n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)),
        padicValNat 2 (1 + q ^ n.factorization q) := by
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hP : (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)) ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpn, hp2, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨hp2, hpn⟩
  have hb := congrArg (fun m : ℕ => m.factorization 2)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (fun _ _ => by omega),
    Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply] at hb
  have h20 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    rw [Nat.factorization_def _ Nat.prime_two]
    apply padicValNat.eq_zero_of_not_dvd
    have hd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 ha0.ne'
    omega
  rw [← Finset.insert_erase htwo, Finset.sum_insert (Finset.notMem_erase 2 _),
    h20, zero_add] at hb
  have hsum : (∑ p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)), (1 + p ^ n.factorization p).factorization 2) =
      ((n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card := by
    calc
      _ = ∑ _p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)), 1 := Finset.sum_congr rfl fun p hp => by
        rw [Nat.factorization_def _ Nat.prime_two, seed_component_charge ha hp]
      _ = _ := by simp
  have hsplit := Finset.sum_sdiff (f := fun p => (1 + p ^ n.factorization p).factorization 2) hP
  rw [hsum, hb] at hsplit
  simpa [Nat.factorization_def _ Nat.prime_two, Nat.add_comm] using hsplit.symm

end Erdos1052Supply


namespace Erdos1052Supply

theorem component_charge_le_successor {q e : ℕ} (hq : Odd q) :
    padicValNat 2 (1 + q ^ e) ≤ padicValNat 2 (q + 1) := by
  rcases Nat.even_or_odd e with he | he
  · have hv := UnitaryParity.even_power_valuation hq he
    rw [Nat.add_comm, hv]
    exact (padicValNat_dvd_iff_le (by omega : q+1 ≠ 0)).mp
      (by simpa using hq.add_one.two_dvd)
  · have hv := UnitaryParity.odd_power_valuation hq he
    rw [Nat.add_comm, hv]

theorem nonseed_charge_le_binary {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Even (n.factorization 2)) (ha0 : 0 < n.factorization 2)
    (hP : ((n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).Nonempty)
    (hq : q ∈ n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))) :
    padicValNat 2 (1 + q ^ n.factorization q) ≤ n.factorization 2 := by
  have hb := seed_complement_balance hn ha ha0
  have hp := Finset.card_pos.mpr hP
  have hs := Finset.single_le_sum (fun p _ => Nat.zero_le
    (padicValNat 2 (1 + p ^ n.factorization p))) hq
  omega

theorem nonseed_partition_inputs {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Even (n.factorization 2)) (ha0 : 0 < n.factorization 2)
    (hP : ((n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).Nonempty) (C : Finset ℕ)
    (hC : C ⊆ n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))) :
    n.factorization 2 + 1 = ((n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card +
      (∑ q ∈ (n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))) \ C,
        padicValNat 2 (1 + q ^ n.factorization q)) +
      (∑ q ∈ C, padicValNat 2 (1 + q ^ n.factorization q)) ∧
    (∀ q ∈ C, padicValNat 2 (1 + q ^ n.factorization q) ≤ n.factorization 2) ∧
    (∀ q ∈ C, padicValNat 2 (1 + q ^ n.factorization q) ≤ padicValNat 2 (q+1)) ∧
    C.card ≤ (n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card ∧
    ((n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))) \ C).card ≤
      (n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card := by
  refine ⟨?_, fun q hq => nonseed_charge_le_binary hn ha ha0 hP (hC hq),
    ?_, Finset.card_le_card hC, Finset.card_le_card Finset.sdiff_subset⟩
  · have hb := seed_complement_balance hn ha ha0
    have hs := Finset.sum_sdiff
      (f := fun q => padicValNat 2 (1 + q ^ n.factorization q)) hC
    omega
  · intro q hq
    obtain ⟨hqodd, _⟩ := Finset.mem_sdiff.mp (hC hq)
    obtain ⟨hq2, hqn⟩ := Finset.mem_erase.mp hqodd
    exact component_charge_le_successor ((Nat.prime_of_mem_primeFactors hqn).odd_of_ne_two hq2)

end Erdos1052Supply


namespace Erdos1052Supply

theorem seed_prod_le {a : ℕ} {P : Finset ℕ}
    (hP : P ⊆ (2 ^ a + 1).primeFactors) :
    ∏ p ∈ P, p ≤ 2 ^ a + 1 := by
  apply Nat.le_of_dvd (by positivity)
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hP).trans
    (Nat.prod_primeFactors_dvd _)

theorem large_seed_power_bound {a s : ℕ} {P : Finset ℕ}
    (hP : P ⊆ (2 ^ a + 1).primeFactors) :
    (2 ^ s) ^ (P.filter fun p => 2 ^ s < p).card ≤ 2 ^ a + 1 := by
  let L := P.filter fun p => 2 ^ s < p
  calc
    (2 ^ s) ^ L.card = ∏ _p ∈ L, 2 ^ s := by simp
    _ ≤ ∏ p ∈ L, p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp =>
      (Finset.mem_filter.mp hp).2.le
    _ ≤ 2 ^ a + 1 := seed_prod_le ((Finset.filter_subset _ _).trans hP)

theorem seed_card_bound {a s : ℕ} {P : Finset ℕ}
    (hP : P ⊆ (2 ^ a + 1).primeFactors) :
    s * P.card ≤ s * (2 ^ s + 1) + a + 1 := by
  have hlarge : s * (P.filter fun p => 2 ^ s < p).card ≤ a + 1 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    refine (large_seed_power_bound hP).trans ?_
    have hpos : 0 < 2 ^ a := by positivity
    rw [pow_succ]
    omega
  have hsmall : (P.filter fun p => ¬ 2 ^ s < p).card ≤ 2 ^ s + 1 := by
    calc
      _ ≤ (Finset.range (2 ^ s + 1)).card := Finset.card_le_card (by
        intro p hp
        simp only [Finset.mem_filter] at hp
        simp only [Finset.mem_range]
        omega)
      _ = _ := Finset.card_range _
  have hsplit := P.card_filter_add_card_filter_not (fun p => 2 ^ s < p)
  have hmul := Nat.mul_le_mul_left s hsmall
  rw [← hsplit, Nat.mul_add]
  omega

theorem forest_seed_bound {a k J : ℕ} {P : Finset ℕ}
    (hP : P ⊆ (2 ^ a + 1).primeFactors)
    (hforest : a + 1 ≤ 2 ^ k * (P.card + J + 4 * k + 1)) :
    a + 1 ≤ 2 ^ (k + 1) * (2 ^ (2 ^ (k + 1)) + J + 4 * k + 2) := by
  have hcard := seed_card_bound (s := 2 ^ (k + 1)) hP
  have htwice := Nat.mul_le_mul_left 2 hforest
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
  nlinarith [hcard, htwice]

end Erdos1052Supply


namespace Erdos1052Supply

theorem subset_budget_doubling {α : Type*} [DecidableEq α]
    (C : Finset α) (b : α → ℕ) (L : ℕ)
    (hbudget : ∀ H ⊆ C, H.Nonempty →
      ∃ x ∈ H, b x + ∑ y ∈ H, b y ≤ L) :
    L ≤ 2 ^ C.card * (L - ∑ x ∈ C, b x) := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases hne : C.Nonempty
    · obtain ⟨x, hx, hcost⟩ := hbudget C (Finset.Subset.refl _) hne
      have hinherit : ∀ H ⊆ C.erase x, H.Nonempty →
          ∃ y ∈ H, b y + ∑ z ∈ H, b z ≤ L := by
        intro H hH hHne
        exact hbudget H (hH.trans (Finset.erase_subset _ _)) hHne
      have hi := ih (C.erase x) (Finset.erase_ssubset hx) hinherit
      have hs : (∑ y ∈ C.erase x, b y) + b x = ∑ y ∈ C, b y :=
        Finset.sum_erase_add _ _ hx
      have hgap : L - ∑ y ∈ C.erase x, b y ≤ 2 * (L - ∑ y ∈ C, b y) := by
        omega
      calc
        L ≤ 2 ^ (C.erase x).card * (L - ∑ y ∈ C.erase x, b y) := hi
        _ ≤ 2 ^ (C.erase x).card * (2 * (L - ∑ y ∈ C, b y)) :=
          Nat.mul_le_mul_left _ hgap
        _ = 2 ^ C.card * (L - ∑ y ∈ C, b y) := by
          rw [← Finset.card_erase_add_one hx, pow_succ]
          ring
    · have hempty : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hempty]

theorem forest_budget_bound_of_witness {α : Type*} [DecidableEq α]
    (C : Finset α) (b : α → ℕ) {a P J k : ℕ}
    (hcard : C.card ≤ k) (hbalance : a + 1 = P + J + ∑ x ∈ C, b x)
    (hbudget : ∀ H ⊆ C, H.Nonempty →
      ∃ x ∈ H, b x + ∑ y ∈ H, b y ≤ a + 2 + 4 * k) :
    a + 1 ≤ 2 ^ k * (P + J + 4 * k + 1) := by
  have h := subset_budget_doubling C b (a + 2 + 4 * k) hbudget
  have hgap : a + 2 + 4 * k - ∑ x ∈ C, b x = P + J + 4 * k + 1 := by omega
  rw [hgap] at h
  exact (by omega : a + 1 ≤ a + 2 + 4 * k).trans
    (h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hcard)))

theorem forest_budget_bound {α : Type*} [DecidableEq α]
    (C : Finset α) (b : α → ℕ) {a P J k : ℕ}
    (hcard : C.card ≤ k) (hbalance : a + 1 = P + J + ∑ x ∈ C, b x)
    (hbudget : ∀ (H : Finset α), H ⊆ C → ∀ hne : H.Nonempty,
      (H.image b).min' (hne.image b) + ∑ y ∈ H, b y ≤ a + 2 + 4 * k) :
    a + 1 ≤ 2 ^ k * (P + J + 4 * k + 1) := by
  apply forest_budget_bound_of_witness C b hcard hbalance
  intro H hH hne
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ((H.image b).min'_mem (hne.image b))
  exact ⟨x, hx, he ▸ hbudget H hH hne⟩

end Erdos1052Supply



/- Explicit bounds for bounded support, using the small-component argument of @justusklocke-cloud (PR #19978). -/

namespace Erdos1052SmallSupport
open scoped BigOperators

private theorem product_ratios {s : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ i ∈ s, 0 < f i) :
    (∏ i ∈ s, (1 + (1 : ℚ) / f i)) =
    (∏ i ∈ s, (f i + 1 : ℕ) : ℕ) / ((∏ i ∈ s, f i : ℕ) : ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hi0 : (f i : ℚ) ≠ 0 := by exact_mod_cast (hf i hi).ne'
  field_simp

private theorem one_add_pow_upper {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 + x) ^ k ≤ 1 + ((2 : ℚ) ^ k - 1) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hC : 0 ≤ (2 : ℚ) ^ k - 1 := by
      exact sub_nonneg.mpr (one_le_pow₀ (by norm_num) (n := k))
    rw [pow_succ, pow_succ (2 : ℚ)]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    nlinarith [mul_nonneg hC (mul_nonneg hx0 (sub_nonneg.mpr hx1))]

private theorem exists_small_component {s : Finset ℕ} {f : ℕ → ℕ} {D m k : ℕ}
    (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 < f i) (hk : s.card ≤ k)
    (hm : 0 < m) (hmD : m ≤ D)
    (hdiv : (∏ i ∈ s, f i) ∣ m * ∏ i ∈ s, (f i + 1)) :
    ∃ i ∈ s, f i ≤ D * 2 ^ k := by
  classical
  by_contra! hlarge
  let T := D * 2 ^ k
  let x : ℚ := 1 / ((T : ℚ) + 1)
  have hT : (T : ℚ) + 1 > 0 := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    rw [div_le_iff₀ hT]
    have : (0 : ℚ) ≤ T := by positivity
    linarith
  have hup : ∀ i ∈ s, (1 + (1 : ℚ) / f i) ≤ 1 + x := by
    intro i hi
    have h : T + 1 ≤ f i := by have := hlarge i hi; omega
    have hq : (T : ℚ) + 1 ≤ f i := by exact_mod_cast h
    exact add_le_add_right (one_div_le_one_div_of_le hT hq) 1
  have hprod := Finset.prod_le_prod
    (fun i _ => show 0 ≤ (1 + (1 : ℚ) / f i) by positivity) hup
  rw [Finset.prod_const] at hprod
  have hcard : (1 + x) ^ s.card ≤ (1 + x) ^ k :=
    pow_le_pow_right₀ (by linarith) hk
  have hlo : (1 : ℚ) < ∏ i ∈ s, (1 + (1 : ℚ) / f i) := by
    obtain ⟨i, hi⟩ := hs
    have hfi : (0 : ℚ) < f i := by exact_mod_cast hf i hi
    have hfactor : (1 : ℚ) < 1 + (1 : ℚ) / f i := by
      have : 0 < (1 : ℚ) / f i := by positivity
      linarith
    rw [← Finset.mul_prod_erase s (fun j => 1 + (1 : ℚ) / f j) hi]
    have hrest : (1 : ℚ) ≤ ∏ j ∈ s.erase i, (1 + (1 : ℚ) / f j) :=
      Finset.one_le_prod fun j _ => by
        have : 0 ≤ (1 : ℚ) / f j := by positivity
        linarith
    exact hfactor.trans_le (le_mul_of_one_le_right (by positivity) hrest)
  obtain ⟨w, hw⟩ := hdiv
  have hP : 0 < ∏ i ∈ s, f i := Finset.prod_pos hf
  have hwQ : (m : ℚ) * (∏ i ∈ s, (1 + (1 : ℚ) / f i)) = w := by
    rw [product_ratios hf, ← mul_div_assoc]
    have hPq : (0 : ℚ) < ((∏ i ∈ s, f i : ℕ) : ℚ) := by exact_mod_cast hP
    apply (div_eq_iff hPq.ne').mpr
    exact_mod_cast hw.trans (mul_comm _ _)
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  have hlower : m < w := by
    exact_mod_cast (show (m : ℚ) < w by
      rw [← hwQ]
      exact lt_mul_of_one_lt_right hmQ hlo)
  have hupper : (w : ℚ) < (m : ℚ) + 1 := by
    rw [← hwQ]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (hprod.trans (hcard.trans (one_add_pow_upper hx0 hx1 k))) hmQ.le)
    have hdQ : (m : ℚ) ≤ D := by exact_mod_cast hmD
    have hTd : (T : ℚ) = (D : ℚ) * (2 : ℚ) ^ k := by dsimp [T]; push_cast; rfl
    have hpow : (0 : ℚ) ≤ (2 : ℚ) ^ k := by positivity
    have hh : (m : ℚ) * ((2 : ℚ) ^ k - 1) < (T : ℚ) + 1 := by
      rw [hTd]
      nlinarith [mul_nonneg (sub_nonneg.mpr hdQ) hpow]
    dsimp [x]
    rw [mul_one_div, mul_add, mul_one, ← mul_div_assoc, add_lt_add_iff_left, div_lt_iff₀ hT]
    simpa using hh
  have : w < m + 1 := by exact_mod_cast hupper
  omega


end Erdos1052SmallSupport
namespace Erdos1052SmallSupport

/-- If at most j components remain and the external multiplier is at most
2^d, each component is bounded by an explicit power of two. -/
theorem component_bound {K j d m : ℕ} {s : Finset ℕ} {f : ℕ → ℕ}
    (hj : j ≤ K) (hc : s.card ≤ j) (hf : ∀ i ∈ s, 0 < f i)
    (hm : 0 < m) (hD : m ≤ 2^d)
    (hdiv : (∏ i ∈ s, f i) ∣ m * ∏ i ∈ s, (f i + 1)) :
    ∀ i ∈ s, f i ≤ 2^((d+K+1)*2^j) := by
  classical
  induction j generalizing s d m with
  | zero => simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hc)]
  | succ j ih =>
    intro i hi
    obtain ⟨x, hx, hsmall⟩ := exists_small_component (show s.Nonempty from ⟨i, hi⟩)
      hf hc hm hD hdiv
    have hxpow : f x ≤ 2^(d+(j+1)) := by simpa only [pow_add] using hsmall
    have hJ : d+(j+1) ≤ (d+K+1)*2^(j+1) := calc
      _ ≤ d+K+1 := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
    by_cases he : i = x
    · exact he ▸ hxpow.trans (Nat.pow_le_pow_right (by decide) hJ)
    · have hplus : f x + 1 ≤ 2^(d+K+1) := by
        have hz := hxpow.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d+(j+1) ≤ d+K))
        have hpos : 0 < 2^(d+K) := by positivity
        rw [pow_succ]
        omega
      have hD' : m * (f x+1) ≤ 2^(2*d+K+1) := calc
        _ ≤ 2^d * 2^(d+K+1) := Nat.mul_le_mul hD hplus
        _ = _ := by rw [← pow_add]; congr 1; omega
      have hd' : (∏ i ∈ s.erase x, f i) ∣
          (m * (f x + 1)) * ∏ i ∈ s.erase x, (f i + 1) := by
        rw [mul_assoc, Finset.mul_prod_erase s (fun i => f i+1) hx]
        exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset x s)).trans hdiv
      have hc' : (s.erase x).card ≤ j := by have := Finset.card_erase_add_one hx; omega
      have h := ih (d := 2*d+K+1) (m := m*(f x+1)) (by omega) hc'
        (fun y hy => hf y (Finset.mem_of_mem_erase hy)) (Nat.mul_pos hm (by omega)) hD' hd'
        i (Finset.mem_erase.mpr ⟨he, hi⟩)
      convert h using 2
      rw [pow_succ]
      ring

/-- Any unitary perfect number with at most K distinct prime factors has
dyadic exponent at most (K+1)2^K. -/
theorem binary_exponent_of_card {n K : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : n.primeFactors.card ≤ K) : n.factorization 2 ≤ (K+1)*2^K := by
  by_cases hTwo : 2 ∈ n.primeFactors
  · let f (p : ℕ) := p^n.factorization p
    have hprod : (∏ i ∈ n.primeFactors, f i) = n := Nat.prod_factorization_pow_eq_self hn.2.ne'
    have hplus : (∏ i ∈ n.primeFactors, (f i+1))=2*n := by
      simpa only [f, Nat.add_comm] using OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    have hd : (∏ i ∈ n.primeFactors, f i) ∣ 1 * ∏ i ∈ n.primeFactors, (f i+1) := by
      rw [hprod, hplus, one_mul]
      exact dvd_mul_left _ _
    have h := component_bound (K := K) (j := K) (d := 0) (Nat.le_refl _) hk
      (fun i hi => pow_pos (Nat.prime_of_mem_primeFactors hi).pos _)
      (by decide : 0 < 1) (by decide : 1 ≤ 2^0) hd 2 hTwo
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    simpa [f] using h
  · have h0 : n.factorization 2 = 0 := by
      rw [Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hTwo)]
    omega

end Erdos1052SmallSupport


namespace Erdos1052Supply

/-- Few seed primes and few nonseed primes together bound the entire support. -/
theorem few_seed_bound {n k J : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hP : ((n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card ≤ k) (hQ : (n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card ≤ k) :
    n.factorization 2 + 1 ≤ 2^(k+1)*(2^(2^(k+1))+J+4*k+2) := by
  have hpSub : (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)) ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpn,hp2,_⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨hp2,hpn⟩
  have hs := Finset.card_sdiff_add_card_eq_card hpSub
  have hcard : n.primeFactors.card ≤ 2*k+1 := by
    by_cases ht : 2 ∈ n.primeFactors
    · have := Finset.card_erase_add_one ht
      omega
    · rw [Finset.erase_eq_of_notMem ht] at hs hQ
      omega
  have h := Erdos1052SmallSupport.binary_exponent_of_card hn hcard
  have hsk : 2*k+2 ≤ 2^(k+1) := by
    have haux : ∀ j : ℕ, 2*j+2 ≤ 2^(j+1) := by
      intro j
      induction j with
      | zero => decide
      | succ j ih =>
        rw [pow_succ 2 (j+1)]
        omega
    exact haux k
  have hs1 : 2*k+1 ≤ 2^(k+1) := by omega
  have hbound : n.factorization 2 ≤ 2^(k+1)*2^(2^(k+1)) := by
    apply h.trans
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hs1)
  have hpos : 0 < 2^(k+1) := by positivity
  have hadd := Nat.mul_le_mul_left (2^(k+1))
    (by omega : 2^(2^(k+1)) + 1 ≤ 2^(2^(k+1))+J+4*k+2)
  rw [Nat.mul_add, Nat.mul_one] at hadd
  omega

/-- A proper subset of the seed prime factors leaves a nontrivial cofactor. -/
theorem unused_seed_factor {n : ℕ} {A : Finset ℕ} (hA : A ⊆ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)))
    (hlt : A.card < ((n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card) :
    ∃ t > 1, t*(∏ v ∈ A, v) = 2^n.factorization 2+1 := by
  obtain ⟨p, hp, hpA⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hP : (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)) ⊆ (2^n.factorization 2+1).primeFactors := by
    intro v hv
    obtain ⟨hvn, _, hd⟩ := Finset.mem_filter.mp hv
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hvn,hd,by positivity⟩
  have hIns : insert p A ⊆ (2^n.factorization 2+1).primeFactors :=
    Finset.insert_subset (hP hp) (hA.trans hP)
  have hd := (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hIns).trans
    (Nat.prod_primeFactors_dvd (2^n.factorization 2+1))
  rw [Finset.prod_insert hpA] at hd
  obtain ⟨x, hx⟩ := hd
  change 2^n.factorization 2+1 = (p * ∏ v ∈ A, v)*x at hx
  have hxpos : 0 < x := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at hx; exact Nat.succ_ne_zero _ hx)
  have hp2 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
  refine ⟨p*x, by nlinarith, ?_⟩
  rw [hx]
  ring

end Erdos1052Supply




/- Integer expressions obtained by marking vertices of a decreasing forest. -/

namespace Erdos1052RegisteredForest

theorem exists_patched (child : ℕ → Finset ℕ) (d : ℕ → ℕ)
    (down : ∀ v w, w ∈ child v → w < v) (H : Finset ℕ) :
    ∃ f : ℕ → ℤ, ∀ v, f v = if v ∈ H then -1 else
      (d v : ℤ)*(∏ w ∈ child v, f w)-1 := by
  let step (v : ℕ) (r : ∀ w : ℕ, w < v → ℤ) :=
    if v ∈ H then -1 else
      (d v : ℤ) * (∏ w : child v, r w.val (down v w.val w.property))-1
  let f := Nat.lt_wfRel.wf.fix (C := fun _ => ℤ) step
  refine ⟨f, ?_⟩
  intro v
  unfold f
  rw [WellFounded.fix_eq]
  simp only [step, Finset.prod_coe_sort]

/-- A nontrivial seed cofactor bounds the combined charge of any
nonempty set of vertices in a decreasing forest of linear suppliers. -/
theorem marked_subset_cost (V A C : Finset ℕ) (child : ℕ → Finset ℕ) (d b : ℕ → ℕ)
    (roots : A ⊆ V) (contained : ∀ v ∈ V, child v ⊆ V)
    (down : ∀ v w, w ∈ child v → w < v)
    (partition : ∀ g : ℕ → ℕ, (∏ v ∈ V, ∏ w ∈ child v, g w) = ∏ w ∈ V \ A, g w)
    (positive : ∀ v ∈ V, 0 < v) (step : ∀ v ∈ V, v+1=d v*(∏ w ∈ child v, w))
    (hC : C ⊆ V) {a t : ℕ} (ht1 : 1<t) (ht : t*(∏ v ∈ A,v)=2^a+1)
    (hba : ∀ v ∈ C, b v ≤ a) (hbC : ∀ v ∈ C, 2^(b v) ∣ d v)
    (H : Finset ℕ) (hHC : H ⊆ C) (hne : H.Nonempty) :
    (H.image b).min' (hne.image b) + ∑ v ∈ H,b v ≤ a+2+2*V.card := by
  let B := (H.image b).min' (hne.image b)
  have hH := hHC.trans hC
  have hb (v : ℕ) (hv : v ∈ H) := hbC v (hHC hv)
  obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp ((H.image b).min'_mem (hne.image b))
  have hBa : B ≤ a := by
    change (H.image b).min' (hne.image b) ≤ a
    rw [← heq]
    exact hba v (hHC hv)
  have hdiv (w : ℕ) (hw : w ∈ H) : 2^B ∣ d w :=
    (pow_dvd_pow 2 ((H.image b).min'_le _ (Finset.mem_image_of_mem b hw))).trans (hb w hw)
  obtain ⟨f, rule⟩ := exists_patched child d down H
  have patched_mod (m : ℕ) (hm : ∀ v ∈ H, m ∣ d v) : ∀ v ∈ V, f v ≡ (v : ℤ) [ZMOD (m : ℤ)] := by
    intro v
    induction v using Nat.strong_induction_on with
    | h v ih =>
      intro hv
      have form : (v : ℤ) + 1 = (d v : ℤ) * ∏ w ∈ child v, (w : ℤ) := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_prod] using
          congrArg (fun z : ℕ => (z : ℤ)) (step v hv)
      have he : (v : ℤ) = (d v : ℤ) * (∏ w ∈ child v, (w : ℤ))-1 := by omega
      rw [rule v, he]
      by_cases hcut : v ∈ H
      · rw [if_pos hcut]
        have hd : (d v : ℤ) ≡ 0 [ZMOD (m : ℤ)] :=
          Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hm v hcut)
        have hzero := hd.mul_right (∏ w ∈ child v, (w : ℤ))
        simpa using (hzero.sub_right 1).symm
      · rw [if_neg hcut]
        apply Int.ModEq.sub_right
        apply Int.ModEq.mul_left
        exact Int.ModEq.prod fun w hw => ih w (down v w hw) (contained v hv hw)
  have root_product_le (w c : ℕ → ℕ) (positive : ∀ v ∈ V, 0 < w v)
      (localBound : ∀ v ∈ V, w v ≤ c v * ∏ x ∈ child v, w x) :
      (∏ v ∈ A, w v) ≤ ∏ v ∈ V, c v := by
    have bound := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) localBound
    rw [Finset.prod_mul_distrib, partition w] at bound
    have split := Finset.prod_sdiff (f := w) roots
    rw [← split, Nat.mul_comm] at bound
    exact Nat.le_of_mul_le_mul_right bound
      (Finset.prod_pos fun v hv => positive v (Finset.mem_sdiff.mp hv).1)
  have coefficients_le : (∏ v ∈ V, d v) ≤ 2^V.card * ∏ v ∈ A, v := by
    have each (v) (hv : v ∈ V) : d v * (∏ w ∈ child v, w) ≤ 2*v := by
      rw [← step v hv]
      have := positive v hv
      omega
    have bound := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) each
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, partition (fun x => x),
        Finset.prod_const] at bound
    have split := Finset.prod_sdiff (f := id) roots
    change (∏ v ∈ V \ A, v)*(∏ v ∈ A, v)=(∏ v ∈ V, v) at split
    rw [← split, Nat.mul_comm (∏ v ∈ V \ A, v), ← Nat.mul_assoc] at bound
    exact Nat.le_of_mul_le_mul_right bound
      (Finset.prod_pos fun v hv => positive v (Finset.mem_sdiff.mp hv).1)
  have coefficient_pos (v : ℕ) (hv : v ∈ V) : 0 < d v := by
    by_contra! h
    simpa [Nat.eq_zero_of_le_zero h] using step v hv
  have patched_weight_le : (∏ v ∈ A, max 1 (f v).natAbs) ≤
      2^V.card * ∏ v ∈ V, (if v ∈ H then 1 else d v) := by
    let w (v : ℕ) := max 1 (f v).natAbs
    let c (v : ℕ) := if v ∈ H then 1 else d v
    have hw (x : ℕ) : 0 < w x := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hb (v : ℕ) (hv : v ∈ V) : w v ≤ (2*c v) * ∏ x ∈ child v, w x := by
      have hprod : 0 < ∏ x ∈ child v, w x := Finset.prod_pos fun x _ => hw x
      by_cases hcut : v ∈ H
      · simp only [w, c, rule v, if_pos hcut]
        change max 1 1 ≤ 2*1*(∏ x ∈ child v, w x)
        omega
      · have habs : (∏ x ∈ child v, f x).natAbs ≤ ∏ x ∈ child v, w x := by
          change Int.natAbsHom (∏ x ∈ child v, f x) ≤ _
          rw [map_prod]
          exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun x _ => le_max_right _ _)
        have hnorm := Int.natAbs_sub_le ((d v : ℤ) * ∏ x ∈ child v, f x) 1
        rw [Int.natAbs_mul] at hnorm
        simp only [Int.natAbs_natCast, Int.natAbs_one] at hnorm
        have hp := Nat.mul_pos (coefficient_pos v hv) hprod
        have hmul := Nat.mul_le_mul_left (d v) habs
        change max 1 (f v).natAbs ≤ (2*c v) * (∏ x ∈ child v, w x)
        rw [rule v, if_neg hcut]
        simp only [c, if_neg hcut, Nat.mul_assoc]
        omega
    have hroot := root_product_le w (fun v => 2*c v) (fun v _ => hw v) hb
    simpa only [Finset.prod_mul_distrib, Finset.prod_const] using hroot
  have marked_coefficient_bound : 2^(∑ v ∈ H, b v) *
      (∏ v ∈ V, (if v ∈ H then 1 else d v)) ≤ ∏ v ∈ V, d v := by
    let c (v : ℕ) := if v ∈ H then 1 else d v
    have hc : (∏ v ∈ H, c v) = 1 := Finset.prod_eq_one fun v hv => by simp [c, hv]
    have he : (∏ v ∈ V \ H, c v) = ∏ v ∈ V \ H, d v :=
      Finset.prod_congr rfl fun v hv => by simp [c, (Finset.mem_sdiff.mp hv).2]
    have hcV := Finset.prod_sdiff (f := c) hH
    rw [hc, mul_one, he] at hcV
    have hmarked : 2^(∑ v ∈ H, b v) ≤ ∏ v ∈ H, d v := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun v hv =>
        Nat.le_of_dvd (coefficient_pos v (hH hv)) (hb v hv))
    change 2^_ * (∏ v ∈ V, c v) ≤ _
    rw [← hcV, ← Finset.prod_sdiff (f := d) hH, Nat.mul_comm (∏ v ∈ V \ H, d v)]
    exact Nat.mul_le_mul_right _ hmarked
  have hlower : 2^B ≤ 2 * (t * ∏ v ∈ A, max 1 (f v).natAbs) := by
    let Z : ℤ := (t : ℤ) * ∏ v ∈ A, f v
    let K : ℕ := t * ∏ v ∈ A, max 1 (f v).natAbs
    have hprod : Z ≡ ((2 : ℤ) ^ a + 1) [ZMOD (2 ^ B : ℕ)] := by
      have hh := (Int.ModEq.prod fun v hv => patched_mod (2 ^ B) hdiv v
        (roots hv)).mul_left (t : ℤ)
      have ht' : (t : ℤ) * (∏ v ∈ A, (v : ℤ)) = (2 : ℤ) ^ a + 1 := by
        simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_pow,
          Nat.cast_ofNat, Nat.cast_one] using congrArg (fun z : ℕ => (z : ℤ)) ht
      simpa only [ht'] using hh
    have hpow : (2 : ℤ) ^ B ∣ (2 : ℤ) ^ a := pow_dvd_pow 2 hBa
    have hmod : Z ≡ 1 [ZMOD (2 ^ B : ℕ)] := hprod.trans (by
      simpa using (Int.modEq_zero_iff_dvd.mpr hpow).add_right 1)
    have hne : Z ≠ 1 := by
      intro hz
      have htd : (t : ℤ) ∣ Z := dvd_mul_right _ _
      rw [hz] at htd
      have hn : t ∣ 1 := Int.natCast_dvd_natCast.mp htd
      have := Nat.le_of_dvd (by decide : 0 < 1) hn
      omega
    have hmag : 2 ^ B ≤ (Z - 1).natAbs := by
      have hd : (2 ^ B : ℕ) ∣ (Z - 1).natAbs :=
        Int.natCast_dvd.mp hmod.symm.dvd
      exact Nat.le_of_dvd (Int.natAbs_sub_pos_iff.mpr hne) hd
    have habs : Z.natAbs ≤ K := by
      dsimp [Z, K]
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      change t * Int.natAbsHom (∏ v ∈ A, f v) ≤ _
      rw [map_prod]
      exact Nat.mul_le_mul_left t
        (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => le_max_right _ _))
    have hK : 0 < K := Nat.mul_pos (by omega) (Finset.prod_pos fun _ _ => by omega)
    have htriangle := Int.natAbs_sub_le Z 1
    simp only [Int.natAbs_one] at htriangle
    change 2 ^ B ≤ 2 * K
    omega
  let S := ∑ v ∈ H, b v
  let W := ∏ v ∈ A, max 1 (f v).natAbs
  let D := ∏ v ∈ V, (if v ∈ H then 1 else d v)
  have hw : W ≤ 2^V.card * D := patched_weight_le
  have hd : 2^S * D ≤ ∏ v ∈ V, d v := marked_coefficient_bound
  have hs : 2^a+1 ≤ 2*2^a := by have := Nat.one_le_two_pow (n := a); omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  change 2^(B+S) ≤ _
  calc
    2^(B+S) = 2^B * 2^S := pow_add _ _ _
    _ ≤ (2*(t*W))*2^S := Nat.mul_le_mul_right _ hlower
    _ ≤ (2*(t*(2^V.card * D)))*2^S :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw))
    _ = (2*t*2^V.card)*(2^S*D) := by ring
    _ ≤ (2*t*2^V.card)*(2^V.card * ∏ v ∈ A, v) :=
      Nat.mul_le_mul_left _ (hd.trans coefficients_le)
    _ = (2*2^V.card*2^V.card)*(t*∏ v ∈ A, v) := by ring
    _ ≤ (2*2^V.card*2^V.card)*(2*2^a) := by
      rw [ht]
      exact Nat.mul_le_mul_left _ hs
    _ = 2^(a + 2 + 2*V.card) := by rw [pow_add, pow_add, two_mul V.card, pow_add]; ring

end Erdos1052RegisteredForest


namespace Erdos1052RegisteredForest

open scoped BigOperators

/-- Explicit finite witnesses for the prime-supplier forest. The parent
choice follows the forest argument of @krezojh, desk note #206895.
All auxiliary objects are proof-local; no custom structure is required. -/
theorem exists_supplier_forest (P C : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hC : ∀ q ∈ C, q.Prime ∧ q ≠ 2)
    (hdis : Disjoint P C)
    (hsupply : ∀ q ∈ C, ∃ r ∈ P ∪ C, q ∣ r + 1) :
    ∃ (V A : Finset ℕ) (child : ℕ → Finset ℕ) (d : ℕ → ℕ),
      A ⊆ P ∧ A.card ≤ C.card ∧ V = A ∪ C ∧ V.card ≤ 2*C.card ∧
      A ⊆ V ∧ (∀ v ∈ V, child v ⊆ V) ∧
      (∀ v w, w ∈ child v → w < v) ∧
      (∀ f : ℕ → ℕ, (∏ v ∈ V, ∏ w ∈ child v, f w) = ∏ w ∈ V \ A, f w) ∧
      (∀ v ∈ V, 0 < v) ∧
      (∀ v ∈ V, v+1 = d v * (∏ w ∈ child v, w)) ∧
      (∀ v ∈ V, 2 ^ padicValNat 2 (v+1) ∣ d v) := by
  classical
  let parent (q : ℕ) := if h : q ∈ C then Classical.choose (hsupply q h) else 0
  have parent_spec (q : ℕ) (hq : q ∈ C) :
      parent q ∈ P ∪ C ∧ q ∣ parent q + 1 := by
    simpa only [parent, dif_pos hq] using Classical.choose_spec (hsupply q hq)
  let A := C.image parent \ C
  let V := A ∪ C
  let child (v : ℕ) := C.filter (fun w => parent w = v)
  let d (v : ℕ) := (v + 1) / ∏ w ∈ child v, w
  have hA : A ⊆ P := by
    intro v hv
    obtain ⟨hvi, hvC⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hvi
    have hs := parent_spec w hw
    exact (Finset.mem_union.mp hs.1).resolve_right hvC
  have hV : V ⊆ P ∪ C := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact Finset.mem_union_left _ (hA hv)
    · exact Finset.mem_union_right _ hv
  have hprime (v : ℕ) (hv : v ∈ V) : v.Prime ∧ v ≠ 2 := by
    rcases Finset.mem_union.mp (hV hv) with hp | hc
    · exact hP v hp
    · exact hC v hc
  have hparent (w : ℕ) (hw : w ∈ C) : parent w ∈ V := by
    by_cases hpc : parent w ∈ C
    · exact Finset.mem_union_right _ hpc
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_image.mpr ⟨w, hw, rfl⟩, hpc⟩)
  have hVA : V \ A = C := by
    ext v
    simp only [V, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hva | hvc, hvA⟩
      · exact (hvA hva).elim
      · exact hvc
    · intro hvC
      exact ⟨Or.inr hvC, fun hvA => Finset.disjoint_left.mp hdis
        (hA hvA) hvC⟩
  have hcard : V.card ≤ 2 * C.card := by
    calc
      V.card ≤ A.card + C.card := Finset.card_union_le _ _
      _ ≤ (C.image parent).card + C.card :=
        Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _
      _ ≤ C.card + C.card := Nat.add_le_add_right (Finset.card_image_le) _
      _ = _ := by omega
  have hchild (v w : ℕ) (hw : w ∈ child v) : w ∈ C ∧ parent w = v :=
    Finset.mem_filter.mp hw
  have hdiv (v : ℕ) : (∏ w ∈ child v, w) ∣ v + 1 := by
    apply Finset.prod_primes_dvd
    · intro w hw
      exact (hC w (hchild v w hw).1).1.prime
    · intro w hw
      obtain ⟨hwC, heq⟩ := hchild v w hw
      simpa only [heq] using (parent_spec w hwC).2
  have hstep (v : ℕ) : v + 1 = d v * ∏ w ∈ child v, w := by
    exact (Nat.div_mul_cancel (hdiv v)).symm
  have hcoprime (v : ℕ) : (∏ w ∈ child v, w).Coprime 2 := by
    apply Nat.Coprime.prod_left
    intro w hw
    obtain ⟨hp, hp2⟩ := hC w (hchild v w hw).1
    exact (hp.odd_of_ne_two hp2).coprime_two_right
  have hdown (v w : ℕ) (hw : w ∈ child v) : w < v := by
    obtain ⟨hwC, heq⟩ := hchild v w hw
    have hs := parent_spec w hwC
    have hvodd : Odd v := (hprime v (heq ▸ hparent w hwC)).1.odd_of_ne_two
      (hprime v (heq ▸ hparent w hwC)).2
    have hwodd := (hC w hwC).1.odd_of_ne_two (hC w hwC).2
    have hd : w ∣ v + 1 := by simpa only [heq] using hs.2
    have hd2 : 2 * w ∣ v + 1 :=
      hwodd.coprime_two_left.mul_dvd_of_dvd_of_dvd hvodd.add_one.two_dvd hd
    have hle := Nat.le_of_dvd (by omega : 0 < v + 1) hd2
    have hpos := (hC w hwC).1.two_le
    omega
  have hAcard : A.card ≤ C.card :=
    (Finset.card_le_card Finset.sdiff_subset).trans Finset.card_image_le
  refine ⟨V, A, child, d, hA, hAcard, rfl, hcard, Finset.subset_union_left,
    (fun v _ w hw => Finset.mem_union_right _ (hchild v w hw).1), hdown, ?_,
    (fun v hv => (hprime v hv).1.pos), (fun v _ => hstep v), ?_⟩
  · intro f
    rw [hVA]
    exact Finset.prod_fiberwise_of_maps_to hparent f
  · intro v _hv
    have hc := ((hcoprime v).pow_right (padicValNat 2 (v+1))).symm
    apply hc.dvd_of_dvd_mul_right
    rw [← hstep v]
    exact pow_padicValNat_dvd

end Erdos1052RegisteredForest


namespace Erdos1052RegisteredForest

open Erdos1052Supply

theorem plain_forest_charge_bound {P C : Finset ℕ} {a J k : ℕ} (b : ℕ → ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hC : ∀ q ∈ C, q.Prime ∧ q ≠ 2)
    (hdis : Disjoint P C) (hsupply : ∀ q ∈ C, ∃ r ∈ P ∪ C, q ∣ r + 1)
    (hroot : ∀ A ⊆ P, A.card ≤ C.card → ∃ t > 1, t * (∏ v ∈ A, v) = 2^a+1)
    (hlinear : ∀ v ∈ C, b v ≤ padicValNat 2 (v+1))
    (hcharge : ∀ v ∈ C, b v ≤ a) (hk : C.card ≤ k)
    (hbalance : a+1 = P.card + J + ∑ v ∈ C, b v) :
    a+1 ≤ 2^k*(P.card+J+4*k+1) := by
  obtain ⟨V,A,child,d,hAP,hcard,hV,hsize,roots,contained,down,partition,positive,step,hd⟩ :=
    exists_supplier_forest P C hP hC hdis hsupply
  obtain ⟨t, ht1, ht⟩ := hroot A hAP hcard
  have hCV : C ⊆ V := by rw [hV]; exact Finset.subset_union_right
  apply forest_budget_bound C b hk hbalance
  intro H hH hne
  have h := marked_subset_cost V A C child d b roots contained down partition positive step
    hCV ht1 ht hcharge (fun v hv => (pow_dvd_pow 2 (hlinear v hv)).trans (hd v (hCV hv)))
    H hH hne
  omega

end Erdos1052RegisteredForest


namespace Erdos1052RegisteredForest

open Erdos1052Supply

theorem large_nonseed_parent {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z) :
    let P := (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))
    let Q := n.primeFactors.erase 2 \ P
    let C := Q.filter fun q => 1+z^n.factorization z < 2*q
    ∀ q ∈ C, ∃ r ∈ P ∪ C, q ∣ r+1 := by
  dsimp only
  intro q hq
  obtain ⟨hqQ, hlarge⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqo, hqout⟩ := Finset.mem_sdiff.mp hqQ
  obtain ⟨hq2,hqn⟩ := Finset.mem_erase.mp hqo
  have hqp := Nat.prime_of_mem_primeFactors hqn
  have hqO := hqp.odd_of_ne_two hq2
  have hd : q ∣ ∏ r ∈ n.primeFactors, (1+r^n.factorization r) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hqn) _
  obtain ⟨r, hr, hd⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hd
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact hqout (Finset.mem_filter.mpr ⟨hqn,hq2,by rwa [Nat.add_comm]⟩)
  have hrP := Nat.prime_of_mem_primeFactors hr
  have hrO := hrP.odd_of_ne_two hr2
  have htwo : 2 ∣ 1+r^n.factorization r :=
    (odd_one.add_odd (show Odd (r^n.factorization r) from hrO.pow)).two_dvd
  have hdouble := Nat.le_of_dvd (by omega : 0 < 1+r^n.factorization r)
    (hqO.coprime_two_left.mul_dvd_of_dvd_of_dvd htwo hd)
  have hrz : r ≠ z := by rintro rfl; omega
  have he : n.factorization r = 1 := by
    have hpos := hrP.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have hlt : n.factorization r < 2 := by
      by_contra! hh
      exact hrz ((hs r).mp ⟨hrP,hr2,(hrP.pow_dvd_iff_le_factorization hn.2.ne').mpr hh⟩)
    omega
  rw [he, pow_one] at hdouble hd
  have hq3 := hqp.two_le
  refine ⟨r, ?_, by rwa [Nat.add_comm]⟩
  by_cases hP : r ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))
  · exact Finset.mem_union_left _ hP
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hr2,hr⟩,hP⟩, by omega⟩)

end Erdos1052RegisteredForest


namespace Erdos1052RegisteredForest

open Erdos1052Supply

theorem cut_exponent_bound {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (ha : Even (n.factorization 2)) (ha0 : 0 < n.factorization 2) :
    let P := (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))
    let Q := n.primeFactors.erase 2 \ P
    let k := Q.card
    let J := ∑ q ∈ Q.filter (fun q => 2*q ≤ 1+z^n.factorization z),
      padicValNat 2 (1+q^n.factorization q)
    n.factorization 2 + 1 ≤ 2^(k+1)*(2^(2^(k+1))+J+4*k+2) := by
  classical
  let P := (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))
  let Q := n.primeFactors.erase 2 \ P
  let C := Q.filter fun q => 1+z^n.factorization z < 2*q
  let D := Q.filter fun q => 2*q ≤ 1+z^n.factorization z
  let b (q : ℕ) := padicValNat 2 (1+q^n.factorization q)
  let J := ∑ q ∈ D, b q
  change n.factorization 2+1 ≤ 2^(Q.card+1)*(2^(2^(Q.card+1))+J+4*Q.card+2)
  by_cases hfew : P.card ≤ Q.card
  · exact few_seed_bound hn hfew (le_refl _)
  have hPpos : P.Nonempty := Finset.card_pos.mp (by omega)
  have hCsub : C ⊆ Q := Finset.filter_subset _ _
  obtain ⟨hbal, hcharge, hlinear, hcard, _⟩ :=
    nonseed_partition_inputs hn ha ha0 hPpos C hCsub
  have hD : Q \ C = D := by
    ext q
    simp [C,D]
    tauto
  have hj : n.factorization 2+1 = P.card + J + ∑ v ∈ C, b v := by
    change n.factorization 2+1 = P.card +
      (∑ v ∈ Q \ C, b v) + ∑ v ∈ C, b v at hbal
    simpa only [hD] using hbal
  apply forest_seed_bound (P := P)
  · intro p hp
    obtain ⟨hpn,_,hd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpn,hd,by positivity⟩
  apply plain_forest_charge_bound (C := C) b
  · intro p hp
    obtain ⟨hpn,hp2,_⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hpn,hp2⟩
  · intro q hq
    obtain ⟨hq2,hqn⟩ := Finset.mem_erase.mp (Finset.mem_sdiff.mp (hCsub hq)).1
    exact ⟨Nat.prime_of_mem_primeFactors hqn,hq2⟩
  · exact Finset.disjoint_left.mpr fun _ hp hc => (Finset.mem_sdiff.mp (hCsub hc)).2 hp
  · exact large_nonseed_parent hn hs
  · intro A hA hAc
    exact unused_seed_factor hA (hAc.trans_lt ((Finset.card_le_card hCsub).trans_lt (lt_of_not_ge hfew)))
  · exact hlinear
  · exact hcharge
  · exact hcard
  · exact hj

end Erdos1052RegisteredForest

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({7, 11, 17, 19, 31} : Finset ℕ),
    let a := padicValNat 2 n; let e := n.factorization z;
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (e) → e % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    a % 6 ≠ 3 → (z ≠ 11 → a % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → a % 14 ≠ 7) → (z % 3 = 1 → a % 6 ≠ 5) →
    a % 20 ≠ 10 → (z ≠ 29 → a % 28 ≠ 14) →
    (z ≠ 17 → a % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → a % 16 ≠ 8) →
    (z ≠ 743 → a % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      a % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even a → ((n.primeFactors.erase 2).filter (fun q => ¬ q ∣ 2^a+1)).card ≤ K

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({7, 11, 17, 19, 31} : Finset ℕ),
    let a := padicValNat 2 n; let e := n.factorization z;
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (e) → e % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    a % 6 ≠ 3 → (z ≠ 11 → a % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → a % 14 ≠ 7) → (z % 3 = 1 → a % 6 ≠ 5) →
    a % 20 ≠ 10 → (z ≠ 29 → a % 28 ≠ 14) →
    (z ≠ 17 → a % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → a % 16 ≠ 8) →
    (z ≠ 743 → a % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      a % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even a → (∑ q ∈ (((n.primeFactors.erase 2).filter (fun q => ¬ q ∣ 2^a+1)).filter (fun q => 2*q ≤ 1+z^e)), padicValNat 2 (1+q^n.factorization q)) ≤ B

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2

theorem assemble_with_even_estimate (F : ℕ → ℕ → ℕ)
    (hEvenEstimate : ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z) →
      Even (padicValNat 2 n) → 0 < padicValNat 2 n →
      let a := padicValNat 2 n
      let e := n.factorization z
      let Q := (n.primeFactors.erase 2).filter (fun q => ¬ q ∣ 2^a+1)
      let J := ∑ q ∈ Q.filter (fun q => 2*q ≤ 1+z^e), padicValNat 2 (1+q^n.factorization q)
      a ≤ F Q.card J) :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.H3 := by
  classical
  rintro ⟨K,hK⟩ ⟨B,hB⟩
  let A := ((Finset.range (K+1)) ×ˢ (Finset.range (B+1))).sup (fun ij => F ij.1 ij.2)
  refine ⟨max 7 A, ?_⟩
  intro n hn z hz hS hOddExp hSeven h6 h10 h14 h6five h20 h28 h8 h16 h4096 hPow
  have hzp : z.Prime := ((hS z).mpr rfl).1
  have hz7 : 7 ≤ z := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    omega
  by_cases heven : Even (padicValNat 2 n)
  · by_cases hzero : padicValNat 2 n = 0
    · simp only [hzero]; exact Nat.zero_le _
    have hk := hK n hn z hz hS hOddExp hSeven h6 h10 h14 h6five h20 h28 h8 h16 h4096 hPow heven
    have hj := hB n hn z hz hS hOddExp hSeven h6 h10 h14 h6five h20 h28 h8 h16 h4096 hPow heven
    have hh := hEvenEstimate n z hn hS heven (Nat.pos_of_ne_zero hzero)
    dsimp only at hk hj hh
    let k := ((n.primeFactors.erase 2).filter (fun q => ¬ q ∣ 2^(padicValNat 2 n)+1)).card
    let j := ∑ q ∈ ((n.primeFactors.erase 2).filter (fun q => ¬ q ∣ 2^(padicValNat 2 n)+1)).filter
      (fun q => 2*q ≤ 1+z^(n.factorization z)), padicValNat 2 (1+q^n.factorization q)
    have hb : F k j ≤ A := by
      have hmem : (k,j) ∈ (Finset.range (K+1)) ×ˢ (Finset.range (B+1)) :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk),
          Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj)⟩
      exact Finset.le_sup (f := fun ij : ℕ × ℕ => F ij.1 ij.2) hmem
    exact hh.trans (hb.trans (le_max_right 7 A))
  · have ho : Odd (padicValNat 2 n) := Nat.not_even_iff_odd.mp heven
    exact (OMA.Odd1052.odd_bound hn hzp hz7 hS ho).trans (le_max_left 7 A)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.H3 :=
  assemble_with_even_estimate
    ((fun k J : ℕ => 2^(k+1)*(2^(2^(k+1))+J+4*k+2)))
    (by
  intro n z hn hs ha ha0
  have ha' : Even (n.factorization 2) := by simpa only [Nat.factorization_def _ Nat.prime_two] using ha
  have ha0' : 0 < n.factorization 2 := by simpa only [Nat.factorization_def _ Nat.prime_two] using ha0
  have h := Erdos1052RegisteredForest.cut_exponent_bound hn hs ha' ha0'
  have hQ : n.primeFactors.erase 2 \ (n.primeFactors.filter
        (fun p => p ≠ 2 ∧ p ∣ 2^(n.factorization 2)+1)) =
      (n.primeFactors.erase 2).filter (fun p => ¬p ∣ 2^(padicValNat 2 n)+1) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter,
      Nat.factorization_def n Nat.prime_two]
    tauto
  dsimp only at h ⊢
  rw [hQ, Nat.factorization_def n Nat.prime_two] at h
  exact (Nat.le_succ _).trans h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2
