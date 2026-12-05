import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R2.H2
-- Credit: @joshuadc11

/-! Elementary reduction of the good-core branch `z ∈ {11, 17, 19}`:
- Eliminates all `Odd a` (`a ≤ 7`) via `B`-weights (`b3 = 4/3`, `7 ← 13 ← ≥103`, `zleaves_*`).
- Eliminates `2^20 ∣ a` for all `z ∈ {11, 17, 19}` via Fermat prime divisors `c ≡ 2 (mod 3)`.
- Eliminates `(z = 11, a % 16 = 8)` via `257 ∣ 2^a + 1` (`b3 = 43/32`).
- Eliminates `a % 16 ∈ {10, 14}` for all `z ∈ {11, 17, 19}` via Aurifeuillean factorization.
- Proves `3 ∣ n` and `5 ∣ n` on the remaining `a % 16 ∈ {2, 6}` branch (`H1`), and `3 ∣ n` on the remaining `(z = 17, a % 8 = 4)` branch (`H2`). -/

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts three_dvd_two_pow_add_one five_dvd_two_pow_add_one kernel_balance_one
   master_gen mersenne_bound zleaf_bound fiber_bound two_pow_of_no_odd_prime
   two_pow_mul_pow_of_odd_primes_eq one_add_le_B B_anti B_nonneg exists_prime_mod3
   two_dvd_of_isUnitaryPerfect prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem two_pow_mul_odd_mod (r s : ℕ) : 2 ^ r * (2 * s + 1) % 2 ^ (r + 1) = 2 ^ r := by
  have h : 2 ^ r * (2 * s + 1) = 2 ^ (r + 1) * s + 2 ^ r := by ring
  rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]

private theorem kk_le {z e a b : ℕ} (ha : 1 ≤ a) (hz : a ≤ z) (he : b ≤ e) :
    (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) ≤ ((1 + a ^ b : ℕ) : ℚ) / ((a ^ b : ℕ) : ℚ) := by
  have hab : a ^ b ≤ z ^ e :=
    (Nat.pow_le_pow_left hz b).trans (Nat.pow_le_pow_right (by omega) he)
  have ha0 : 0 < a ^ b := pow_pos (by omega) b
  have hab' : ((a ^ b : ℕ) : ℚ) ≤ ((z ^ e : ℕ) : ℚ) := by exact_mod_cast hab
  have ha0' : (0 : ℚ) < ((a ^ b : ℕ) : ℚ) := by exact_mod_cast ha0
  rw [div_le_div_iff₀ (lt_of_lt_of_le ha0' hab') ha0', Nat.cast_add, Nat.cast_add, Nat.cast_one]
  linarith

private theorem far_step {c N p : ℕ} {wp bc : ℚ} (hN : 2 ≤ N) (hNp : N ≤ p)
    (hwp : wp ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hw : (1 + 1 / (c : ℚ)) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ≤ bc) :
    (1 + 1 / (c : ℚ)) * wp ≤ bc :=
  (mul_le_mul_of_nonneg_left (hwp.trans (B_anti hN hNp)) (by positivity)).trans hw

private theorem table_close {m a0 : ℕ} {KK C Z KKb Zb : ℚ} (hm : a0 ≤ m)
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

private theorem zleaves_skip {z s : ℕ} (hz : z.Prime) (hz5 : 5 ≤ z)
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

private theorem nx13_103 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1) : 103 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 8 := by omega
  obtain rfl : p = 13 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private theorem fiber_split {u0 k0 q0 : ℕ} (hu : 3 ≤ u0) (hq0 : 2 ≤ q0) (S : Finset ℕ)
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

private theorem zleaves_one {z s q0 : ℕ} (hz : z.Prime) (hz5 : 5 ≤ z) (hq0 : 2 ≤ q0)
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

private theorem nx7_small {z p : ℕ} (hz : 11 ≤ z) (hp : p.Prime) (hd : 7 ∣ p + 1) (hsq : ¬ 7 * 7 ∣ p + 1)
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

private theorem b3_b7_master {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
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

private theorem b3_b7_close {m e z a0 : ℕ} {P : Finset ℕ} {b3 Zb : ℚ}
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

private theorem zleaves_11 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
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

private theorem zleaves_17 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 17) :
    ∏ x ∈ L.filter (fun x => 17 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((17 : ℚ) ^ 2 / ((17 : ℚ) ^ 2 - 3)) *
        (((2 ^ 1 * 17 : ℕ) : ℚ) / (((2 ^ 1 * 17 : ℕ) : ℚ) - 2)) :=
  zleaves_skip (z := 17) (s := 1) (by norm_num) (by norm_num)
    (fun k h1 h2 => by obtain rfl : k = 1 := (by omega); norm_num) hLp hleaf

private theorem zleaves_19 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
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

private theorem exists_fermat_prime {m : ℕ} (hm0 : m ≠ 0) (hme : Even m) :
    ∃ c k t : ℕ, c.Prime ∧ c ≠ 2 ∧ c % 3 = 2 ∧ c ∣ 2 ^ m + 1 ∧ 1 ≤ k ∧ c ∣ 2 ^ 2 ^ k + 1 ∧
      Odd t ∧ m = 2 ^ k * t := by
  obtain ⟨k, t, ht, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  have hk : 1 ≤ k := by
    by_contra hk0
    obtain rfl : k = 0 := by omega
    rw [pow_zero, one_mul] at hme
    exact (Nat.not_even_iff_odd.mpr ht) hme
  have hF : 2 ^ 2 ^ k + 1 ∣ 2 ^ (2 ^ k * t) + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow (2 ^ 2 ^ k) 1 ht
    rwa [one_pow, ← pow_mul] at h
  have hF3 : (2 ^ 2 ^ k + 1) % 3 = 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 : (2 : ℕ) ^ 2 ^ (j + 1) % 3 = 1 := by
      rw [pow_succ', pow_mul, Nat.pow_mod]
      norm_num
    omega
  obtain ⟨c, hc, hcF, hc3⟩ := exists_prime_mod3 (2 ^ 2 ^ k + 1) hF3
  have hc2 : c ≠ 2 := by
    rintro rfl
    exact absurd ((Nat.dvd_add_right (dvd_pow_self 2 (by positivity))).mp hcF) (by norm_num)
  exact ⟨c, k, t, hc, hc2, hc3, hcF.trans hF, hk, hcF, ht, rfl⟩

private theorem two_pow_succ_dvd_pred {z k : ℕ} (hz : z.Prime) (h : z ∣ 2 ^ 2 ^ k + 1) :
    2 ^ (k + 1) ∣ z - 1 := by
  have := Fact.mk hz
  have hz2 : z ≠ 2 := by
    rintro rfl
    exact absurd ((Nat.dvd_add_right (dvd_pow_self 2 (by positivity))).mp h) (by norm_num)
  have h1 : (2 : ZMod z) ^ 2 ^ k = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ 2 ^ k + 1) z).mpr h
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hne0 : (2 : ZMod z) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod z) = 0 := by exact_mod_cast h0
    exact hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 z).mp h0'))
  have hnot : ¬ (2 : ZMod z) ^ 2 ^ k = 1 := by
    rw [h1]
    intro h11
    apply hne0
    linear_combination (-1 : ZMod z) * h11
  have hfin : (2 : ZMod z) ^ 2 ^ (k + 1) = 1 := by
    rw [pow_succ, pow_mul, h1]
    norm_num
  have hord : orderOf (2 : ZMod z) = 2 ^ (k + 1) := orderOf_eq_prime_pow hnot hfin
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hne0

private theorem odd_bound_target {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hzmem : z ∈ ({11, 17, 19} : Finset ℕ))
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (ho : Odd (padicValNat 2 n)) :
    padicValNat 2 n ≤ 7 := by
  classical
  have hzcases : z = 11 ∨ z = 17 ∨ z = 19 := by simpa using hzmem
  have hz : z.Prime := by rcases hzcases with rfl | rfl | rfl <;> norm_num
  have hz11 : 11 ≤ z := by rcases hzcases with rfl | rfl | rfl <;> norm_num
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
  have hK : ∀ q : ℕ, q.Prime → q ∣ z ^ n.factorization z → q ∈ ({z} : Finset ℕ) := fun q hq hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨-, -, -, F4, -, -, -, -⟩ := facts hP hK E
  have no3 := F4 3 Nat.prime_three (by norm_num) (by simp; omega) (three_dvd_two_pow_add_one c)
  rcases hzcases with rfl | rfl | rfl
  · exact b3_b7_close hP hz hz11 E hm he2 (b3 := 4/3) (le_refl _) (by norm_num)
      (fun p hp hd => absurd hd (no3 p hp)) (fun L hLp hleaf => zleaves_11 hLp hleaf) (by norm_num)
  · exact b3_b7_close hP hz hz11 E hm he2 (b3 := 4/3) (le_refl _) (by norm_num)
      (fun p hp hd => absurd hd (no3 p hp)) (fun L hLp hleaf => zleaves_17 hLp hleaf) (by norm_num)
  · exact b3_b7_close hP hz hz11 E hm he2 (b3 := 4/3) (le_refl _) (by norm_num)
      (fun p hp hd => absurd hd (no3 p hp)) (fun L hLp hleaf => zleaves_19 hLp hleaf) (by norm_num)

private theorem four_dvd_2_20_false {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hzmem : z ∈ ({11, 17, 19} : Finset ℕ))
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (h20 : 2 ^ 20 ∣ padicValNat 2 n) :
    False := by
  classical
  have hzcases : z = 11 ∨ z = 17 ∨ z = 19 := by simpa using hzmem
  have hz : z.Prime := by rcases hzcases with rfl | rfl | rfl <;> norm_num
  have hz11 : 11 ≤ z := by rcases hzcases with rfl | rfl | rfl <;> norm_num
  have hz19 : z ≤ 19 := by rcases hzcases with rfl | rfl | rfl <;> norm_num
  have h2dvd := two_dvd_of_isUnitaryPerfect h
  have hm_pos : 1 ≤ padicValNat 2 n := by
    rw [← Nat.factorization_def n Nat.prime_two]
    exact (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mp h2dvd
  have hm0 : padicValNat 2 n ≠ 0 := by omega
  have hme : Even (padicValNat 2 n) :=
    even_iff_two_dvd.mpr ((show 2 ∣ 2 ^ 20 by norm_num).trans h20)
  obtain ⟨c, k, t, hc, hc2, hc3, hcm, hk, hcF, ht, hmt⟩ := exists_fermat_prime hm0 hme
  have h20k : 20 ≤ k := by
    have hcop : Nat.Coprime (2 ^ 20) t := (Nat.coprime_two_left.mpr ht).pow_left 20
    have hd20 : 2 ^ 20 ∣ 2 ^ k := hcop.dvd_of_dvd_mul_right (hmt ▸ h20)
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp hd20
  have hd := two_pow_succ_dvd_pred hc hcF
  have hc_ge : 2097153 ≤ c := by
    have h21 : 2 ^ 21 ∣ c - 1 := (pow_dvd_pow 2 (by omega : 21 ≤ k + 1)).trans hd
    have hc2' := hc.two_le
    have hle := Nat.le_of_dvd (by omega) h21
    norm_num at hle
    omega
  have hm20 : 20 ≤ padicValNat 2 n := by
    have hle := Nat.le_of_dvd (by omega) h20
    norm_num at hle
    omega
  have hcz : c ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    omega
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hz2 : z ≠ 2 := ((hS z).mpr rfl).2.1
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS z).mpr rfl).2.2
  have hK : ∀ q : ℕ, q.Prime → q ∣ z ^ n.factorization z → q ∈ ({z} : Finset ℕ) := fun q hq hqd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨-, F2, F3, -, -, -, -, -⟩ := facts hP hK E
  have hcP := F2 c hc hc2 hcz hcm
  have h3c : 3 ∣ c + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have hb3 : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), 3 ∣ p + 1 →
      (4 / 3 : ℚ) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ (4 / 3 : ℚ) * (2097154 / 2097152) := by
    intro p hp hdp
    have hpc := F3 3 Nat.prime_three (by norm_num) h3z p hp c hcP hdp h3c
    rw [hpc]
    have hB := B_anti (a := 2097153) (b := c) (by norm_num) hc_ge
    have e1 : (((2097153 : ℕ) : ℚ) + 1) / (((2097153 : ℕ) : ℚ) - 1) = 2097154 / 2097152 := by norm_num
    rw [e1] at hB
    exact mul_le_mul_of_nonneg_left hB (by norm_num)
  rcases hzcases with rfl | rfl | rfl
  · exact b3_b7_close hP hz hz11 E hm20 he2 (b3 := (4 / 3 : ℚ) * (2097154 / 2097152))
      (by norm_num) (by norm_num) hb3 (fun L hLp hleaf => zleaves_11 hLp hleaf) (by norm_num)
  · exact b3_b7_close hP hz hz11 E hm20 he2 (b3 := (4 / 3 : ℚ) * (2097154 / 2097152))
      (by norm_num) (by norm_num) hb3 (fun L hLp hleaf => zleaves_17 hLp hleaf) (by norm_num)
  · exact b3_b7_close hP hz hz11 E hm20 he2 (b3 := (4 / 3 : ℚ) * (2097154 / 2097152))
      (by norm_num) (by norm_num) hb3 (fun L hLp hleaf => zleaves_19 hLp hleaf) (by norm_num)

private theorem z11_a8_false {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) (h8 : padicValNat 2 n % 16 = 8) :
    False := by
  classical
  have hz : Nat.Prime 11 := by norm_num
  have hm8 : 8 ≤ padicValNat 2 n := by omega
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hz2 : (11 : ℕ) ≠ 2 := by norm_num
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 11 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 11).mpr rfl).2.2
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ n.factorization 11 → q ∈ ({11} : Finset ℕ) := fun q hq hqd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨-, F2, F3, -, -, -, -, -⟩ := facts hP hK E
  have ha_eq : padicValNat 2 n = 8 * (2 * (padicValNat 2 n / 16) + 1) := by omega
  have h257_dvd : 257 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [ha_eq, pow_mul]
    have hdiv := Odd.nat_add_dvd_pow_add_pow (2 ^ 8) 1 ⟨padicValNat 2 n / 16, rfl⟩
    simpa [one_pow] using hdiv
  have hcP := F2 257 (by norm_num) (by norm_num) (by decide) h257_dvd
  have h3c : 3 ∣ 257 + 1 := by decide
  have hb3 : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ)),
      3 ∣ p + 1 → (4 / 3 : ℚ) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ 43 / 32 := by
    intro p hp hdp
    have hpc := F3 3 Nat.prime_three (by norm_num) (by decide) p hp 257 hcP hdp h3c
    rw [hpc]
    norm_num
  exact b3_b7_close hP hz (by norm_num) E hm8 he2 (b3 := 43 / 32)
    (by norm_num) (by norm_num) hb3 (fun L hLp hleaf => zleaves_11 hLp hleaf) (by norm_num)

private theorem aurif_identity (v : ℕ) :
    4 * (v + 1) ^ 4 + 1 = (2 * v * v + 2 * v + 1) * (2 * v * v + 6 * v + 5) := by
  ring

private theorem two_pow_four_mul_add_two (k : ℕ) : 2 ^ (4 * k + 2) = 4 * (2 ^ k) ^ 4 := by
  rw [pow_add, mul_comm 4 k, pow_mul]
  ring

private theorem not_eleven_dvd_minus (v : ℕ) : ¬ 11 ∣ 2 * v * v + 2 * v + 1 := by
  intro h
  have h' : ((2 * v * v + 2 * v + 1 : ℕ) : ZMod 11) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h'
  generalize (v : ZMod 11) = x at h'
  revert x; decide

private theorem not_eleven_dvd_plus (v : ℕ) : ¬ 11 ∣ 2 * v * v + 6 * v + 5 := by
  intro h
  have h' : ((2 * v * v + 6 * v + 5 : ℕ) : ZMod 11) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h'
  generalize (v : ZMod 11) = x at h'
  revert x; decide

private theorem not_nineteen_dvd_minus (v : ℕ) : ¬ 19 ∣ 2 * v * v + 2 * v + 1 := by
  intro h
  have h' : ((2 * v * v + 2 * v + 1 : ℕ) : ZMod 19) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h'
  generalize (v : ZMod 19) = x at h'
  revert x; decide

private theorem not_nineteen_dvd_plus (v : ℕ) : ¬ 19 ∣ 2 * v * v + 6 * v + 5 := by
  intro h
  have h' : ((2 * v * v + 6 * v + 5 : ℕ) : ZMod 19) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h'
  generalize (v : ZMod 19) = x at h'
  revert x; decide

private theorem not_seventeen_dvd_two_pow_add_one {a : ℕ} (ha : a % 4 = 2) :
    ¬ 17 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 2 := ⟨a / 4, by omega⟩
  rw [pow_add, pow_mul]
  intro h
  have h' : (((2 ^ 4 : ℕ) ^ k * 2 ^ 2 + 1 : ℕ) : ZMod 17) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h'
  have h16 : (16 : ZMod 17) = -1 := by decide
  rw [h16] at h'
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have : (-1 : ZMod 17) ^ (t + t) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [this] at h'
    revert h'; decide
  · have : (-1 : ZMod 17) ^ (2 * t + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [this] at h'
    revert h'; decide

private theorem two_pow_mod_fifteen_two (k : ℕ) (hk : k % 4 = 2) : 2 ^ k % 15 = 4 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 4 * j + 2 := ⟨k / 4, by omega⟩
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

private theorem two_pow_mod_fifteen_three (k : ℕ) (hk : k % 4 = 3) : 2 ^ k % 15 = 8 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 4 * j + 3 := ⟨k / 4, by omega⟩
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

private theorem plus_mod_fifteen (v : ℕ) (hv : v % 15 = 3) : (2 * v * v + 6 * v + 5) % 15 = 11 := by
  obtain ⟨t, rfl⟩ : ∃ t, v = 15 * t + 3 := ⟨v / 15, by omega⟩
  have e : 2 * (15 * t + 3) * (15 * t + 3) + 6 * (15 * t + 3) + 5
      = 11 + 15 * (30 * t * t + 18 * t + 2) := by ring
  rw [e, Nat.add_mul_mod_self_left]

private theorem minus_mod_fifteen (v : ℕ) (hv : v % 15 = 7) : (2 * v * v + 2 * v + 1) % 15 = 8 := by
  obtain ⟨t, rfl⟩ : ∃ t, v = 15 * t + 7 := ⟨v / 15, by omega⟩
  have e : 2 * (15 * t + 7) * (15 * t + 7) + 2 * (15 * t + 7) + 1
      = 8 + 15 * (30 * t * t + 30 * t + 7) := by ring
  rw [e, Nat.add_mul_mod_self_left]

private theorem no_bad_factor {n z F : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hzmem : z ∈ ({11, 17, 19} : Finset ℕ))
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hm : padicValNat 2 n % 4 = 2) (hF : F ∣ 2 ^ padicValNat 2 n + 1)
    (hF3 : F % 3 = 2) (hFz : ¬ z ∣ F) (hF5 : ¬ 5 ∣ F) : False := by
  classical
  have hzlist : z = 11 ∨ z = 17 ∨ z = 19 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hzmem
  have hz : z.Prime := by rcases hzlist with rfl | rfl | rfl <;> norm_num
  have hz2 : z ≠ 2 := by omega
  have hz3 : z ≠ 3 := by omega
  have hz5 : z ≠ 5 := by omega
  obtain ⟨hzn, hsimp⟩ := simple_of_unique_repeated hn.2.ne' hu
  have hzf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({z} : Finset ℕ))
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzf hz2 hsimp
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change (2 ^ n.factorization 2 + 1) * (1 + z ^ n.factorization z) *
      ∏ p ∈ P, (p + 1) = 2 ^ (n.factorization 2 + 1) *
      z ^ n.factorization z * ∏ p ∈ P, p at E
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK := prime_dvd_prime_pow (e := n.factorization z) hz
  obtain ⟨_, seed, uniq, _, _, _, _, _⟩ := facts hP hK E
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by simp [hz3.symm]
  have h5z : (5 : ℕ) ∉ ({z} : Finset ℕ) := by simp [hz5.symm]
  have h5P := seed 5 (by decide) (by decide) h5z (five_dvd_two_pow_add_one hm)
  obtain ⟨c, hc, hcF, hc3⟩ := exists_prime_mod3 F hF3
  have hc2 : c ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ padicValNat 2 n + 1 := hcF.trans hF
    have h2' : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    omega
  have hcz : c ∉ ({z} : Finset ℕ) := by
    intro h
    rw [Finset.mem_singleton.mp h] at hcF
    exact hFz hcF
  have hcP := seed c hc hc2 hcz (hcF.trans hF)
  have hc5 : c = 5 := uniq 3 (by decide) (by decide) h3z c hcP 5 h5P (by omega) (by decide)
  rw [hc5] at hcF
  exact hF5 hcF

private theorem auri_bad_false {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hzmem : z ∈ ({11, 17, 19} : Finset ℕ))
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (_ha_ge : 10 ≤ padicValNat 2 n)
    (ha_mod : padicValNat 2 n % 16 = 10 ∨ padicValNat 2 n % 16 = 14) : False := by
  have hzlist : z = 11 ∨ z = 17 ∨ z = 19 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hzmem
  have hm : padicValNat 2 n % 4 = 2 := by omega
  obtain ⟨k, hk⟩ : ∃ k, padicValNat 2 n = 4 * k + 2 := ⟨padicValNat 2 n / 4, by omega⟩
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  obtain ⟨v, hv⟩ : ∃ v, 2 ^ k = v + 1 := ⟨2 ^ k - 1, by omega⟩
  have hfac : 2 ^ padicValNat 2 n + 1 = (2 * v * v + 2 * v + 1) * (2 * v * v + 6 * v + 5) := by
    rw [hk, two_pow_four_mul_add_two, hv, aurif_identity]
  rcases ha_mod with h16 | h16
  · have hk4 : k % 4 = 2 := by omega
    have h15 := two_pow_mod_fifteen_two k hk4
    have hv15 : v % 15 = 3 := by omega
    have hM := plus_mod_fifteen v hv15
    have hF : 2 * v * v + 6 * v + 5 ∣ 2 ^ padicValNat 2 n + 1 := by
      rw [hfac]
      exact dvd_mul_left _ _
    have hFz : ¬ z ∣ 2 * v * v + 6 * v + 5 := by
      rcases hzlist with rfl | rfl | rfl
      · exact not_eleven_dvd_plus v
      · exact fun d => not_seventeen_dvd_two_pow_add_one hm (d.trans hF)
      · exact not_nineteen_dvd_plus v
    exact no_bad_factor h hzmem hS hm hF (by omega) hFz (by omega)
  · have hk4 : k % 4 = 3 := by omega
    have h15 := two_pow_mod_fifteen_three k hk4
    have hv15 : v % 15 = 7 := by omega
    have hL := minus_mod_fifteen v hv15
    have hF : 2 * v * v + 2 * v + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
      rw [hfac]
      exact dvd_mul_right _ _
    have hFz : ¬ z ∣ 2 * v * v + 2 * v + 1 := by
      rcases hzlist with rfl | rfl | rfl
      · exact not_eleven_dvd_minus v
      · exact fun d => not_seventeen_dvd_two_pow_add_one hm (d.trans hF)
      · exact not_nineteen_dvd_minus v
    exact no_bad_factor h hzmem hS hm hF (by omega) hFz (by omega)

private theorem setup5_div {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hzmem : z ∈ ({11, 17, 19} : Finset ℕ))
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hm : padicValNat 2 n % 4 = 2) : 3 ∣ n ∧ 5 ∣ n := by
  classical
  have hz : z.Prime := ((hS z).mpr rfl).1
  have hz2 : z ≠ 2 := ((hS z).mpr rfl).2.1
  have hzlist : z = 11 ∨ z = 17 ∨ z = 19 := by simpa using hzmem
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) :=
    prime_dvd_prime_pow hz
  obtain ⟨F1, F2, -, -, -, -, -, -⟩ := facts hP hK E
  have h5z : (5 : ℕ) ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    rcases hzlist with rfl | rfl | rfl <;> decide
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    rcases hzlist with rfl | rfl | rfl <;> decide
  have h5P : 5 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) :=
    F2 5 (by norm_num) (by decide) h5z (five_dvd_two_pow_add_one hm)
  have h3P : 3 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) :=
    F1 3 Nat.prime_three (by decide) h3z 5 h5P (by decide)
  have hdvd : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p ∣ n :=
    fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  exact ⟨hdvd 3 h3P, hdvd 5 h5P⟩

private theorem z17_a4_three_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (_hm : padicValNat 2 n % 8 = 4) (h36 : 36 ≤ padicValNat 2 n) : 3 ∣ n := by
  classical
  by_contra h3n
  have hz : Nat.Prime 17 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  set a := padicValNat 2 n
  set e := n.factorization 17
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
  have h3P : 3 ∉ P := fun hmem =>
    h3n (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hmem).1))
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) :=
    prime_dvd_prime_pow hz
  let β : ℕ → ℚ := fun x => if x = 3 then 1 else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hβ3 : β 3 = 1 := by simp [β]
  have hβ_ne3 : ∀ x : ℕ, x ≠ 3 → β x = ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => by simp [β, hx]
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp3 : p ≠ 3 := fun h3 => h3P (h3 ▸ hp)
    rw [hβ_ne3 p hp3]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({17} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p _ c hc _ _ hne
    have hc3 : c ≠ 3 := fun h3 => h3P (h3 ▸ hc)
    exact absurd (hβ_ne3 c hc3) hne
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (pow_pos hz.pos e) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 17 := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hBq : ∀ x ∈ L, β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hBd x (hLP hx)).2
  have h7 : β 7 = 4 / 3 := by rw [hβ_ne3 7 (by decide)]; norm_num
  have h31 : β 31 = 16 / 15 := by rw [hβ_ne3 31 (by decide)]; norm_num
  have h127 : β 127 = 64 / 63 := by rw [hβ_ne3 127 (by decide)]; norm_num
  have hM : ∏ x ∈ L.filter (fun x => ¬ 17 ∣ x + 1), β x ≤
      1 * (4 / 3) * (16 / 15) * (64 / 63) * (2048 / 2047) := by
    have hM' := mersenne_bound β (L.filter (fun x => ¬ 17 ∣ x + 1))
      (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hx17⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hx17 (hleaf x hxL c hc h2 hd ▸ hd)))
      (fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1, hBq x (Finset.mem_filter.mp hx).1⟩)
      (by rw [hβ3, h7, h31, h127]; norm_num)
    rw [hβ3, h7, h31, h127] at hM'
    exact hM'
  have h17pow : ∀ k : ℕ, ¬ 17 ∣ 2 ^ k := fun k hd => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd)
    omega
  have hZ : ∏ x ∈ L.filter (fun x => 17 ∣ x + 1), β x ≤ (17 : ℚ) / 14 := by
    have hZ1 : ∏ x ∈ L.filter (fun x => 17 ∣ x + 1), β x ≤
        ∏ x ∈ L.filter (fun x => 17 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
        (fun x hx => hBq x (Finset.mem_filter.mp hx).1)
    have hZ2 := zleaf_bound (z := 17) (by norm_num) 1 (le_refl 1)
      (L.filter (fun x => 17 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxL, hx17⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 17) (by omega)
          (hleaf x hxL)
        refine ⟨k, j, ?_, ?_, hkj⟩
        · by_contra hk0
          have hk : k = 0 := by omega
          subst hk
          have hodd : Odd x := (hP x (hLP hxL)).1.odd_of_ne_two (hP x (hLP hxL)).2
          have h17o : Odd (17 ^ j) := Odd.pow (by decide)
          rw [pow_zero, one_mul] at hkj
          rw [← hkj] at h17o
          rcases hodd with ⟨u, hu⟩
          rcases h17o with ⟨v, hv⟩
          omega
        · by_contra hj0
          have hj : j = 0 := by omega
          subst hj
          rw [pow_zero, mul_one] at hkj
          rw [hkj] at hx17
          exact h17pow k hx17)
    exact (hZ1.trans hZ2).trans (by norm_num)
  have hprod : ∏ x ∈ L, β x ≤
      (1 * (4 / 3) * (16 / 15) * (64 / 63) * (2048 / 2047)) * ((17 : ℚ) / 14) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 17 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (by norm_num)
  have he2 : 2 ≤ e := (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 17).mpr rfl).2.2
  have ha : (1 + 1 / (2 : ℚ) ^ a) ≤ 1 + 1 / (2 : ℚ) ^ 36 := by
    have hpow : (2 : ℚ) ^ 36 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) h36
    have := one_div_le_one_div_of_le (by positivity) hpow
    linarith
  have hKK : (((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ)) ≤ 290 / 289 := by
    have hpow : (289 : ℕ) ≤ 17 ^ e := by
      calc 289 = 17 ^ 2 := by norm_num
        _ ≤ 17 ^ e := Nat.pow_le_pow_right (by norm_num) he2
    have hpow' : (289 : ℚ) ≤ ((17 ^ e : ℕ) : ℚ) := by exact_mod_cast hpow
    rw [div_le_div_iff₀ (by exact_mod_cast pow_pos hz.pos e) (by norm_num)]
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hfac : (1 + 1 / (2 : ℚ) ^ a) * (((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ)) ≤
      (1 + 1 / (2 : ℚ) ^ 36) * (290 / 289) :=
    mul_le_mul ha hKK (by positivity) (by positivity)
  have htot : (1 + 1 / (2 : ℚ) ^ a) * (((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ)) *
      ∏ x ∈ L, β x ≤
      (1 + 1 / (2 : ℚ) ^ 36) * (290 / 289) *
        ((1 * (4 / 3) * (16 / 15) * (64 / 63) * (2048 / 2047)) * ((17 : ℚ) / 14)) :=
    mul_le_mul hfac hprod (Finset.prod_nonneg fun x hx => (hpos x hx).le) (by positivity)
  have hlt : (1 + 1 / (2 : ℚ) ^ 36) * (290 / 289) *
      ((1 * (4 / 3) * (16 / 15) * (64 / 63) * (2048 / 2047)) * ((17 : ℚ) / 14)) < 2 := by
    norm_num
  linarith

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({11, 17, 19} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + z ^ n.factorization z → q % 3 = 1) →
    (z = 11 → Even (n.factorization z) ∧ n.factorization z % 16 ≠ 8 ∧
      n.factorization z % 32 ≠ 16 ∧ n.factorization z % 64 ≠ 32 ∧ n.factorization z % 65536 ≠ 32768) →
    (z = 17 → 256 ∣ n.factorization z ∧ n.factorization z % 16384 ≠ 8192) →
    (z = 19 → 4096 ∣ n.factorization z ∧ n.factorization z % 32768 ≠ 16384) →
    32 ≤ padicValNat 2 n →
    (padicValNat 2 n % 16 = 2 ∨ padicValNat 2 n % 16 = 6) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 17 ^ n.factorization 17 → q % 3 = 1) →
    256 ∣ n.factorization 17 → n.factorization 17 % 16384 ≠ 8192 →
    36 ≤ padicValNat 2 n → padicValNat 2 n % 8 = 4 →
    3 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R2.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max 35 (max A1 A2), ?_⟩
  intro n hn z hzmem hS _ _ _ _ _ _ h20 h28 h8 h16 h4096 hr hgood hz11 hz17 hz19
  by_cases ha35 : padicValNat 2 n ≤ 35
  · exact ha35.trans (le_max_left _ _)
  have ha36 : 36 ≤ padicValNat 2 n := by omega
  rcases (by omega : padicValNat 2 n % 2 = 1 ∨ padicValNat 2 n % 4 = 2 ∨ padicValNat 2 n % 4 = 0) with
      hodd | h2mod4 | h4dvd
  · have hle := odd_bound_target hn hzmem hS (Nat.odd_iff.mpr hodd)
    omega
  · rcases (by omega : padicValNat 2 n % 16 = 10 ∨ padicValNat 2 n % 16 = 14 ∨
        (padicValNat 2 n % 16 = 2 ∨ padicValNat 2 n % 16 = 6)) with h10 | h14 | hmod16
    · exact False.elim (auri_bad_false hn hzmem hS (by omega) (Or.inl h10))
    · exact False.elim (auri_bad_false hn hzmem hS (by omega) (Or.inr h14))
    · obtain ⟨h3dvd, h5dvd⟩ := setup5_div hn hzmem hS h2mod4
      have hzne29 : z ≠ 29 := by
        have : z = 11 ∨ z = 17 ∨ z = 19 := by simpa using hzmem
        omega
      have hbound := hA1 n hn z hzmem hS hgood hz11 hz17 hz19 (by omega) hmod16 h20 (h28 hzne29) h3dvd h5dvd
      exact hbound.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have ha0 : padicValNat 2 n ≠ 0 := by omega
    obtain ⟨k, t, ht, hmt⟩ := Nat.exists_eq_two_pow_mul_odd ha0
    have hk2 : 2 ≤ k := by
      by_contra hklt
      have hk_cases : k = 0 ∨ k = 1 := by omega
      obtain ⟨s, rfl⟩ := ht
      rcases hk_cases with rfl | rfl <;> omega
    by_cases hk20 : 20 ≤ k
    · have h20dvd : 2 ^ 20 ∣ padicValNat 2 n := by
        rw [hmt]
        exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hk20) t
      exact False.elim (four_dvd_2_20_false hn hzmem hS h20dvd)
    have hk_lt : k < 20 := by omega
    obtain ⟨s, rfl⟩ := ht
    have hmod : padicValNat 2 n % 2 ^ (k + 1) = 2 ^ k := by
      rw [hmt]
      exact two_pow_mul_odd_mod k s
    have hzcases : z = 11 ∨ z = 17 ∨ z = 19 := by simpa using hzmem
    have hz43 : z ≠ 43 := by omega
    have hz257 : z ≠ 257 := by omega
    have hz743 : z ≠ 743 := by omega
    interval_cases k
    · have h17 : z = 17 := by
        by_contra hne
        exact h8 hne (by simpa using hmod)
      subst h17
      have h3dvd := z17_a4_three_dvd hn hS (by simpa using hmod) ha36
      obtain ⟨h17_256, h17_neq⟩ := hz17 rfl
      have hbound := hA2 n hn hS hgood h17_256 h17_neq ha36 (by simpa using hmod) h3dvd
      exact hbound.trans ((le_max_right _ _).trans (le_max_right _ _))
    · have h11 : z = 11 := by
        by_contra hne
        exact h16 hne hz43 hz257 (by simpa using hmod)
      subst h11
      exact False.elim (z11_a8_false hn hS (by simpa using hmod))
    · exact False.elim (hr 4 (by decide) hmod)
    · exact False.elim (hr 5 (by decide) hmod)
    · exact False.elim (hr 6 (by decide) hmod)
    · exact False.elim (hr 7 (by decide) hmod)
    · exact False.elim (hr 8 (by decide) hmod)
    · exact False.elim (hr 9 (by decide) hmod)
    · exact False.elim (hr 10 (by decide) hmod)
    · exact False.elim (h4096 hz743 (by simpa using hmod))
    · exact False.elim (hr 12 (by decide) hmod)
    · exact False.elim (hr 13 (by decide) hmod)
    · exact False.elim (hr 14 (by decide) hmod)
    · exact False.elim (hr 15 (by decide) hmod)
    · exact False.elim (hr 16 (by decide) hmod)
    · exact False.elim (hr 17 (by decide) hmod)
    · exact False.elim (hr 18 (by decide) hmod)
    · exact False.elim (hr 19 (by decide) hmod)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R2_H2_R1
