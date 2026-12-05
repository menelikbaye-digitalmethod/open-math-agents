import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R2.H1
-- Proves padicValNat 2 n <= 31 when the unique repeated odd prime factor z of n is 7 or 31.
-- Adapts the weighted-path and Fermat-factor exclusion lemmas of @aroth01 and @adammcarter
-- from merged parent/sibling files, together with direct elimination of e = 2 when a % 4 = 2.

namespace OMA.P_Erdos1052_Core7_31

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one kernel_balance_one
  master_gen mersenne_bound zleaf_bound fiber_bound two_pow_of_no_odd_prime
  two_pow_mul_pow_of_odd_primes_eq one_add_le_B B_anti B_nonneg zmod_ne_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated H2_two_adic_classes)

theorem o25_list_prod_mod_three_eq_one : ∀ l : List ℕ, (∀ p ∈ l, p % 3 = 1) → l.prod % 3 = 1
  | [], _ => by simp
  | p :: l, h => by
    have hp := h p (by simp)
    have hl := o25_list_prod_mod_three_eq_one l (fun q hq => h q (by simp [hq]))
    rw [List.prod_cons, Nat.mul_mod, hp, hl]
/-- A number that is `2` mod `3` has a prime factor that is `2` mod `3`. -/
theorem o25_exists_prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ r, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  by_contra hcon
  push Not at hcon
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have key := o25_list_prod_mod_three_eq_one n.primeFactorsList (fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    have h2 := hcon p hpp hd
    have h0 : p % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans hd
      omega
    omega)
  rw [Nat.prod_primeFactorsList hn0] at key
  omega
/-- For `m` even and positive, some prime `c = 2 (mod 3)` divides `2 ^ m + 1`: a prime factor of the Fermat
number `2 ^ 2 ^ k + 1`, where `2 ^ k` is the exact power of `2` in `m` (`m = 2 ^ k * t`, `t` odd). -/
theorem exists_fermat_prime {m : ℕ} (hm0 : m ≠ 0) (hme : Even m) :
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
  obtain ⟨c, hc, hcF, hc3⟩ := o25_exists_prime_two_mod_three hF3
  have hc2 : c ≠ 2 := by
    rintro rfl
    exact absurd ((Nat.dvd_add_right (dvd_pow_self 2 (by positivity))).mp hcF) (by norm_num)
  exact ⟨c, k, t, hc, hc2, hc3, hcF.trans hF, hk, hcF, ht, rfl⟩
/-- A prime factor of the Fermat number `2 ^ 2 ^ k + 1` is `1` modulo `2 ^ (k + 1)`. -/
theorem two_pow_succ_dvd_pred {z k : ℕ} (hz : z.Prime) (h : z ∣ 2 ^ 2 ^ k + 1) :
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
/-- `2 ^ r * (2 s + 1)` is `2 ^ r` modulo `2 ^ (r + 1)`. -/
theorem two_pow_mul_odd_mod (r s : ℕ) : 2 ^ r * (2 * s + 1) % 2 ^ (r + 1) = 2 ^ r := by
  have h : 2 ^ r * (2 * s + 1) = 2 ^ (r + 1) * s + 2 ^ r := by ring
  rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]
/-- If `4 ∣ m` and the exact power of `2` in `m` is none of `2 ^ 2, ..., 2 ^ 10`, it is at least `2 ^ 11`. -/
theorem v2_large {m k t : ℕ} (ht : Odd t) (hm : m = 2 ^ k * t) (h4 : m % 4 = 0)
    (h8 : m % 8 ≠ 4) (h16 : m % 16 ≠ 8) (h32 : m % 32 ≠ 16) (h64 : m % 64 ≠ 32)
    (h128 : m % 128 ≠ 64) (h256 : m % 256 ≠ 128) (h512 : m % 512 ≠ 256) (h1024 : m % 1024 ≠ 512)
    (h2048 : m % 2048 ≠ 1024) : 11 ≤ k := by
  obtain ⟨s, rfl⟩ := ht
  have key := two_pow_mul_odd_mod k s
  rw [← hm] at key
  by_contra hk
  have hk' : k < 11 := by omega
  clear hk hm
  interval_cases k
  · have h2 : m % 2 = 1 := by simpa using key
    have h := Nat.mod_mod_of_dvd m (show 2 ∣ 4 by norm_num)
    rw [h4, h2] at h
    exact absurd h (by norm_num)
  · have h2 : m % 4 = 2 := by simpa using key
    rw [h4] at h2
    exact absurd h2 (by norm_num)
  · exact h8 (by simpa using key)
  · exact h16 (by simpa using key)
  · exact h32 (by simpa using key)
  · exact h64 (by simpa using key)
  · exact h128 (by simpa using key)
  · exact h256 (by simpa using key)
  · exact h512 (by simpa using key)
  · exact h1024 (by simpa using key)
  · exact h2048 (by simpa using key)
/-- `(1 + z ^ e) / z ^ e` decreases in `z` and `e`. -/
theorem kk_le {z e a b : ℕ} (ha : 1 ≤ a) (hz : a ≤ z) (he : b ≤ e) :
    (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) ≤ ((1 + a ^ b : ℕ) : ℚ) / ((a ^ b : ℕ) : ℚ) := by
  have hab : a ^ b ≤ z ^ e :=
    (Nat.pow_le_pow_left hz b).trans (Nat.pow_le_pow_right (by omega) he)
  have ha0 : 0 < a ^ b := pow_pos (by omega) b
  have hab' : ((a ^ b : ℕ) : ℚ) ≤ ((z ^ e : ℕ) : ℚ) := by exact_mod_cast hab
  have ha0' : (0 : ℚ) < ((a ^ b : ℕ) : ℚ) := by exact_mod_cast ha0
  rw [div_le_div_iff₀ (lt_of_lt_of_le ha0' hab') ha0', Nat.cast_add, Nat.cast_add, Nat.cast_one]
  linarith
/-- The weights argument when `3` is pinned: some simple prime `q ≥ 4097` has `3 ∣ q + 1`. The weight of `3`
is `(4/3)(4098/4096)`; `7` and `31` have the weights `b7`, `b31`, which may be below the default when the
prime is not simple or has no consumer. -/
theorem pinned_master {m e z q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hz5 : 5 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hqP : q ∈ P) (h3q : 3 ∣ q + 1) (hq : 4097 ≤ q) (b7 b31 : ℚ)
    (h7 : 1 ≤ b7 ∧ (7 ∈ P → 8 / 7 ≤ b7 ∧ b7 ≤ 4 / 3 ∧ (b7 ≠ 4 / 3 → ∀ p ∈ P, ¬ 7 ∣ p + 1)))
    (h31 : 1 ≤ b31 ∧
      (31 ∈ P → 32 / 31 ≤ b31 ∧ b31 ≤ 16 / 15 ∧ (b31 ≠ 16 / 15 → ∀ p ∈ P, ¬ 31 ∣ p + 1))) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
        ((4 / 3 * (4098 / 4096) * b7 * b31 * (64 / 63) * (2048 / 2047)) *
          ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, -, F3, -, -, -, -, -⟩ := facts hP hK E
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    omega
  obtain ⟨β, hβ3, hβ7, hβ31, hβ⟩ : ∃ β : ℕ → ℚ, β 3 = 4 / 3 * (4098 / 4096) ∧ β 7 = b7 ∧
      β 31 = b31 ∧ ∀ x : ℕ, x ≠ 3 → x ≠ 7 → x ≠ 31 → β x = ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
    ⟨fun x => if x = 3 then 4 / 3 * (4098 / 4096) else if x = 7 then b7 else if x = 31 then b31
      else ((x : ℚ) + 1) / ((x : ℚ) - 1), by simp, by simp, by simp,
      fun x h1 h2 h3 => by simp [h1, h2, h3]⟩
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases h1 : p = 3
    · subst h1
      rw [hβ3]
      norm_num
    by_cases h2 : p = 7
    · subst h2
      obtain ⟨hlo, hhi, -⟩ := h7.2 hp
      rw [hβ7]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases h3 : p = 31
    · subst h3
      obtain ⟨hlo, hhi, -⟩ := h31.2 hp
      rw [hβ31]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    rw [hβ p h1 h2 h3]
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
    · have hpq : p = q := F3 3 Nat.prime_three (by norm_num) h3z p hp q hqP hd h3q
      rw [hpq, hβ q (by omega) (by omega) (by omega), hβ3]
      have hB := B_anti (a := 4097) (b := q) (by norm_num) hq
      have e1 : (((4097 : ℕ) : ℚ) + 1) / (((4097 : ℕ) : ℚ) - 1) = 4098 / 4096 := by norm_num
      have e2 : (1 + 1 / ((3 : ℕ) : ℚ)) = 4 / 3 := by norm_num
      rw [e1] at hB
      rw [e2]
      exact mul_le_mul_of_nonneg_left hB (by norm_num)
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
  have hM0 : (0 : ℚ) ≤ ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β x :=
    Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le
  have hZ0 : (0 : ℚ) ≤ ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_nonneg fun x hx =>
      B_nonneg (hP x (hLP (Finset.mem_filter.mp hx).1)).1.one_lt.le
  have hX : ∏ x ∈ L, β x ≤ (4 / 3 * (4098 / 4096) * b7 * b31 * (64 / 63) * (2048 / 2047)) *
      ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (by
        have := h7.1
        have := h31.1
        positivity)
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
/-- The leaves `x` with `x + 1 = 2 ^ k * z ^ j`, `j ≥ 1`, weigh at most `z^2/(z^2-3) * z/(z-2)`. -/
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
/-- Numeric end of a pinned weights argument. -/
theorem pinned_close {m : ℕ} {KK C Z KKb Zb : ℚ} (hm : 11 ≤ m)
    (hmain : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * KK * (C * Z))
    (hKK0 : 0 ≤ KK) (hKK : KK ≤ KKb) (hC : 0 ≤ C) (hZ0 : 0 ≤ Z) (hZ : Z ≤ Zb)
    (hnum : (1 + 1 / (2 : ℚ) ^ 11) * KKb * (C * Zb) < 2) : False := by
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 11 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * KK * (C * Z) ≤ (1 + 1 / (2 : ℚ) ^ 11) * KKb * (C * Zb) := by
    apply mul_le_mul _ (mul_le_mul_of_nonneg_left hZ hC) (mul_nonneg hC hZ0) _
    · exact mul_le_mul (by linarith) hKK hKK0 (by positivity)
    · exact mul_nonneg (by positivity) (hKK0.trans hKK)
  linarith
/-- The balance equation in rational form (the identity inside `master_gen`). -/
theorem balance_q {m K K' : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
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
/-- Simple primes whose product of `1 + 1/p` is at least `2` cannot all occur: the product over all simple
primes is below `2`. -/
theorem lower_kill {m e z : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (h2 : (2 : ℚ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ))) : False := by
  have hb := balance_q hP (pow_pos hz.pos e) E
  have hle : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hS (fun p _ => by positivity) (fun p _ _ => by
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith)
  have ht : (0 : ℚ) < 1 / (2 : ℚ) ^ m := by positivity
  have hzq : (0 : ℚ) < ((z ^ e : ℕ) : ℚ) := by exact_mod_cast pow_pos hz.pos e
  have hK : (1 : ℚ) ≤ ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) := by
    rw [le_div_iff₀ hzq, Nat.cast_add, Nat.cast_one]
    linarith
  have hP2 : (2 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := h2.trans hle
  have h3 : (1 + 1 / (2 : ℚ) ^ m) * 1 ≤
      (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) :=
    mul_le_mul_of_nonneg_left hK (by linarith)
  have h4 : (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) * 2 ≤
      (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
        ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    mul_le_mul_of_nonneg_left hP2 (by positivity)
  linarith
/-- `a = 2 (mod 4)`: `5` divides `2 ^ a + 1`. -/
theorem five_dvd_two_pow_add_one {m : ℕ} (hm : m % 4 = 2) : 5 ∣ 2 ^ m + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  have h : (2 ^ (4 * j + 2) + 1) % 5 = 0 := by
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  exact Nat.dvd_of_mod_eq_zero h
/-- `a = 2 (mod 4)`: `5` is a simple prime with source `2 ^ a + 1`, so no simple prime `p` has `5 ∣ p + 1`;
`3` is a simple prime and `5` is the only simple prime `p` with `3 ∣ p + 1`. -/
theorem setup5 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hz7 : 7 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) :
    3 ∈ P ∧ 5 ∈ P ∧ (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧ (∀ p ∈ P, 3 ∣ p + 1 → p = 5) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, F2, F3, F4, -, -, -, -⟩ := facts hP hK E
  have h5z : (5 : ℕ) ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    omega
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    omega
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one hm
  have h5P : 5 ∈ P := F2 5 (by norm_num) (by norm_num) h5z h5
  have h3P : 3 ∈ P := F1 3 Nat.prime_three (by norm_num) h3z 5 h5P (by norm_num)
  exact ⟨h3P, h5P, F4 5 (by norm_num) (by norm_num) h5z h5,
    fun p hp h3 => F3 3 Nat.prime_three (by norm_num) h3z p hp 5 h5P h3 (by norm_num)⟩
/-- Kept parents of `7` (least odd prime factor other than `z`, `z ≥ 17`): `13`, or at least `181`. -/
theorem nx7 {z p : ℕ} (hz : 17 ≤ z) (hp : p.Prime) (hd : 7 ∣ p + 1) (hsq : ¬ 7 * 7 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 7 ≤ c') :
    p = 13 ∨ 181 ≤ p := by
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h5z : (5 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 26 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) h3z (by decide); omega)
    | (have := hl 5 (by norm_num) (by norm_num) h5z (by decide); omega)
/-- Kept parents of `13`: `103`, or at least `883`. -/
theorem nx13 {z p : ℕ} (hz : 17 ≤ z) (hp : p.Prime) (hd : 13 ∣ p + 1) (hsq : ¬ 13 * 13 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 13 ≤ c') :
    p = 103 ∨ 883 ≤ p := by
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h7z : (7 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h11z : (11 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 68 := by omega
  obtain rfl : p = 13 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) h3z (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) h7z (by decide); omega)
    | (have := hl 11 (by norm_num) (by norm_num) h11z (by decide); omega)
/-- Kept parents of `31`: `61`, or at least `991`. -/
theorem nx31 {z p : ℕ} (hz : 17 ≤ z) (hp : p.Prime) (hd : 31 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 31 ≤ c') :
    p = 61 ∨ 991 ≤ p := by
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h5z : (5 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h7z : (7 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 32 := by omega
  obtain rfl : p = 31 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) h3z (by decide); omega)
    | (have := hl 5 (by norm_num) (by norm_num) h5z (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) h7z (by decide); omega)
/-- A prime `p` with `61 ∣ p + 1` is at least `487`. -/
theorem nx61 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1) : 487 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 8 := by omega
  obtain rfl : p = 61 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)
/-- Kept parents of `103` are at least `823`. -/
theorem nx103 {z p : ℕ} (hz : 17 ≤ z) (hp : p.Prime) (hd : 103 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 103 ≤ c') :
    823 ≤ p := by
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 8 := by omega
  obtain rfl : p = 103 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) h3z (by decide); omega)
/-- Kept parents of `127` are at least `4063`. -/
theorem nx127 {z p : ℕ} (hz : 17 ≤ z) (hp : p.Prime) (hd : 127 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 127 ≤ c') :
    4063 ≤ p := by
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h5z : (5 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h7z : (7 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h13z : (13 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 32 := by omega
  obtain rfl : p = 127 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) h3z (by decide); omega)
    | (have := hl 5 (by norm_num) (by norm_num) h5z (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) h7z (by decide); omega)
    | (have := hl 13 (by norm_num) (by norm_num) h13z (by decide); omega)
/-- One step of a weight chain: a kept parent `p ≥ N` of `c`. -/
theorem far_step {c N p : ℕ} {wp bc : ℚ} (hN : 2 ≤ N) (hNp : N ≤ p)
    (hwp : wp ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hw : (1 + 1 / (c : ℚ)) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ≤ bc) :
    (1 + 1 / (c : ℚ)) * wp ≤ bc :=
  (mul_le_mul_of_nonneg_left (hwp.trans (B_anti hN hNp)) (by positivity)).trans hw
/-- The weights argument for `a = 2 (mod 4)`: `5` is a simple prime without consumer and the only simple prime
`p` with `3 ∣ p + 1`, so `3` weighs `(4/3)(6/5) = 8/5`. The primes `7, 13, 31, 61, 103, 127` have weights
`b7, ..., b127`; each is `≥ 1`, and when the prime is simple its weight is the default `(c+1)/(c-1)`, or the
prime has no consumer, or its consumer is the next prime of the chain `7 ← 13 ← 103`, `31 ← 61`, or its kept
parents are large (`nx7`, `nx13`, `nx31`, `nx61`, `nx103`, `nx127`). -/
theorem table_master {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hz17 : 17 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hzP : z ∉ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (b7 b13 b31 b61 b103 b127 : ℚ)
    (h7 : 1 ≤ b7 ∧ (7 ∈ P → 8 / 7 ≤ b7 ∧ b7 ≤ 4 / 3 ∧ (b7 = 4 / 3 ∨ (∀ p ∈ P, ¬ 7 ∣ p + 1) ∨
      (13 ∈ P ∧ 8 / 7 * b13 ≤ b7) ∨ (13 ∉ P ∧ 8 / 7 * (182 / 180) ≤ b7))))
    (h13 : 1 ≤ b13 ∧ (13 ∈ P → 14 / 13 ≤ b13 ∧ b13 ≤ 7 / 6 ∧ (b13 = 7 / 6 ∨
      (∀ p ∈ P, ¬ 13 ∣ p + 1) ∨ (103 ∈ P ∧ 14 / 13 * b103 ≤ b13) ∨
      (103 ∉ P ∧ 14 / 13 * (884 / 882) ≤ b13))))
    (h31 : 1 ≤ b31 ∧ (31 ∈ P → 32 / 31 ≤ b31 ∧ b31 ≤ 16 / 15 ∧ (b31 = 16 / 15 ∨
      (∀ p ∈ P, ¬ 31 ∣ p + 1) ∨ (61 ∈ P ∧ 32 / 31 * b61 ≤ b31) ∨
      (61 ∉ P ∧ 32 / 31 * (992 / 990) ≤ b31))))
    (h61 : 1 ≤ b61 ∧ (61 ∈ P → 62 / 61 ≤ b61 ∧ b61 ≤ 31 / 30 ∧ (b61 = 31 / 30 ∨
      (∀ p ∈ P, ¬ 61 ∣ p + 1) ∨ 62 / 61 * (488 / 486) ≤ b61)))
    (h103 : 1 ≤ b103 ∧ (103 ∈ P → 104 / 103 ≤ b103 ∧ b103 ≤ 52 / 51 ∧ (b103 = 52 / 51 ∨
      (∀ p ∈ P, ¬ 103 ∣ p + 1) ∨ 104 / 103 * (824 / 822) ≤ b103)))
    (h127 : 1 ≤ b127 ∧ (127 ∈ P → 128 / 127 ≤ b127 ∧ b127 ≤ 64 / 63 ∧ (b127 = 64 / 63 ∨
      (∀ p ∈ P, ¬ 127 ∣ p + 1) ∨ 128 / 127 * (4064 / 4062) ≤ b127))) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
        ((8 / 5 * b7 * b31 * b127 * (2048 / 2047)) *
          ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({z} : Finset ℕ) := fun c hc => by
    rw [Finset.mem_singleton]
    rintro rfl
    exact hzP hc
  obtain ⟨β, hβ3, hβ5, hβ7, hβ13, hβ31, hβ61, hβ103, hβ127, hβ⟩ : ∃ β : ℕ → ℚ, β 3 = 8 / 5 ∧
      β 5 = 6 / 5 ∧ β 7 = b7 ∧ β 13 = b13 ∧ β 31 = b31 ∧ β 61 = b61 ∧ β 103 = b103 ∧ β 127 = b127 ∧
      ∀ x : ℕ, x ≠ 3 → x ≠ 5 → x ≠ 7 → x ≠ 13 → x ≠ 31 → x ≠ 61 → x ≠ 103 → x ≠ 127 →
        β x = ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
    ⟨fun x => if x = 3 then 8 / 5 else if x = 5 then 6 / 5 else if x = 7 then b7
      else if x = 13 then b13 else if x = 31 then b31 else if x = 61 then b61
      else if x = 103 then b103 else if x = 127 then b127 else ((x : ℚ) + 1) / ((x : ℚ) - 1),
      by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      fun x h1 h2 h3 h4 h5 h6 h7 h8 => by simp [h1, h2, h3, h4, h5, h6, h7, h8]⟩
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3
      rw [hβ3]
      norm_num
    by_cases e5 : p = 5
    · subst e5
      rw [hβ5]
      norm_num
    by_cases e7 : p = 7
    · subst e7
      obtain ⟨hlo, hhi, -⟩ := h7.2 hp
      rw [hβ7]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e13 : p = 13
    · subst e13
      obtain ⟨hlo, hhi, -⟩ := h13.2 hp
      rw [hβ13]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e31 : p = 31
    · subst e31
      obtain ⟨hlo, hhi, -⟩ := h31.2 hp
      rw [hβ31]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e61 : p = 61
    · subst e61
      obtain ⟨hlo, hhi, -⟩ := h61.2 hp
      rw [hβ61]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e103 : p = 103
    · subst e103
      obtain ⟨hlo, hhi, -⟩ := h103.2 hp
      rw [hβ103]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e127 : p = 127
    · subst e127
      obtain ⟨hlo, hhi, -⟩ := h127.2 hp
      rw [hβ127]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    rw [hβ p e3 e5 e7 e13 e31 e61 e103 e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hsp : ∀ c : ℕ, β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 13 ∨ c = 31 ∨ c = 61 ∨ c = 103 ∨ c = 127 := by
    intro c hc
    by_contra hcon
    push Not at hcon
    exact hc (hβ c hcon.1 hcon.2.1 hcon.2.2.1 hcon.2.2.2.1 hcon.2.2.2.2.1 hcon.2.2.2.2.2.1
      hcon.2.2.2.2.2.2.1 hcon.2.2.2.2.2.2.2)
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hwp := (hBd p hp).2
    rcases hsp c hne with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hp5 : p = 5 :=
        F3 3 Nat.prime_three (by norm_num) (hcz 3 hc) p hp 5 h5P hd (by norm_num)
      rw [hp5, hβ5, hβ3]
      norm_num
    · exact absurd hd (h5c p hp)
    · obtain ⟨-, -, hmenu⟩ := h7.2 hc
      rw [hβ7]
      rcases hmenu with heq | hcl | ⟨hnP, hw⟩ | ⟨hnn, hw⟩
      · exact absurd (by rw [hβ7, heq]; norm_num) hne
      · exact absurd hd (hcl p hp)
      · have hpn : p = 13 :=
          F3 7 (by norm_num) (by norm_num) (hcz 7 hc) p hp 13 hnP hd (by norm_num)
        rw [hpn, hβ13]
        refine le_trans (le_of_eq ?_) hw
        norm_num
      · rcases nx7 hz17 hpp hd (F6 7 (by norm_num) (by norm_num) (hcz 7 hc) p hp) hl with rfl | hfar
        · exact absurd hp hnn
        · exact far_step (c := 7) (N := 181) (by norm_num) hfar hwp
            (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h13.2 hc
      rw [hβ13]
      rcases hmenu with heq | hcl | ⟨hnP, hw⟩ | ⟨hnn, hw⟩
      · exact absurd (by rw [hβ13, heq]; norm_num) hne
      · exact absurd hd (hcl p hp)
      · have hpn : p = 103 :=
          F3 13 (by norm_num) (by norm_num) (hcz 13 hc) p hp 103 hnP hd (by norm_num)
        rw [hpn, hβ103]
        refine le_trans (le_of_eq ?_) hw
        norm_num
      · rcases nx13 hz17 hpp hd (F6 13 (by norm_num) (by norm_num) (hcz 13 hc) p hp) hl with rfl | hfar
        · exact absurd hp hnn
        · exact far_step (c := 13) (N := 883) (by norm_num) hfar hwp
            (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h31.2 hc
      rw [hβ31]
      rcases hmenu with heq | hcl | ⟨hnP, hw⟩ | ⟨hnn, hw⟩
      · exact absurd (by rw [hβ31, heq]; norm_num) hne
      · exact absurd hd (hcl p hp)
      · have hpn : p = 61 :=
          F3 31 (by norm_num) (by norm_num) (hcz 31 hc) p hp 61 hnP hd (by norm_num)
        rw [hpn, hβ61]
        refine le_trans (le_of_eq ?_) hw
        norm_num
      · rcases nx31 hz17 hpp hd hl with rfl | hfar
        · exact absurd hp hnn
        · exact far_step (c := 31) (N := 991) (by norm_num) hfar hwp
            (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h61.2 hc
      rw [hβ61]
      rcases hmenu with heq | hcl | hw
      · exact absurd (by rw [hβ61, heq]; norm_num) hne
      · exact absurd hd (hcl p hp)
      · exact far_step (c := 61) (N := 487) (by norm_num) (nx61 hpp hd) hwp
          (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h103.2 hc
      rw [hβ103]
      rcases hmenu with heq | hcl | hw
      · exact absurd (by rw [hβ103, heq]; norm_num) hne
      · exact absurd hd (hcl p hp)
      · exact far_step (c := 103) (N := 823) (by norm_num) (nx103 hz17 hpp hd hl) hwp
          (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h127.2 hc
      rw [hβ127]
      rcases hmenu with heq | hcl | hw
      · exact absurd (by rw [hβ127, heq]; norm_num) hne
      · exact absurd hd (hcl p hp)
      · exact far_step (c := 127) (N := 4063) (by norm_num) (nx127 hz17 hpp hd hl) hwp
          (le_trans (le_of_eq (by norm_num)) hw)
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  refine ⟨L, hLP, hleaf, ?_⟩
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hBq : ∀ x ∈ L, β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hBd x (hLP hx)).2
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
    · rw [hβ3, hβ7, hβ31, hβ127]
      exact ⟨by norm_num, h7.1, h31.1, h127.1⟩
  rw [hβ3, hβ7, hβ31, hβ127] at hM
  have hZ : ∏ x ∈ L.filter (fun x => z ∣ x + 1), β x ≤
      ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => hBq x (Finset.mem_filter.mp hx).1)
  have hX : ∏ x ∈ L, β x ≤ (8 / 5 * b7 * b31 * b127 * (2048 / 2047)) *
      ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (by
        have := h7.1
        have := h31.1
        have := h127.1
        positivity)
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
/-- Numeric end of a weights argument, for `a ≥ a0`. -/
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
/-- End of a weights argument for `z ≥ Z0`, `a ≥ a0`, `e ≥ e0`: the leaves `x` with `z ∣ x + 1` weigh at most
`Z0^2/(Z0^2-3) * Z0/(Z0-2)` (`zleaves_generic`). -/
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
/-- `3, 5, 7, 13, 103, 127` cannot all be simple primes: the product of `1 + 1/p` is above `2`. -/
theorem kill_7_13_103_127 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (h103 : 103 ∈ P) (h127 : 127 ∈ P) :
    False := by
  refine lower_kill hP hz E (S := {3, 5, 7, 13, 103, 127}) ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
/-- `z = 7`: the leaves `x` with `x + 1 = 2 ^ k * 7 ^ j`, `j ≥ 1`, weigh at most `(49/46)(14/12)(112/110)`
(for `j = 1` only `13` is below `223`, since `27`, `55`, `111` are not prime). -/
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
  -- j ≥ 2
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
  -- j = 1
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
/-- `3` pinned, `z = 7` (so `7` is not a simple prime): no solution. Total at most `1.8683`. -/
theorem pinned_seven {m e q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 7 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 7 ^ e * ∏ p ∈ P, p)
    (hzP : 7 ∉ P) (hqP : q ∈ P) (h3q : 3 ∣ q + 1) (hq : 4097 ≤ q) (hm : 11 ≤ m) (he : 2 ≤ e) :
    False := by
  have hz : Nat.Prime 7 := by norm_num
  obtain ⟨L, hLP, hleaf, hmain⟩ := pinned_master hP hz (by norm_num) E hqP h3q hq 1 (16 / 15)
    ⟨le_refl _, fun h => absurd h hzP⟩
    ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, fun h => absurd rfl h⟩⟩
  have hZ := seven_leaves (fun x hx => hP x (hLP hx)) hleaf
  refine pinned_close hm hmain (by positivity)
    (kk_le (a := 7) (b := 2) (by norm_num) (le_refl _) he) (by norm_num)
    (Finset.prod_nonneg fun x hx =>
      B_nonneg (hP x (hLP (Finset.mem_filter.mp hx).1)).1.one_lt.le) hZ ?_
  norm_num
/-- `3` pinned, `z = 31` (so `31` is not a simple prime): no solution. Total at most `1.9415`. -/
theorem pinned_thirtyone {m e q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 31 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 31 ^ e * ∏ p ∈ P, p)
    (hzP : 31 ∉ P) (hqP : q ∈ P) (h3q : 3 ∣ q + 1) (hq : 4097 ≤ q) (hm : 11 ≤ m) (he : 2 ≤ e) :
    False := by
  have hz : Nat.Prime 31 := by norm_num
  obtain ⟨L, hLP, hleaf, hmain⟩ := pinned_master hP hz (by norm_num) E hqP h3q hq (4 / 3) 1
    ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, fun h => absurd rfl h⟩⟩
    ⟨le_refl _, fun h => absurd h hzP⟩
  have hZ := zleaves_generic hz (by norm_num) (fun x hx => hP x (hLP hx)) hleaf
  refine pinned_close hm hmain (by positivity)
    (kk_le (a := 31) (b := 2) (by norm_num) (le_refl _) he) (by norm_num)
    (Finset.prod_nonneg fun x hx =>
      B_nonneg (hP x (hLP (Finset.mem_filter.mp hx).1)).1.one_lt.le) hZ ?_
  norm_num
/-- A prime `p` with `13 ∣ p + 1` is at least `103`. -/
theorem nx13_103 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1) : 103 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 8 := by omega
  obtain rfl : p = 13 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)
/-- Core prime `7`: kept parents of `127` (least odd prime factor other than `7`) are at least `1777`. -/
theorem nx127_7 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({7} : Finset ℕ) → c' ∣ p + 1 → 127 ≤ c') :
    1777 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 14 := by omega
  obtain rfl : p = 127 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
/-- A fibre of leaves `x + 1 = 2 ^ k * u0` in which the only one with `k ≤ k0` is `q0`. -/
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
/-- Core prime `7`: the leaves `x ≠ 13` with `x + 1 = 2 ^ k * 7 ^ j`, `j ≥ 1`, weigh at most
`(343/340) (98/96)(392/390) (224/222)(224/222)`: for `j = 1` only `223` has `k ≤ 5` (`27, 55, 111` are not
prime), for `j = 2` only `97` has `k ≤ 3` (`195, 391` are not prime). -/
theorem seven_leaves2 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 7) :
    ∏ x ∈ (L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ x = 13),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (343 / 340) * (((98 / 96) * (392 / 390)) * ((224 / 222) * (224 / 222))) := by
  classical
  have h7pow : ∀ k : ℕ, ¬ 7 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 7) Nat.prime_two).mp
      ((by norm_num : Nat.Prime 7).dvd_of_dvd_pow h)
    omega
  have hmem : ∀ x ∈ (L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ x = 13),
      x ∈ L ∧ 7 ∣ x + 1 ∧ ¬ x = 13 := fun x hx =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2, (Finset.mem_filter.mp hx).2⟩
  have hform : ∀ x ∈ (L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ x = 13),
      ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 7 ^ j := by
    intro x hx
    obtain ⟨hxL, hx7, -⟩ := hmem x hx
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
      exact h7pow k hx7
  have hB0 : ∀ x ∈ (L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ x = 13),
      (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  -- j ≥ 3
  have hA : ∏ x ∈ ((L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ x = 13)).filter
      (fun x => 343 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 343 / 340 := by
    have h := zleaf_bound (z := 7) (by norm_num) 3 (by norm_num)
      (((L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ x = 13)).filter
        (fun x => 343 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h343⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (343 : ℕ) = 49 * 7 by norm_num] at h343
          exact h7pow k ((by norm_num : (7 : ℕ) ∣ 49).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h343))
        · rw [hkj, show (343 : ℕ) = 7 * 7 ^ 2 by norm_num] at h343
          exact h7pow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h343))
    norm_num at h ⊢
    exact h
  -- j = 2
  have hB2 : ∏ x ∈ (((L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ x = 13)).filter
      (fun x => ¬ 343 ∣ x + 1)).filter (fun x => 49 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ (98 / 96) * (392 / 390) := by
    have h := fiber_split (u0 := 49) (k0 := 3) (q0 := 97) (by norm_num) (by norm_num)
      ((((L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ x = 13)).filter
        (fun x => ¬ 343 ∣ x + 1)).filter (fun x => 49 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx2, h49⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx1, h343⟩ := Finset.mem_filter.mp hx2
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
        refine ⟨k, hk, ?_⟩
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, show (49 : ℕ) = 7 * 7 by norm_num] at h49
            exact h7pow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h49)
          · apply h343
            rw [hkj, show (343 : ℕ) = 7 ^ 3 by norm_num]
            exact Dvd.dvd.mul_left (pow_dvd_pow 7 hj3) _
        rw [hkj, hj2]
        norm_num) (fun x hx k hk hk3 hkx => by
        have hxp := (hLp x (hmem x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).1
        interval_cases k <;> norm_num at hkx <;>
          first
          | omega
          | (have hx' : x = 195 := by omega
             subst hx'; exact absurd hxp (by norm_num))
          | (have hx' : x = 391 := by omega
             subst hx'; exact absurd hxp (by norm_num)))
    norm_num at h ⊢
    exact h
  -- j = 1
  have hB1 : ∏ x ∈ (((L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ x = 13)).filter
      (fun x => ¬ 343 ∣ x + 1)).filter (fun x => ¬ 49 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ (224 / 222) * (224 / 222) := by
    have h := fiber_split (u0 := 7) (k0 := 5) (q0 := 223) (by norm_num) (by norm_num)
      ((((L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ x = 13)).filter
        (fun x => ¬ 343 ∣ x + 1)).filter (fun x => ¬ 49 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx2, h49⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx1, -⟩ := Finset.mem_filter.mp hx2
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
        refine ⟨k, hk, ?_⟩
        have hj1 : j = 1 := by
          by_contra hne
          apply h49
          rw [hkj, show (49 : ℕ) = 7 ^ 2 by norm_num]
          exact Dvd.dvd.mul_left (pow_dvd_pow 7 (by omega)) _
        rw [hkj, hj1, pow_one]) (fun x hx k hk hk5 hkx => by
        have hx1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
        have hxp := (hLp x (hmem x hx1).1).1
        have hx13 := (hmem x hx1).2.2
        interval_cases k <;> norm_num at hkx <;>
          first
          | omega
          | (have hx' : x = 27 := by omega
             subst hx'; exact absurd hxp (by norm_num))
          | (have hx' : x = 55 := by omega
             subst hx'; exact absurd hxp (by norm_num))
          | (have hx' : x = 111 := by omega
             subst hx'; exact absurd hxp (by norm_num)))
    norm_num at h ⊢
    exact h
  rw [← Finset.prod_filter_mul_prod_filter_not
    ((L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ x = 13)) (fun x => 343 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not
    (((L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ x = 13)).filter
      (fun x => ¬ 343 ∣ x + 1)) (fun x => 49 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)
/-- The weights argument for the core prime `7` and `a = 2 (mod 4)`: `3` weighs `8/5`, the leaf `13`
(`14 = 2 * 7`) weighs `(14/13)(104/102)` because its parents are at least `103`, and `127` weighs
`(128/127)(1778/1776)` because its kept parents are at least `1777`. -/
theorem seven_master {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 7 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 7 ^ e * ∏ p ∈ P, p)
    (hzP : 7 ∉ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 7) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + 7 ^ e : ℕ) : ℚ) / ((7 ^ e : ℕ) : ℚ)) *
        ((8 / 5 * 1 * (16 / 15) * (128 / 127 * (1778 / 1776)) * (2048 / 2047)) *
          ((14 / 13 * (104 / 102)) *
            ∏ x ∈ (L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ x = 13),
              (((x : ℚ) + 1) / ((x : ℚ) - 1)))) := by
  classical
  have hz : Nat.Prime 7 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 7 ^ e → c ∈ ({7} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, -, F3, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ3, hβ5, hβ7, hβ13, hβ127, hβ⟩ : ∃ β : ℕ → ℚ, β 3 = 8 / 5 ∧ β 5 = 6 / 5 ∧ β 7 = 1 ∧
      β 13 = 14 / 13 * (104 / 102) ∧ β 127 = 128 / 127 * (1778 / 1776) ∧
      ∀ x : ℕ, x ≠ 3 → x ≠ 5 → x ≠ 7 → x ≠ 13 → x ≠ 127 →
        β x = ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
    ⟨fun x => if x = 3 then 8 / 5 else if x = 5 then 6 / 5 else if x = 7 then 1
      else if x = 13 then 14 / 13 * (104 / 102) else if x = 127 then 128 / 127 * (1778 / 1776)
      else ((x : ℚ) + 1) / ((x : ℚ) - 1), by simp, by simp, by simp, by simp, by simp,
      fun x h1 h2 h3 h4 h5 => by simp [h1, h2, h3, h4, h5]⟩
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3
      rw [hβ3]
      norm_num
    by_cases e5 : p = 5
    · subst e5
      rw [hβ5]
      norm_num
    by_cases e7 : p = 7
    · subst e7
      exact absurd hp hzP
    by_cases e13 : p = 13
    · subst e13
      rw [hβ13]
      norm_num
    by_cases e127 : p = 127
    · subst e127
      rw [hβ127]
      norm_num
    rw [hβ p e3 e5 e7 e13 e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hsp : ∀ c : ℕ, β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 13 ∨ c = 127 := by
    intro c hc
    by_contra hcon
    push Not at hcon
    exact hc (hβ c hcon.1 hcon.2.1 hcon.2.2.1 hcon.2.2.2.1 hcon.2.2.2.2)
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({7} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hwp := (hBd p hp).2
    rcases hsp c hne with rfl | rfl | rfl | rfl | rfl
    · have hp5 : p = 5 := F3 3 Nat.prime_three (by norm_num) (by simp) p hp 5 h5P hd (by norm_num)
      rw [hp5, hβ5, hβ3]
      norm_num
    · exact absurd hd (h5c p hp)
    · exact absurd hc hzP
    · rw [hβ13]
      exact far_step (c := 13) (N := 103) (by norm_num) (nx13_103 hpp hd) hwp
        (le_of_eq (by norm_num))
    · rw [hβ127]
      exact far_step (c := 127) (N := 1777) (by norm_num) (nx127_7 hpp hd hl) hwp
        (le_of_eq (by norm_num))
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 7 := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  refine ⟨L, hLP, hleaf, ?_⟩
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hBq : ∀ x ∈ L, β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hBd x (hLP hx)).2
  have hd31 := hβ 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e31 : (((31 : ℕ) : ℚ) + 1) / (((31 : ℕ) : ℚ) - 1) = 16 / 15 := by norm_num
  rw [e31] at hd31
  have hM : ∏ x ∈ L.filter (fun x => ¬ 7 ∣ x + 1), β x ≤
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
    · rw [hβ3, hβ7, hd31, hβ127]
      norm_num
  rw [hβ3, hβ7, hd31, hβ127] at hM
  -- the leaves with 7 ∣ x + 1: the leaf 13 has its own weight
  have h13 : ∏ x ∈ (L.filter (fun x => 7 ∣ x + 1)).filter (fun x => x = 13), β x ≤
      14 / 13 * (104 / 102) := by
    have hsub : (L.filter (fun x => 7 ∣ x + 1)).filter (fun x => x = 13) ⊆ ({13} : Finset ℕ) :=
      fun x hx => by
        rw [Finset.mem_singleton]
        exact (Finset.mem_filter.mp hx).2
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (fun x hx _ => by
        rw [Finset.mem_singleton.mp hx, hβ13]
        norm_num)
    rwa [Finset.prod_singleton, hβ13] at h
  have hrest : ∏ x ∈ (L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ x = 13), β x ≤
      ∏ x ∈ (L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ x = 13),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod
      (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (fun x hx => hBq x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
  have hZ : ∏ x ∈ L.filter (fun x => 7 ∣ x + 1), β x ≤ (14 / 13 * (104 / 102)) *
      ∏ x ∈ (L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ x = 13),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun x => 7 ∣ x + 1))
      (fun x => x = 13) β]
    exact mul_le_mul h13 hrest (Finset.prod_nonneg fun x hx =>
      (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le) (by norm_num)
  have hX : ∏ x ∈ L, β x ≤
      (8 / 5 * 1 * (16 / 15) * (128 / 127 * (1778 / 1776)) * (2048 / 2047)) *
        ((14 / 13 * (104 / 102)) *
          ∏ x ∈ (L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ x = 13),
            (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 7 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (by norm_num)
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
/-- `z = 7`, `a = 2 (mod 4)`, `a ≥ 22`, `e ≥ 3`: no solution. Total at most `1.99950`. -/
theorem amod4_7 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 7 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 7 ^ e * ∏ p ∈ P, p)
    (hzP : 7 ∉ P) (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) : False := by
  have hz : Nat.Prime 7 := by norm_num
  obtain ⟨-, h5P, h5c, -⟩ := setup5 hP hz (le_refl 7) E hm4
  obtain ⟨L, hLP, hleaf, hmain⟩ := seven_master hP E hzP h5P h5c
  have hZ := seven_leaves2 (fun x hx => hP x (hLP hx)) hleaf
  have hZ0 : (0 : ℚ) ≤ ∏ x ∈ (L.filter (fun x => 7 ∣ x + 1)).filter (fun x => ¬ x = 13),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_nonneg fun x hx => B_nonneg
      (hP x (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1.one_lt.le
  refine table_close hm hmain (by positivity)
    (kk_le (a := 7) (b := 3) (by norm_num) (le_refl _) he) (by norm_num)
    (mul_nonneg (by norm_num) hZ0) (mul_le_mul_of_nonneg_left hZ (by norm_num)) ?_
  norm_num
/-- Core prime `31`: the leaves `x ≠ 61` with `x + 1 = 2 ^ k * 31 ^ j`, `j ≥ 1`: for `j = 1` only `991` has
`k ≤ 6` (`123, 247, 495, 1983` are not prime), for `j = 2` only `7687` has `k ≤ 3` (`1921, 3843` are not prime). -/
theorem thirtyone_leaves {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 31) :
    ∏ x ∈ (L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 61),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (29791 / 29788) * (((7688 / 7686) * (7688 / 7686)) * ((992 / 990) * (1984 / 1982))) := by
  classical
  have hzpow : ∀ k : ℕ, ¬ 31 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 31) Nat.prime_two).mp
      ((by norm_num : Nat.Prime 31).dvd_of_dvd_pow h)
    omega
  have hmem : ∀ x ∈ (L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 61),
      x ∈ L ∧ 31 ∣ x + 1 ∧ ¬ x = 61 := fun x hx =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2, (Finset.mem_filter.mp hx).2⟩
  have hform : ∀ x ∈ (L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 61),
      ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 31 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 31) (by omega)
      (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (31 ^ j) := Odd.pow (by decide)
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
  have hB0 : ∀ x ∈ (L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 61),
      (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  -- j ≥ 3
  have hA : ∏ x ∈ ((L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 61)).filter
      (fun x => 29791 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 29791 / 29788 := by
    have h := zleaf_bound (z := 31) (by norm_num) 3 (by norm_num)
      (((L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 61)).filter
        (fun x => 29791 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, hcu⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (29791 : ℕ) = 961 * 31 by norm_num] at hcu
          exact hzpow k ((by norm_num : (31 : ℕ) ∣ 961).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) hcu))
        · rw [hkj, show (29791 : ℕ) = 31 * 31 ^ 2 by norm_num] at hcu
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) hcu))
    norm_num at h ⊢
    exact h
  -- j = 2
  have hB2 : ∏ x ∈ (((L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 61)).filter
      (fun x => ¬ 29791 ∣ x + 1)).filter (fun x => 961 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ (7688 / 7686) * (7688 / 7686) := by
    have h := fiber_split (u0 := 961) (k0 := 3) (q0 := 7687) (by norm_num) (by norm_num)
      ((((L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 61)).filter
        (fun x => ¬ 29791 ∣ x + 1)).filter (fun x => 961 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx2, hsq⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx1, hcu⟩ := Finset.mem_filter.mp hx2
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
        refine ⟨k, hk, ?_⟩
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, show (961 : ℕ) = 31 * 31 by norm_num] at hsq
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) hsq)
          · apply hcu
            rw [hkj, show (29791 : ℕ) = 31 ^ 3 by norm_num]
            exact Dvd.dvd.mul_left (pow_dvd_pow 31 hj3) _
        rw [hkj, hj2]
        norm_num) (fun x hx k hk hk3 hkx => by
        have hxp := (hLp x (hmem x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).1
        interval_cases k <;> norm_num at hkx <;>
          first
          | omega
          | (have hx' : x = 1921 := by omega
             subst hx'; exact absurd hxp (by norm_num))
          | (have hx' : x = 3843 := by omega
             subst hx'; exact absurd hxp (by norm_num)))
    norm_num at h ⊢
    exact h
  -- j = 1
  have hB1 : ∏ x ∈ (((L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 61)).filter
      (fun x => ¬ 29791 ∣ x + 1)).filter (fun x => ¬ 961 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ (992 / 990) * (1984 / 1982) := by
    have h := fiber_split (u0 := 31) (k0 := 6) (q0 := 991) (by norm_num) (by norm_num)
      ((((L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 61)).filter
        (fun x => ¬ 29791 ∣ x + 1)).filter (fun x => ¬ 961 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx2, hsq⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx1, -⟩ := Finset.mem_filter.mp hx2
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
        refine ⟨k, hk, ?_⟩
        have hj1 : j = 1 := by
          by_contra hne
          apply hsq
          rw [hkj, show (961 : ℕ) = 31 ^ 2 by norm_num]
          exact Dvd.dvd.mul_left (pow_dvd_pow 31 (by omega)) _
        rw [hkj, hj1, pow_one]) (fun x hx k hk hk5 hkx => by
        have hx1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
        have hxp := (hLp x (hmem x hx1).1).1
        have hxe := (hmem x hx1).2.2
        have hxL := (hmem x hx1).1
        interval_cases k <;> norm_num at hkx <;>
          first
          | omega
          | (have hx' : x = 123 := by omega
             subst hx'; exact absurd hxp (by norm_num))
          | (have hx' : x = 247 := by omega
             subst hx'; exact absurd hxp (by norm_num))
          | (have hx' : x = 495 := by omega
             subst hx'; exact absurd hxp (by norm_num))
          | (have hx' : x = 1983 := by omega
             subst hx'; exact absurd hxp (by norm_num)))
    norm_num at h ⊢
    exact h
  rw [← Finset.prod_filter_mul_prod_filter_not
    ((L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 61)) (fun x => 29791 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not
    (((L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 61)).filter
      (fun x => ¬ 29791 ∣ x + 1)) (fun x => 961 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)
/-- Core prime `31`, `61` not a leaf: the leaves `x ≠ 991` with `x + 1 = 2 ^ k * 31 ^ j`, `j ≥ 1`: for `j = 1` only
`3967` has `k ≤ 8` (`123, 247, 495, 1983, 7935` are not prime), for `j = 2` only `7687` has `k ≤ 3`. -/
theorem thirtyone_leaves_a {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 31) (h61 : 61 ∉ L) :
    ∏ x ∈ (L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 991),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (29791 / 29788) * (((7688 / 7686) * (7688 / 7686)) * ((3968 / 3966) * (7936 / 7934))) := by
  classical
  have hzpow : ∀ k : ℕ, ¬ 31 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 31) Nat.prime_two).mp
      ((by norm_num : Nat.Prime 31).dvd_of_dvd_pow h)
    omega
  have hmem : ∀ x ∈ (L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 991),
      x ∈ L ∧ 31 ∣ x + 1 ∧ ¬ x = 991 := fun x hx =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2, (Finset.mem_filter.mp hx).2⟩
  have hform : ∀ x ∈ (L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 991),
      ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 31 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 31) (by omega)
      (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (31 ^ j) := Odd.pow (by decide)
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
  have hB0 : ∀ x ∈ (L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 991),
      (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  -- j ≥ 3
  have hA : ∏ x ∈ ((L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 991)).filter
      (fun x => 29791 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 29791 / 29788 := by
    have h := zleaf_bound (z := 31) (by norm_num) 3 (by norm_num)
      (((L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 991)).filter
        (fun x => 29791 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, hcu⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (29791 : ℕ) = 961 * 31 by norm_num] at hcu
          exact hzpow k ((by norm_num : (31 : ℕ) ∣ 961).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) hcu))
        · rw [hkj, show (29791 : ℕ) = 31 * 31 ^ 2 by norm_num] at hcu
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) hcu))
    norm_num at h ⊢
    exact h
  -- j = 2
  have hB2 : ∏ x ∈ (((L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 991)).filter
      (fun x => ¬ 29791 ∣ x + 1)).filter (fun x => 961 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ (7688 / 7686) * (7688 / 7686) := by
    have h := fiber_split (u0 := 961) (k0 := 3) (q0 := 7687) (by norm_num) (by norm_num)
      ((((L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 991)).filter
        (fun x => ¬ 29791 ∣ x + 1)).filter (fun x => 961 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx2, hsq⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx1, hcu⟩ := Finset.mem_filter.mp hx2
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
        refine ⟨k, hk, ?_⟩
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, show (961 : ℕ) = 31 * 31 by norm_num] at hsq
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) hsq)
          · apply hcu
            rw [hkj, show (29791 : ℕ) = 31 ^ 3 by norm_num]
            exact Dvd.dvd.mul_left (pow_dvd_pow 31 hj3) _
        rw [hkj, hj2]
        norm_num) (fun x hx k hk hk3 hkx => by
        have hxp := (hLp x (hmem x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).1
        interval_cases k <;> norm_num at hkx <;>
          first
          | omega
          | (have hx' : x = 1921 := by omega
             subst hx'; exact absurd hxp (by norm_num))
          | (have hx' : x = 3843 := by omega
             subst hx'; exact absurd hxp (by norm_num)))
    norm_num at h ⊢
    exact h
  -- j = 1
  have hB1 : ∏ x ∈ (((L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 991)).filter
      (fun x => ¬ 29791 ∣ x + 1)).filter (fun x => ¬ 961 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ (3968 / 3966) * (7936 / 7934) := by
    have h := fiber_split (u0 := 31) (k0 := 8) (q0 := 3967) (by norm_num) (by norm_num)
      ((((L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 991)).filter
        (fun x => ¬ 29791 ∣ x + 1)).filter (fun x => ¬ 961 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx2, hsq⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx1, -⟩ := Finset.mem_filter.mp hx2
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
        refine ⟨k, hk, ?_⟩
        have hj1 : j = 1 := by
          by_contra hne
          apply hsq
          rw [hkj, show (961 : ℕ) = 31 ^ 2 by norm_num]
          exact Dvd.dvd.mul_left (pow_dvd_pow 31 (by omega)) _
        rw [hkj, hj1, pow_one]) (fun x hx k hk hk5 hkx => by
        have hx1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
        have hxp := (hLp x (hmem x hx1).1).1
        have hxe := (hmem x hx1).2.2
        have hxL := (hmem x hx1).1
        interval_cases k <;> norm_num at hkx <;>
          first
          | omega
          | (have hx' : x = 61 := by omega
             subst hx'; exact absurd hxL h61)
          | (have hx' : x = 123 := by omega
             subst hx'; exact absurd hxp (by norm_num))
          | (have hx' : x = 247 := by omega
             subst hx'; exact absurd hxp (by norm_num))
          | (have hx' : x = 495 := by omega
             subst hx'; exact absurd hxp (by norm_num))
          | (have hx' : x = 1983 := by omega
             subst hx'; exact absurd hxp (by norm_num))
          | (have hx' : x = 7935 := by omega
             subst hx'; exact absurd hxp (by norm_num)))
    norm_num at h ⊢
    exact h
  rw [← Finset.prod_filter_mul_prod_filter_not
    ((L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 991)) (fun x => 29791 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not
    (((L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 991)).filter
      (fun x => ¬ 29791 ∣ x + 1)) (fun x => 961 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)
/-- A prime `p` with `991 ∣ p + 1` is at least `7927` (`1981`, `3963`, `5945` are not prime). -/
theorem nx991 {p : ℕ} (hp : p.Prime) (hd : 991 ∣ p + 1) : 7927 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 8 := by omega
  obtain rfl : p = 991 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)
/-- `3, 5, 7, 13, 61` cannot all be simple primes: `(4/3)(6/5)(8/7)(14/13)(62/61) > 2`. -/
theorem kill_7_13_61 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (h61 : 61 ∈ P) : False := by
  refine lower_kill hP hz E (S := {3, 5, 7, 13, 61}) ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
/-- Splits one element `q` off a product of default weights. -/
theorem split_leaf (S : Finset ℕ) (q : ℕ) (hq : 2 ≤ q) (hS : ∀ x ∈ S, 1 ≤ x) :
    ∏ x ∈ S, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) *
        ∏ x ∈ S.filter (fun x => ¬ x = q), (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
  classical
  have h1 : ∏ x ∈ S.filter (fun x => x = q), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    have hsub : S.filter (fun x => x = q) ⊆ ({q} : Finset ℕ) := fun x hx => by
      rw [Finset.mem_singleton]
      exact (Finset.mem_filter.mp hx).2
    have h := Finset.prod_le_prod_of_subset_of_one_le
      (f := fun x : ℕ => ((x : ℚ) + 1) / ((x : ℚ) - 1)) hsub
      (fun x hx => B_nonneg (hS x (Finset.mem_filter.mp hx).1)) (fun x hx _ => by
        rw [Finset.mem_singleton.mp hx]
        show (1 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1)
        have h2 : (2 : ℚ) ≤ q := by exact_mod_cast hq
        rw [le_div_iff₀ (by linarith)]
        linarith)
    rwa [Finset.prod_singleton] at h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => x = q)]
  exact mul_le_mul_of_nonneg_right h1
    (Finset.prod_nonneg fun x hx => B_nonneg (hS x (Finset.mem_filter.mp hx).1))
/-- The weights argument for the core prime `31` and `a = 2 (mod 4)` when `13` and `103` are simple primes
and `127` is not: `3` weighs `8/5`, the chain `7 ← 13 ← 103` ends with kept parents of `103` at least `823`,
and the leaf `991` (`992 = 32 * 31`) weighs `(992/991)(7928/7926)` because its parents are at least `7927`. -/
theorem thirtyone_master_a {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 31 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 31 ^ e * ∏ p ∈ P, p)
    (hzP : 31 ∉ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (h13 : 13 ∈ P) (h103 : 103 ∈ P)
    (h127 : 127 ∉ P) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 31) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + 31 ^ e : ℕ) : ℚ) / ((31 ^ e : ℕ) : ℚ)) *
        ((8 / 5 * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 822)))) * 1 * 1 * (2048 / 2047)) *
          ((992 / 991 * (7928 / 7926)) *
            ∏ x ∈ (L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 991),
              (((x : ℚ) + 1) / ((x : ℚ) - 1)))) := by
  classical
  have hz : Nat.Prime 31 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 31 ^ e → c ∈ ({31} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, -, F3, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ3, hβ5, hβ7, hβ13, hβ31, hβ103, hβ127, hβ991, hβ⟩ : ∃ β : ℕ → ℚ, β 3 = 8 / 5 ∧
      β 5 = 6 / 5 ∧ β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (824 / 822))) ∧
      β 13 = 14 / 13 * (104 / 103 * (824 / 822)) ∧ β 31 = 1 ∧ β 103 = 104 / 103 * (824 / 822) ∧
      β 127 = 1 ∧ β 991 = 992 / 991 * (7928 / 7926) ∧
      ∀ x : ℕ, x ≠ 3 → x ≠ 5 → x ≠ 7 → x ≠ 13 → x ≠ 31 → x ≠ 103 → x ≠ 127 → x ≠ 991 →
        β x = ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
    ⟨fun x => if x = 3 then 8 / 5 else if x = 5 then 6 / 5
      else if x = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 822)))
      else if x = 13 then 14 / 13 * (104 / 103 * (824 / 822)) else if x = 31 then 1
      else if x = 103 then 104 / 103 * (824 / 822) else if x = 127 then 1
      else if x = 991 then 992 / 991 * (7928 / 7926) else ((x : ℚ) + 1) / ((x : ℚ) - 1),
      by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      fun x h1 h2 h3 h4 h5 h6 h7 h8 => by simp [h1, h2, h3, h4, h5, h6, h7, h8]⟩
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3
      rw [hβ3]
      norm_num
    by_cases e5 : p = 5
    · subst e5
      rw [hβ5]
      norm_num
    by_cases e7 : p = 7
    · subst e7
      rw [hβ7]
      norm_num
    by_cases e13 : p = 13
    · subst e13
      rw [hβ13]
      norm_num
    by_cases e31 : p = 31
    · subst e31
      exact absurd hp hzP
    by_cases e103 : p = 103
    · subst e103
      rw [hβ103]
      norm_num
    by_cases e127 : p = 127
    · subst e127
      exact absurd hp h127
    by_cases e991 : p = 991
    · subst e991
      rw [hβ991]
      norm_num
    rw [hβ p e3 e5 e7 e13 e31 e103 e127 e991]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hsp : ∀ c : ℕ, β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 13 ∨ c = 31 ∨ c = 103 ∨ c = 127 ∨ c = 991 := by
    intro c hc
    by_contra hcon
    push Not at hcon
    exact hc (hβ c hcon.1 hcon.2.1 hcon.2.2.1 hcon.2.2.2.1 hcon.2.2.2.2.1 hcon.2.2.2.2.2.1
      hcon.2.2.2.2.2.2.1 hcon.2.2.2.2.2.2.2)
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({31} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hwp := (hBd p hp).2
    rcases hsp c hne with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hp5 : p = 5 := F3 3 Nat.prime_three (by norm_num) (by simp) p hp 5 h5P hd (by norm_num)
      rw [hp5, hβ5, hβ3]
      norm_num
    · exact absurd hd (h5c p hp)
    · have hp13 : p = 13 := F3 7 (by norm_num) (by norm_num) (by simp) p hp 13 h13 hd (by norm_num)
      rw [hp13, hβ13, hβ7]
      norm_num
    · have hp103 : p = 103 :=
        F3 13 (by norm_num) (by norm_num) (by simp) p hp 103 h103 hd (by norm_num)
      rw [hp103, hβ103, hβ13]
      norm_num
    · exact absurd hc hzP
    · rw [hβ103]
      exact far_step (c := 103) (N := 823) (by norm_num)
        (nx103 (z := 31) (by norm_num) hpp hd hl) hwp (le_of_eq (by norm_num))
    · exact absurd hc h127
    · rw [hβ991]
      exact far_step (c := 991) (N := 7927) (by norm_num) (nx991 hpp hd) hwp
        (le_of_eq (by norm_num))
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 31 := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  refine ⟨L, hLP, hleaf, ?_⟩
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hBq : ∀ x ∈ L, β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hBd x (hLP hx)).2
  have hM : ∏ x ∈ L.filter (fun x => ¬ 31 ∣ x + 1), β x ≤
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
    · rw [hβ3, hβ7, hβ31, hβ127]
      norm_num
  rw [hβ3, hβ7, hβ31, hβ127] at hM
  have h991 : ∏ x ∈ (L.filter (fun x => 31 ∣ x + 1)).filter (fun x => x = 991), β x ≤
      992 / 991 * (7928 / 7926) := by
    have hsub : (L.filter (fun x => 31 ∣ x + 1)).filter (fun x => x = 991) ⊆
        ({991} : Finset ℕ) := fun x hx => by
      rw [Finset.mem_singleton]
      exact (Finset.mem_filter.mp hx).2
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (fun x hx _ => by
        rw [Finset.mem_singleton.mp hx, hβ991]
        norm_num)
    rwa [Finset.prod_singleton, hβ991] at h
  have hrest : ∏ x ∈ (L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 991), β x ≤
      ∏ x ∈ (L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 991),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod
      (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (fun x hx => hBq x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
  have hZ : ∏ x ∈ L.filter (fun x => 31 ∣ x + 1), β x ≤ (992 / 991 * (7928 / 7926)) *
      ∏ x ∈ (L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 991),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun x => 31 ∣ x + 1))
      (fun x => x = 991) β]
    exact mul_le_mul h991 hrest (Finset.prod_nonneg fun x hx =>
      (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le) (by norm_num)
  have hX : ∏ x ∈ L, β x ≤
      (8 / 5 * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 822)))) * 1 * 1 * (2048 / 2047)) *
        ((992 / 991 * (7928 / 7926)) *
          ∏ x ∈ (L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 991),
            (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 31 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (by norm_num)
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
/-- `z = 31`, `a = 2 (mod 4)`, `a ≥ 22`, `e ≥ 3`: no solution. Cases on which of `13, 61, 103, 127` are simple
primes; totals at most `1.99950`. -/
theorem amod4_31 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 31 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 31 ^ e * ∏ p ∈ P, p)
    (hzP : 31 ∉ P) (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) : False := by
  classical
  have hz : Nat.Prime 31 := by norm_num
  obtain ⟨h3P, h5P, h5c, -⟩ := setup5 hP hz (by norm_num) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 31 ^ e → c ∈ ({31} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  by_cases h13 : 13 ∈ P
  · have h7 : 7 ∈ P := F1 7 (by norm_num) (by norm_num) (by simp) 13 h13 (by norm_num)
    by_cases h61 : 61 ∈ P
    · exact kill_7_13_61 hP hz E h3P h5P h7 h13 h61
    · by_cases h103 : 103 ∈ P
      · by_cases h127 : 127 ∈ P
        · exact kill_7_13_103_127 hP hz E h3P h5P h7 h13 h103 h127
        · -- 7 <- 13 <- 103; 61 and 127 are not simple; the leaf 991 has its own weight
          obtain ⟨L, hLP, hleaf, hmain⟩ := thirtyone_master_a hP E hzP h5P h5c h13 h103 h127
          have h61L : 61 ∉ L := fun h => h61 (hLP h)
          have hZ := thirtyone_leaves_a (fun x hx => hP x (hLP hx)) hleaf h61L
          have hZ0 : (0 : ℚ) ≤ ∏ x ∈ (L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 991),
              (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
            Finset.prod_nonneg fun x hx => B_nonneg
              (hP x (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1.one_lt.le
          refine table_close hm hmain (by positivity)
            (kk_le (a := 31) (b := 3) (by norm_num) (le_refl _) he) (by norm_num)
            (mul_nonneg (by norm_num) hZ0) (mul_le_mul_of_nonneg_left hZ (by norm_num)) ?_
          norm_num
      · -- 7 <- 13, kept parents of 13 at least 883; 61 and 103 are not simple
        obtain ⟨L, hLP, hleaf, hmain⟩ := table_master hP hz (by norm_num) E hzP h5P h5c
          (8 / 7 * (14 / 13 * (884 / 882))) (14 / 13 * (884 / 882)) 1
          1 1 (128 / 127 * (4064 / 4062))
          ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inl ⟨h13, le_refl _⟩))⟩⟩
          ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inr ⟨h103, le_refl _⟩))⟩⟩
          ⟨le_refl _, fun h => absurd h hzP⟩
          ⟨le_refl _, fun h => absurd h h61⟩
          ⟨le_refl _, fun h => absurd h h103⟩
          ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (le_refl _))⟩⟩
        have hZ := thirtyone_leaves (fun x hx => hP x (hLP hx)) hleaf
        have heq : (L.filter (fun x => 31 ∣ x + 1)).filter (fun x => ¬ x = 61) =
            L.filter (fun x => 31 ∣ x + 1) :=
          Finset.filter_true_of_mem (fun x hx => by
            rintro rfl
            exact h61 (hLP (Finset.mem_filter.mp hx).1))
        rw [heq] at hZ
        refine table_close hm hmain (by positivity)
          (kk_le (a := 31) (b := 3) (by norm_num) (le_refl _) he) (by norm_num)
          (Finset.prod_nonneg fun x hx =>
            B_nonneg (hP x (hLP (Finset.mem_filter.mp hx).1)).1.one_lt.le) hZ ?_
        norm_num
  · -- 13 is not simple: kept parents of 7 at least 181; the leaf 61 keeps the default weight 62/60
    obtain ⟨L, hLP, hleaf, hmain⟩ := table_master hP hz (by norm_num) E hzP h5P h5c
      (8 / 7 * (182 / 180)) 1 1
      (31 / 30) (52 / 51) (128 / 127 * (4064 / 4062))
      ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inr ⟨h13, le_refl _⟩))⟩⟩
      ⟨le_refl _, fun h => absurd h h13⟩
      ⟨le_refl _, fun h => absurd h hzP⟩
      ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
      ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
      ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (le_refl _))⟩⟩
    have hZ := thirtyone_leaves (fun x hx => hP x (hLP hx)) hleaf
    have hS := split_leaf (L.filter (fun x => 31 ∣ x + 1)) 61 (by norm_num)
      (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1.one_lt.le)
    refine table_close hm hmain (by positivity)
      (kk_le (a := 31) (b := 3) (by norm_num) (le_refl _) he) (by norm_num)
      (Finset.prod_nonneg fun x hx =>
        B_nonneg (hP x (hLP (Finset.mem_filter.mp hx).1)).1.one_lt.le)
      (hS.trans (mul_le_mul_of_nonneg_left hZ (by norm_num))) ?_
    norm_num
/-- The weights argument for `a` odd with separate weights for `7` and `31` (not simple, without consumer, or
default): `3 ∣ 2 ^ a + 1` is the source of `3`, so `3` weighs `4/3`. -/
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
/-- `z = 7`, `a` odd, `a ≥ 5`: no solution. Total at most `1.92472`. -/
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
/-- `z = 31`, `a` odd, `a ≥ 7`: no solution. Total at most `1.95471`. -/
theorem odd_thirtyone {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 31 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 31 ^ e * ∏ p ∈ P, p)
    (hzP : 31 ∉ P) (hmo : m % 2 = 1) (hm : 7 ≤ m) (he : 2 ≤ e) : False := by
  have hz : Nat.Prime 31 := by norm_num
  exact table_finish hP hz (by norm_num) (le_refl 31) hm he (by norm_num)
    (odd_master_b hP hz (by norm_num) E hmo (4 / 3) 1
      ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, fun h => absurd rfl h⟩⟩
      ⟨le_refl _, fun h => absurd h hzP⟩)
    (by norm_num)
/-- `z = 7` or `z = 31`, `4 ∣ a` and the exact power of `2` in `a` at least `2 ^ 11`: no solution. -/
theorem four_dvd_small {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (hl : z = 7 ∨ z = 31) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 0)
    (h8 : padicValNat 2 n % 8 ≠ 4) (h16 : padicValNat 2 n % 16 ≠ 8) (h32 : padicValNat 2 n % 32 ≠ 16)
    (h64 : padicValNat 2 n % 64 ≠ 32) (h128 : padicValNat 2 n % 128 ≠ 64)
    (h256 : padicValNat 2 n % 256 ≠ 128) (h512 : padicValNat 2 n % 512 ≠ 256)
    (h1024 : padicValNat 2 n % 1024 ≠ 512) (h2048 : padicValNat 2 n % 2048 ≠ 1024) :
    padicValNat 2 n = 0 := by
  classical
  by_contra hm0
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hz2 : z ≠ 2 := ((hS z).mpr rfl).2.1
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS z).mpr rfl).2.2
  have hzP : z ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) := fun hmem =>
    (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self z)
  have hme : Even (padicValNat 2 n) := Nat.even_iff.mpr (by omega)
  obtain ⟨c, k, t, hc, hc2, hc3, hcm, hk, hcF, ht, hmt⟩ := exists_fermat_prime hm0 hme
  have hk11 : 11 ≤ k := v2_large ht hmt h4 h8 h16 h32 h64 h128 h256 h512 h1024 h2048
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, F2, -, -, -, -, -, -⟩ := facts hP hK E
  have hd := two_pow_succ_dvd_pred hc hcF
  have hc4097 : 4097 ≤ c := by
    have h12 : 2 ^ 12 ∣ c - 1 := (pow_dvd_pow 2 (by omega : 12 ≤ k + 1)).trans hd
    have hc2' := hc.two_le
    have hle := Nat.le_of_dvd (by omega) h12
    norm_num at hle
    omega
  have hz31 : z ≤ 31 := by
    rcases hl with rfl | rfl <;> norm_num
  have hcz : c ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    intro hcz'
    exact absurd (hcz' ▸ hc4097) (Nat.not_le.mpr (lt_of_le_of_lt hz31 (by norm_num)))
  have hcP := F2 c hc hc2 hcz hcm
  have h3c : 3 ∣ c + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hm11 : 11 ≤ padicValNat 2 n := by
    have h1 : 2048 ≤ 2 ^ k := by
      calc 2048 = 2 ^ 11 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk11
    have ht1 : 1 ≤ t := by
      obtain ⟨s, rfl⟩ := ht
      omega
    have h2 : 2 ^ k * 1 ≤ 2 ^ k * t := Nat.mul_le_mul_left _ ht1
    omega
  rcases hl with rfl | rfl
  · exact pinned_seven hP E hzP hcP h3c hc4097 hm11 he2
  · exact pinned_thirtyone hP E hzP hcP h3c hc4097 hm11 he2

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R2.H1 := by
  intro n h z hzmem hS
  by_contra hgt
  have hge32 : 32 ≤ padicValNat 2 n := by omega
  have hz7_or_31 : z = 7 ∨ z = 31 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hzmem
  have hz : z.Prime := by
    rcases hz7_or_31 with rfl | rfl <;> norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hz2 : z ≠ 2 := ((hS z).mpr rfl).2.1
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS z).mpr rfl).2.2
  have hzP : z ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) := fun hmem =>
    (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self z)
  rcases (by omega : padicValNat 2 n % 4 = 2 ∨ padicValNat 2 n % 4 = 0 ∨
      padicValNat 2 n % 2 = 1) with c | c | c
  · rcases (by omega : n.factorization z = 2 ∨ 3 ≤ n.factorization z) with he_eq2 | he_ge3
    · rw [he_eq2] at E
      rcases hz7_or_31 with rfl | rfl
      · have hK7 : ∀ c : ℕ, c.Prime → c ∣ 7 ^ 2 → c ∈ ({7} : Finset ℕ) := fun c hc hcd =>
          Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hcd))
        exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.S_sq hP hK7 E (c := 5) (by norm_num) (by decide) (by decide)
          (((by decide : 5 * 5 ∣ 1 + 7 ^ 2).mul_left _).mul_right _)
      · obtain ⟨_, _, h5c, _⟩ := setup5 hP (by norm_num) (by norm_num) E c
        have hK31 : ∀ c : ℕ, c.Prime → c ∣ 31 ^ 2 → c ∈ ({31} : Finset ℕ) := fun c hc hcd =>
          Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hcd))
        obtain ⟨F1, _, _, _, _, _, F7, _⟩ := facts hP hK31 E
        have h37 := F7 37 (by norm_num) (by decide) (by decide) (by decide)
        have h19 := F1 19 (by norm_num) (by decide) (by decide) 37 h37 (by decide)
        exact h5c 19 h19 (by decide)
    · rcases hz7_or_31 with rfl | rfl
      · exact amod4_7 hP E hzP c (by omega) he_ge3
      · exact amod4_31 hP E hzP c (by omega) he_ge3
  · have hz5 : 5 ≤ z := by rcases hz7_or_31 with rfl | rfl <;> omega
    have hz2100 : z < 2100 := by rcases hz7_or_31 with rfl | rfl <;> omega
    obtain ⟨_, _, _, _, _, _, c6, c7, c8, c9, c10, c11, c12, c13, c14, _⟩ :=
      H2_two_adic_classes h hz hz5 hz2100 hS
    have h8 : padicValNat 2 n % 8 ≠ 4 := c6 (by rcases hz7_or_31 with rfl | rfl <;> omega)
    have h16 : padicValNat 2 n % 16 ≠ 8 :=
      c7 (by rcases hz7_or_31 with rfl | rfl <;> omega)
         (by rcases hz7_or_31 with rfl | rfl <;> omega)
         (by rcases hz7_or_31 with rfl | rfl <;> omega)
    have h0 := four_dvd_small h hz hz7_or_31 hS c h8 h16 c8 c9 c10 c11 c12 c13 c14
    omega
  · rcases hz7_or_31 with rfl | rfl
    · exact odd_seven hP E hzP c (by omega) he2
    · exact odd_thirtyone hP E hzP c (by omega) he2

end OMA.P_Erdos1052_Core7_31

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R2.H1 :=
  OMA.P_Erdos1052_Core7_31.step_proof
