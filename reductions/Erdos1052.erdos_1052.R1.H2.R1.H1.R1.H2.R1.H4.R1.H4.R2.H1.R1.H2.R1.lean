import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H1.R1.H2
-- Credit: @sarrazola
/-!
In the a = 6u branch of the unitary perfect number problem, restrict the
single repeated odd prime z to 14 of the 313 primes in [11,2100). If 127
is absent there are six possible bases. If it is present there are thirteen.
For every surviving base at least 17 we also force explicit ordinary
divisors of n, listed in shiftSources. For example, z = 79 with 127 absent
requires both 157 and 631; z = 157 requires 127, 313 and 5023.

The simple primes 3, 5, 7 and 13 contribute 128/65 to the abundancy
product. The binary seed supplies 5 and 13, so their two chains are closed.
A further ordinary prime can occur only above 64, or above 130 if 127 is
also present. For each z we test the two families x+1 = 2^k z and 2^k z²
up to k=6, with geometric tails for larger indices and for powers z³
and above. All finite numerical comparisons use exact natural arithmetic.

The chain weights and geometric bounds below use the work of @aroth01
in the R1.H4.R1.H2.R1 reduction and the common ancestor balance and path
lemmas. The companion thirteen_amod4_bound in the former branch's
H1.R2 already gives a sharper estimate for the residual z = 13.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1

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

theorem five_dvd_two_pow_add_one {m : ℕ} (hm : m % 4 = 2) : 5 ∣ 2 ^ m + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  have h : (2 ^ (4 * j + 2) + 1) % 5 = 0 := by
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  exact Nat.dvd_of_mod_eq_zero h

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

theorem kill_7_13_31 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (h31 : 31 ∈ P) : False := by
  refine lower_kill hP hz E (S := {3, 5, 7, 13, 31}) ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num

-- In this branch the four low simple primes have exactly the two chains
-- 3 ← 5 and 7 ← 13. The lower abundancy bound precludes 31.
private theorem saturated_weight {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime) (hz17 : 17 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hzP : z ∉ P) (h5P : 5 ∈ P) (no5 : ∀ p ∈ P, ¬ 5 ∣ p+1) (h13P : 13 ∈ P)
    (no13 : ∀ p ∈ P, ¬ 13 ∣ p+1) (no31 : 31 ∉ P) (b127 : ℚ) (h1 : 1 ≤ b127)
    (hon : 127 ∈ P → b127 = 128/127 * (4064/4062)) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
        ((8 / 5 * (16 / 13) * 1 * b127 * (2048 / 2047)) *
          ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, -, unique, -, -, -, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({z} : Finset ℕ) := fun c hc => by
    rw [Finset.mem_singleton]
    rintro rfl
    exact hzP hc
  let β (x : ℕ) : ℚ := if x=3 then 8/5 else if x=5 then 6/5 else if x=7 then 16/13 else
    if x=13 then 14/13 else if x=31 then 1 else if x=127 then b127 else ((x:ℚ)+1)/((x:ℚ)-1)
  have plain (x : ℕ) (h : x≠3 ∧ x≠5 ∧ x≠7 ∧ x≠13 ∧ x≠31 ∧ x≠127) :
      β x = ((x:ℚ)+1)/((x:ℚ)-1) := by
    obtain ⟨h3,h5,h7,h13,h31,h127⟩ := h
    simp [β,h3,h5,h7,h13,h31,h127]
  have bd : ∀ p ∈ P, 1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
    intro p hp
    by_cases h : p≠3 ∧ p≠5 ∧ p≠7 ∧ p≠13 ∧ p≠31 ∧ p≠127
    · rw [plain p h]; exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
    simp only [not_and_or,not_not] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · norm_num [β]
    · norm_num [β]
    · norm_num [β]
    · norm_num [β]
    · exact (no31 hp).elim
    · norm_num [β, hon hp]
  have step : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
      (∀ t : ℕ, t.Prime → t ≠ 2 → t ∉ ({z} : Finset ℕ) → t ∣ p+1 → c≤t) →
      β c ≠ ((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*β p ≤ β c := by
    intro p hp c hc hd least hne
    by_cases h : c≠3 ∧ c≠5 ∧ c≠7 ∧ c≠13 ∧ c≠31 ∧ c≠127
    · exact (hne (plain c h)).elim
    simp only [not_and_or,not_not] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · have : p=5 := unique 3 (by decide) (by decide) (hcz 3 hc) p hp 5 h5P hd (by decide)
      subst p; norm_num [β]
    · exact (no5 p hp hd).elim
    · have : p=13 := unique 7 (by decide) (by decide) (hcz 7 hc) p hp 13 h13P hd (by decide)
      subst p; norm_num [β]
    · exact (no13 p hp hd).elim
    · exact (no31 hc).elim
    · have far := nx127 hz17 (hP p hp).1 hd least
      have hb : β 127 = b127 := by norm_num [β]
      rw [hb,hon hc]
      exact far_step (N:=4063) (by decide) far (bd p hp).2 (by norm_num)
  obtain ⟨L,hLP,hform,hm⟩ := master_gen hP hK (by positivity) E β bd step
  have leaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x+1 → c=z := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hform x hx c hc h2 hd)
  refine ⟨L,hLP,leaf,hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  have pos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (bd x (hLP hx)).1
  have M : ∏ x ∈ L.filter (fun x => ¬z ∣ x+1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048/2047) := by
    apply mersenne_bound
    · exact fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL,hn⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn (leaf x hxL c hc h2 hd ▸ hd))
    · intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      exact ⟨pos x hxL,(bd x (hLP hxL)).2⟩
    · norm_num [β]; exact h1
  have Z : ∏ x ∈ L.filter (fun x => z ∣ x+1), β x ≤
      ∏ x ∈ L.filter (fun x => z ∣ x+1), (((x:ℚ)+1)/((x:ℚ)-1)) :=
    Finset.prod_le_prod (fun x hx => (pos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => (bd x (hLP (Finset.mem_filter.mp hx).1)).2)
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x+1) β, mul_comm]
  have M' : ∏ x ∈ L.filter (fun x => ¬z ∣ x+1), β x ≤
      8/5 * (16/13) * 1 * b127 * (2048/2047) := by
    convert M using 1
    norm_num [β]
  exact mul_le_mul M' Z (Finset.prod_nonneg fun x hx => (pos x (Finset.mem_filter.mp hx).1).le)
    (by
      have : 0 ≤ b127 := by linarith
      positivity)


private def weight (x : ℕ) : ℚ := ((x : ℚ) + 1) / ((x : ℚ) - 1)

private theorem weight_ge_one {x : ℕ} (h : 2 ≤ x) : 1 ≤ weight x := by
  have hx : (2 : ℚ) ≤ x := by exact_mod_cast h
  rw [weight, le_div_iff₀ (by linarith)]
  linarith

-- A prime beyond the four forced ones must leave room in the exact abundancy
-- product. The threshold rises if the Mersenne leaf 127 also occurs.
private def eligible (ban : List ℕ) (b x : ℕ) : Prop := b < x ∧ x % 3 = 1 ∧
  x%5 ≠ 0 ∧ x%7 ≠ 0 ∧ x%11 ≠ 0 ∧ x%19 ≠ 0 ∧ x%41 ≠ 0 ∧ x%43 ≠ 0 ∧ x ∉ ban
private instance (ban : List ℕ) (b x : ℕ) : Decidable (eligible ban b x) := by unfold eligible; infer_instance

private def prefixBound (ban : List ℕ) (b t : ℕ) : ℕ → ℚ
  | 0 => (t : ℚ) / ((t : ℚ) - 2)
  | k + 1 => (if eligible ban b (2*t-1) then weight (2*t-1) else 1) * prefixBound ban b (2*t) k

private theorem prefix_nonneg (ban : List ℕ) (b : ℕ) {t : ℕ} (ht : 3 ≤ t) (k : ℕ) : 0 ≤ prefixBound ban b t k := by
  induction k generalizing t with
  | zero =>
    have htq : (3 : ℚ) ≤ t := by exact_mod_cast ht
    exact div_nonneg (by linarith) (by linarith)
  | succ k ih =>
    simp only [prefixBound]
    apply mul_nonneg _ (ih (by omega))
    split
    · exact le_trans zero_le_one (weight_ge_one (by omega))
    · norm_num

private theorem finite_fiber (ban : List ℕ) (b : ℕ) {t : ℕ} (ht : 3 ≤ t) (k : ℕ) (Q : Finset ℕ)
    (hq : ∀ x ∈ Q, ∃ i, 1 ≤ i ∧ x+1 = 2^i*t)
    (ha : ∀ x ∈ Q, eligible ban b x) : ∏ x ∈ Q, weight x ≤ prefixBound ban b t k := by
  classical
  induction k generalizing t Q with
  | zero => exact fiber_bound ht Q hq
  | succ k ih =>
    let x₀ := 2*t-1
    have hx₀ : x₀+1 = 2*t := by dsimp [x₀]; omega
    have tail : ∀ x ∈ Q.erase x₀, ∃ i, 1 ≤ i ∧ x+1 = 2^i*(2*t) := by
      intro x hx
      obtain ⟨hxne, hxq⟩ := Finset.mem_erase.mp hx
      obtain ⟨i,hi,he⟩ := hq x hxq
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hj : 1 ≤ j := by
        by_contra h
        have hj0 : j = 0 := by omega
        subst j
        simp at he
        omega
      exact ⟨j,hj,by simpa only [pow_succ, Nat.mul_assoc] using he⟩
    have hh := ih (by omega : 3 ≤ 2*t) (Q.erase x₀) tail
      (fun x hx => ha x (Finset.mem_of_mem_erase hx))
    change (∏ x ∈ Q, weight x) ≤ (if eligible ban b x₀ then weight x₀ else 1) * _
    by_cases hm : x₀ ∈ Q
    · rw [if_pos (ha x₀ hm), ← Finset.mul_prod_erase Q (fun x => weight x) hm]
      exact mul_le_mul_of_nonneg_left hh ((zero_le_one).trans (weight_ge_one (by omega)))
    · rw [Finset.erase_eq_of_notMem hm] at hh
      have h1 : (1 : ℚ) ≤ (if eligible ban b x₀ then weight x₀ else 1) := by
        split <;> first | exact weight_ge_one (by omega) | exact le_rfl
      exact hh.trans (le_mul_of_one_le_left (prefix_nonneg ban _ (by omega) _) h1)

private theorem bounded_leaves (ban : List ℕ) {b z : ℕ} (hz : z.Prime) (hz17 : 17 ≤ z) (L : Finset ℕ)
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x+1 → c=z)
    (ha : ∀ x ∈ L, z ∣ x+1 → eligible ban b x) :
    ∏ x ∈ L.filter (fun x => z ∣ x+1), weight x ≤
      (prefixBound ban b z 6 * prefixBound ban b (z^2) 6) * ((z:ℚ)^3 / ((z:ℚ)^3-3)) := by
  classical
  let T := L.filter (fun x => z ∣ x+1)
  let form (j x : ℕ) := ∃ k : ℕ, 1 ≤ k ∧ x+1 = 2^k*z^j
  have forms : ∀ x ∈ T, ∃ j, 1 ≤ j ∧ form j x := by
    intro x hx
    obtain ⟨hxL,hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨k,j,he⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=x+1) (z:=z) (by omega) (hleaf x hxL)
    refine ⟨j,?_,k,?_,he⟩
    · by_contra hj
      have h0 : j=0 := by omega
      rw [h0,pow_zero,mul_one] at he
      rw [he] at hxz
      have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hxz)
      omega
    · by_contra hk
      have h0 : k=0 := by omega
      rw [h0,pow_zero,one_mul] at he
      have ho := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have ho' : Odd (z^j) := Odd.pow (hz.odd_of_ne_two (by omega))
      rw [← he] at ho'
      obtain ⟨u,hu⟩ := ho
      obtain ⟨v,hv⟩ := ho'
      omega
  have good : ∀ x ∈ T, eligible ban b x := fun x hx =>
    ha x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  let T₁ := T.filter (form 1)
  let R := T.filter (fun x => ¬ form 1 x)
  let T₂ := R.filter (form 2)
  let T₃ := R.filter (fun x => ¬ form 2 x)
  have h₁ := finite_fiber ban b (by omega : 3 ≤ z) 6 T₁ (fun x hx => by
    have h : form 1 x := (Finset.mem_filter.mp hx).2
    simpa only [form, pow_one] using h)
    (fun x hx => good x (Finset.mem_filter.mp hx).1)
  have h₂ := finite_fiber ban b (by nlinarith : 3 ≤ z^2) 6 T₂
    (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun x hx => good x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
  have h₃ := zleaf_bound (z:=z) (by omega) 3 (by decide) T₃ (fun x hx => by
    obtain ⟨hr,h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨ht,h1⟩ := Finset.mem_filter.mp hr
    obtain ⟨j,hj,k,hk,he⟩ := forms x ht
    have hj1 : j ≠ 1 := fun e => h1 (e ▸ (show form j x from ⟨k,hk,he⟩))
    have hj2 : j ≠ 2 := fun e => h2 (e ▸ (show form j x from ⟨k,hk,he⟩))
    exact ⟨k,j,hk,by omega,he⟩)
  have eq : (∏ x ∈ T, weight x) = ((∏ x ∈ T₁, weight x)*(∏ x ∈ T₂, weight x))*(∏ x ∈ T₃, weight x) := by
    rw [mul_assoc, Finset.prod_filter_mul_prod_filter_not R (form 2),
      Finset.prod_filter_mul_prod_filter_not T (form 1)]
  change (∏ x ∈ T, weight x) ≤ _
  rw [eq]
  apply mul_le_mul (mul_le_mul h₁ h₂ _ _) h₃
  · exact Finset.prod_nonneg fun x hx => B_nonneg (hLp x
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).1.one_lt.le
  · exact mul_nonneg (prefix_nonneg ban _ (by omega) _) (prefix_nonneg ban _ (by nlinarith) _)
  · exact Finset.prod_nonneg fun x hx => B_nonneg (hLp x
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).1.one_lt.le
  · exact prefix_nonneg ban _ (by omega) _


private def extra (b : ℕ) : ℚ :=
  if b=130 then 128 / 127 * (4064 / 4062) else 1
private def core (b : ℕ) : ℚ := 8/5 * (16/13) * 1 * extra b * (2048/2047)
private def residual (b : ℕ) : List ℕ :=
  if b=130 then [11,13,17,19,23,41,53,71,79,83,97,139,157] else [11,13,17,19,37,79]

private def upper (ban : List ℕ) (b z : ℕ) : ℚ :=
  (1 + 1 / (2 : ℚ)^24) * (((1+17^8 : ℕ) : ℚ) / ((17^8 : ℕ) : ℚ)) *
    (core b * ((prefixBound ban b z 6 * prefixBound ban b (z^2) 6) * ((z:ℚ)^3 / ((z:ℚ)^3-3))))

private theorem core_pos (b) : 0 ≤ core b := by unfold core extra; split <;> norm_num

-- Evaluate the finite certificate by multiplying positive numerators and
-- denominators independently. Only natural-number arithmetic enters the table.
private def combine (u v : ℕ × ℕ) : ℕ × ℕ := (u.1*v.1,u.2*v.2)
private def value (u : ℕ × ℕ) : ℚ := (u.1:ℚ)/(u.2:ℚ)
private theorem combine_value (u v : ℕ × ℕ) : value (combine u v) = value u * value v := by
  simp only [value,combine,Nat.cast_mul,div_mul_div_comm]

private def prefixPair (ban : List ℕ) (b t : ℕ) : ℕ → ℕ × ℕ
  | 0 => (t,t-2)
  | k+1 => combine (if eligible ban b (2*t-1) then (t,t-1) else (1,1))
      (prefixPair ban b (2*t) k)

private theorem prefix_value (ban : List ℕ) (b : ℕ) {t : ℕ} (ht : 3 ≤ t) (k : ℕ) :
    value (prefixPair ban b t k) = prefixBound ban b t k := by
  induction k generalizing t with
  | zero => simp [prefixBound,prefixPair,value,Nat.cast_sub (by omega : 2 ≤ t)]
  | succ k ih =>
    simp only [prefixPair,combine_value,prefixBound,ih (by omega : 3 ≤ 2*t)]
    congr 1
    split
    · simp only [value,weight,Nat.cast_sub (by omega : 1 ≤ t),
        Nat.cast_sub (by omega : 1 ≤ 2*t),Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
      have htq : 3 ≤ (t : ℚ) := by exact_mod_cast ht
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    · norm_num [value]

private def fraction (ban : List ℕ) (b z : ℕ) : ℕ × ℕ :=
  combine (combine (2^24+1,2^24) (1+17^8,17^8))
    (combine (combine (128*2048,65*2047)
      (if b=130 then (128*4064,127*4062) else (1,1)))
      (combine (combine (prefixPair ban b z 6) (prefixPair ban b (z^2) 6)) (z^3,z^3-3)))

private theorem fraction_value (ban : List ℕ) (b z : ℕ) (h : 17 ≤ z) : value (fraction ban b z) = upper ban b z := by
  have h2 : 3 ≤ z^2 := by nlinarith
  have h3 : 3 ≤ z^3 := by nlinarith only [h, pow_le_pow_left₀ (by norm_num : (0:ℕ) ≤ 17) h 3]
  simp only [fraction,combine_value,prefix_value ban b (by omega : 3 ≤ z),prefix_value ban b h2,upper]
  unfold core extra
  split <;> norm_num [value,Nat.cast_sub h3]

/-- Each listed clause requires at least one ordinary prime divisor of n.
The indices distinguish the cases without and with the prime 127. -/
private def sourceRows (b : ℕ) : List (ℕ × List ℕ) :=
  if b=130 then
    [(17,[271, 577]), (17,[271, 1087, 2311]), (19,[151]), (23,[367]), (41,[163]), (53,[211]), (71,[283]), (79,[157]), (83,[331]), (97,[193]), (139,[277]), (157,[313]), (157,[5023])]
  else
    [(17,[67, 271]), (17,[67, 577]), (17,[67, 1087]), (19,[151]), (37,[73]), (79,[157]), (79,[631])]

private def shiftSources (b z : ℕ) : List (List ℕ) :=
  ((sourceRows b).filter (fun row => row.1 == z)).map Prod.snd

private theorem clause_mem {b z : ℕ} {s : List ℕ} (h : (z,s) ∈ sourceRows b) :
    s ∈ shiftSources b z := List.mem_map.mpr ⟨(z,s),List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩

private def closeRow (ban : List ℕ) (b z : ℕ) : Bool :=
  decide ((fraction ban b z).1 < 2*(fraction ban b z).2)
private def certified (b z : ℕ) : Bool :=
  if z ∈ residual b then (shiftSources b z).all (fun ban => closeRow ban b z)
  else closeRow [] b z

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem small_table (b z : ℕ) (hb : b=64 ∨ b=130) (hp : z.Prime) (h17 : 17 ≤ z)
    (h310 : z<310) : certified b z = true := by
  have table : ∀ i : Fin 310, 17 ≤ (i : ℕ) → Nat.Prime (i : ℕ) →
    certified 64 i = true ∧ certified 130 i = true := by decide +kernel
  have ht := table ⟨z,h310⟩ h17 hp
  rcases hb with rfl|rfl
  · exact ht.1
  · exact ht.2

private theorem row_lt {ban b z} (h17 : 17 ≤ z) (hr : closeRow ban b z = true) :
    upper ban b z < 2 := by
  have num : (fraction ban b z).1 < 2*(fraction ban b z).2 := of_decide_eq_true hr
  rw [← fraction_value ban b z h17, value, div_lt_iff₀]
  · exact_mod_cast num
  · exact_mod_cast (show 0 < (fraction ban b z).2 by omega)


private theorem candidates {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime) (hz17 : 17 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hzP : z ∉ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (hn13 : ∀ p ∈ P, ¬13 ∣ p+1)
    (hm4 : m%4=2) (hm : 24 ≤ m) (he : 8 ≤ e) :
    let b := if 127 ∈ P then 130 else 64
    z ∈ residual b ∧ ∀ s ∈ shiftSources b z, ∃ p ∈ s, p ∈ P := by
  classical
  let b := if 127 ∈ P then 130 else 64
  change z ∈ residual b ∧ ∀ s ∈ shiftSources b z, ∃ p ∈ s, p ∈ P
  have hb : b=64 ∨ b=130 := by dsimp [b]; split <;> simp
  obtain ⟨h3,h5,n5,only3⟩ := setup5 hP hz (by omega) E hm4
  have n31 := kill_7_13_31 hP hz E h3 h5 h7 h13
  have hex := saturated_weight hP hz hz17 E hzP h5 n5 h13 hn13 n31 (extra b)
    (by unfold extra; split <;> norm_num)
    (fun h => by simp only [b,if_pos h,extra,if_true])
  by_cases hbig : 310 ≤ z
  · exfalso
    apply table_finish (m:=m) (e:=e) (a0:=24) (Z0:=310) (e0:=8) (C:=core b)
      hP hz (by decide) hbig hm he (core_pos _) hex
    rcases hb with h|h <;> rw [h] <;> norm_num [core,extra]
  obtain ⟨L,hLP,hform,hmain⟩ := hex
  have ht := small_table b z hb hz hz17 (by omega)
  have exclude (ban : List ℕ) (absent : ∀ x ∈ ban, x ∉ P) (row : closeRow ban b z = true) : False := by
    have good : ∀ x ∈ L, z ∣ x+1 → eligible ban b x := by
      intro x hx hd
      have hxp := hLP hx
      have xp := (hP x hxp).1
      have hx0 : 0 < x := xp.pos
      have hzx : z ≤ x+1 := Nat.le_of_dvd (by omega) hd
      have hx127 : x ≠ 127 := by
        rintro rfl
        have h128 : z ∣ 2^7 := by norm_num at hd ⊢; exact hd
        have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h128)
        omega
      have cutoff : b < x := by
        by_contra hlt
        have hxq : (0:ℚ) < x := by exact_mod_cast hx0
        have hcut : x ≤ b := by omega
        by_cases on : 127 ∈ P
        · have cut : (x:ℚ) ≤ 130 := by exact_mod_cast (show x ≤ 130 by simpa [b,on] using hcut)
          apply lower_kill hP hz E (S:=insert x {3,5,7,13,127})
          · intro y hy
            simp only [Finset.mem_insert,Finset.mem_singleton] at hy
            rcases hy with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
          rw [Finset.prod_insert (by simpa using (show x≠3 ∧ x≠5 ∧ x≠7 ∧ x≠13 ∧ x≠127 by omega))]
          norm_num [Finset.prod_insert]
          field_simp
          linarith
        · have cut : (x:ℚ) ≤ 64 := by exact_mod_cast (show x ≤ 64 by simpa [b,on] using hcut)
          apply lower_kill hP hz E (S:=insert x {3,5,7,13})
          · intro y hy
            simp only [Finset.mem_insert,Finset.mem_singleton] at hy
            rcases hy with rfl|rfl|rfl|rfl|rfl <;> assumption
          rw [Finset.prod_insert (by simpa using (show x≠3 ∧ x≠5 ∧ x≠7 ∧ x≠13 by omega))]
          norm_num [Finset.prod_insert]
          field_simp
          linarith
      have avoid (d : ℕ) (h2 : 2 ≤ d) (h43 : d ≤ 43) : x % d ≠ 0 := by
        intro hdiv
        rcases (Nat.dvd_prime xp).mp (Nat.dvd_of_mod_eq_zero hdiv) with h|h <;> omega
      refine ⟨cutoff,?_,avoid 5 (by decide) (by decide),avoid 7 (by decide) (by decide),
        avoid 11 (by decide) (by decide),avoid 19 (by decide) (by decide),avoid 41 (by decide) (by decide),
        avoid 43 (by decide) (by decide), fun hmem => absent x hmem hxp⟩
      · by_contra bad
        by_cases h0 : x % 3 = 0
        · have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_three xp).mp (Nat.dvd_of_mod_eq_zero h0)
          omega
        have hh := only3 x hxp (by omega)
        omega
    have hZ := bounded_leaves ban hz hz17 L (fun x hx => hP x (hLP hx)) hform good
    exact table_close hm hmain (by positivity) (kk_le (by decide : 1≤17) hz17 he) (core_pos b)
      (Finset.prod_nonneg (fun x hx => B_nonneg (hP x (hLP (Finset.mem_filter.mp hx).1)).1.one_lt.le)) hZ
      (row_lt hz17 row)
  by_cases hres : z ∈ residual b
  · refine ⟨hres,?_⟩
    intro s hs
    by_contra hmiss
    push Not at hmiss
    have rows : (shiftSources b z).all (fun ban => closeRow ban b z) = true := by
      simpa only [certified,if_pos hres] using ht
    exact exclude s hmiss (List.all_eq_true.mp rows s hs)
  · exact (exclude [] (by simp) (by simpa only [certified,if_neg hres] using ht)).elim



def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → z ∈ ([11, 13, 17, 19, 37, 79] : List ℕ) → (¬ 127 ∣ n) →
    (∀ s : List ℕ, (z,s) ∈ ([(17,[67, 271]), (17,[67, 577]), (17,[67, 1087]), (19,[151]), (37,[73]), (79,[157]), (79,[631])] : List (ℕ × List ℕ)) → ∃ p ∈ s, p ∣ n) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) → n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → ∀ u : ℕ, 1 < u → padicValNat 2 n = 6 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) →
    (z ≠ 13 → ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → ¬13 ∣ p + 1) →
    padicValNat 2 n ≤ A


def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → z ∈ ([11, 13, 17, 19, 23, 41, 53, 71, 79, 83, 97, 139, 157] : List ℕ) → (127 ∣ n) →
    (∀ s : List ℕ, (z,s) ∈ ([(17,[271, 577]), (17,[271, 1087, 2311]), (19,[151]), (23,[367]), (41,[163]), (53,[211]), (71,[283]), (79,[157]), (83,[331]), (97,[193]), (139,[277]), (157,[313]), (157,[5023])] : List (ℕ × List ℕ)) → ∃ p ∈ s, p ∣ n) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) → n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → ∀ u : ℕ, 1 < u → padicValNat 2 n = 6 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) →
    (z ≠ 13 → ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → ¬13 ∣ p + 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1.H2 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 23 (max A B),?_⟩
  intro n h z hz lo hi uniq he hm h20 h28 h3 h5 h7 h13 u hu hu' hpr hs13
  by_cases sm : padicValNat 2 n ≤ 23
  · exact sm.trans (le_max_left _ _)
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' uniq
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({z} : Finset ℕ))
  have mem (p : ℕ) (hp : p.Prime) (hn2 : p ≠ 2) (hnz : p ≠ z) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hn2, Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩⟩,
      by simpa using hnz⟩
  have getD {p} (hp : p ∈ P) := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have hzP : z ∉ P := fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self z)
  obtain ⟨hP,E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨hz,hzn,h.2.ne'⟩) (by omega) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let b := if 127 ∈ P then 130 else 64
  have res : z ∈ residual b ∧ ∀ s ∈ shiftSources b z, ∃ p ∈ s, p ∈ P := by
    by_cases h17 : 17 ≤ z
    · have he2 := (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((uniq z).mpr rfl).2.2
      exact candidates hP hz h17 E hzP (mem 7 (by decide) (by decide) (by omega) h7)
        (mem 13 (by decide) (by decide) (by omega) h13)
        (fun p hp => hs13 (by omega) p (hP p hp).1 (hP p hp).2
          (by simpa using (Finset.mem_filter.mp hp).2) (getD hp)) hm (by omega) (by omega)
    · have tab : ∀ i : Fin 17, 11 ≤ (i:ℕ) → Nat.Prime (i:ℕ) → (i:ℕ)=11 ∨ (i:ℕ)=13 := by decide
      have hsmall : z=11 ∨ z=13 := tab ⟨z,by omega⟩ lo hz
      rcases hsmall with hh|hh <;> rw [hh] <;> dsimp [b] <;> split <;> simp [residual, shiftSources, sourceRows]
  by_cases hd : 127 ∣ n
  · have hz127 : z ≠ 127 := by
      rintro rfl
      have hmem := res.1
      dsimp [b] at hmem
      split at hmem <;> contradiction
    have h127 := mem 127 (by decide) (by decide) (Ne.symm hz127) hd
    dsimp only [b] at res
    rw [if_pos h127] at res
    exact (hB n h z hz res.1 hd (fun s hs => by
      obtain ⟨p,hp,hq⟩ := res.2 s (clause_mem hs)
      exact ⟨p,hp,getD hq⟩) uniq he hm h20 h28 h3 h5 h7 h13 u hu hu' hpr hs13).trans
      ((le_max_right A B).trans (le_max_right 23 _))
  · have h127 : 127 ∉ P := fun hp => hd (getD hp)
    dsimp only [b] at res
    rw [if_neg h127] at res
    exact (hA n h z hz res.1 hd (fun s hs => by
      obtain ⟨p,hp,hq⟩ := res.2 s (clause_mem hs)
      exact ⟨p,hp,getD hq⟩) uniq he hm h20 h28 h3 h5 h7 h13 u hu hu' hpr hs13).trans
      ((le_max_left A B).trans (le_max_right 23 _))


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1
