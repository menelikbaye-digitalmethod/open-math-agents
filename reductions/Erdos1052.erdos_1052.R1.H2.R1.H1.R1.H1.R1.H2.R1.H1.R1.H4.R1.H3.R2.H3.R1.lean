import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2

-- The Lucas and iterated-squaring certificate is adapted from the merged
-- FurtherFermatExclusions reduction for the exponent-five branch.
-- Published factor: Luigi Morelli, 2021, Fermat Search factor table.
-- The new prime-successor chain applies to every exponent of the repeated prime 3.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2_H3_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1 hiding H1 H2 H3 H4 main

lemma prime_of_lucas_list (n g : ℕ) (f : List (ℕ × ℕ))
    (hf : n-1 = (f.map fun x => x.1 ^ x.2).prod)
    (hunit : (g : ZMod n)^(n-1) = 1)
    (hcert : ∀ x ∈ f, x.1.Prime ∧ (g : ZMod n)^((n-1)/x.1) ≠ 1) :
    n.Prime := by
  refine lucas_primality n (g : ZMod n) hunit ?_
  intro q hq hd
  rw [hf] at hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hxprime, hxpow⟩ := hcert x hx
  have he := (Nat.prime_dvd_prime_iff_eq hq hxprime).mp (hq.dvd_of_dvd_pow hqr)
  rwa [he]

lemma iter_sq_mod (p k : ℕ) :
    (fun r => r ^ 2 % p)^[k] (2 % p) = 2 ^ (2 ^ k) % p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

lemma dvd_fermat_of_iter (p t : ℕ)
    (h : (fun r => r ^ 2 % p)^[t] (2 % p) + 1 = p) : p ∣ 2 ^ (2 ^ t) + 1 := by
  rw [iter_sq_mod] at h
  have split := Nat.div_add_mod (2 ^ (2 ^ t)) p
  refine ⟨2 ^ (2 ^ t) / p + 1, ?_⟩
  rw [mul_add, mul_one]
  omega

theorem prime_3581 : Nat.Prime 3581 := by
  refine prime_of_lucas_list 3581 2 [(2, 2), (5, 1), (179, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

theorem prime_20756044900397 : Nat.Prime 20756044900397 := by
  refine prime_of_lucas_list 20756044900397 2 [(2, 2), (13, 1), (151, 1), (877, 1), (1487, 1), (2027, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

theorem prime_326895348124320718380574179329 : Nat.Prime 326895348124320718380574179329 := by
  refine prime_of_lucas_list 326895348124320718380574179329 3 [(2, 42), (3581, 1), (20756044900397, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_3581, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_20756044900397, by reduce_mod_char; decide +kernel⟩

theorem prime_5220107 : Nat.Prime 5220107 := by
  refine prime_of_lucas_list 5220107 2 [(2, 1), (197, 1), (13249, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

theorem dvd_F40 : 326895348124320718380574179329 ∣ 2 ^ 2 ^ 40 + 1 :=
  dvd_fermat_of_iter 326895348124320718380574179329 40 (by decide +kernel)

theorem k_fermat_40 {e m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 2 ^ 40 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have gF : 326895348124320718380574179329 ∈ P :=
    S2 326895348124320718380574179329 prime_326895348124320718380574179329
      (by norm_num) (hnz (by norm_num)) (dvd_F40.trans hd)
  have g5220107 : 5220107 ∈ P :=
    S1 5220107 prime_5220107 (by norm_num) (hnz (by norm_num))
      326895348124320718380574179329 gF (by norm_num)
  have g3919 : 3919 ∈ P :=
    S1 3919 (by norm_num) (by norm_num) (hnz (by norm_num)) 5220107 g5220107 (by norm_num)
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3919 g3919 (by norm_num)

theorem not_level40 (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    padicValNat 2 n % 2 ^ 41 ≠ 2 ^ 40 := by
  intro h40
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hge =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hge⟩)
    omega
  have h3sq : 3 ^ 2 ∣ n := ((hiff 3).mpr rfl).2.2
  have h3n : 3 ∣ n := (by norm_num : 3 ∣ 3 ^ 2).trans h3sq
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  rw [ha] at E
  apply k_fermat_40 hP E
  exact two_pow_add_one_dvd_of_odd_mul (by
    simpa [show 2 * 2 ^ 40 = 2 ^ 41 from by norm_num] using h40)



def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 ^ 42 = 2 ^ 41 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    2 ^ 42 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he hdvd40 => ?_⟩
  have h40 : padicValNat 2 n % 2 ^ 40 = 0 := Nat.mod_eq_zero_of_dvd hdvd40
  have ne40 : padicValNat 2 n % (2 * 2 ^ 40) ≠ 2 ^ 40 := by
    simpa [show 2 * 2 ^ 40 = 2 ^ 41 from by norm_num] using not_level40 n h hiff
  have h41 : padicValNat 2 n % 2 ^ 41 = 0 := by
    simpa [show 2 * 2 ^ 40 = 2 ^ 41 from by norm_num] using
      dbl (k := 2 ^ 40) (by norm_num) h40 ne40
  by_cases c41 : padicValNat 2 n % 2 ^ 42 = 2 ^ 41
  · exact (h1 n h hiff he c41).trans (le_max_left _ _)
  · have h42 : padicValNat 2 n % 2 ^ 42 = 0 := by
      have ne41 : padicValNat 2 n % (2 * 2 ^ 41) ≠ 2 ^ 41 := by
        simpa [show 2 * 2 ^ 41 = 2 ^ 42 from by norm_num] using c41
      simpa [show 2 * 2 ^ 41 = 2 ^ 42 from by norm_num] using
        dbl (k := 2 ^ 41) (by norm_num) h41 ne41
    exact (h2 n h hiff he (Nat.dvd_of_mod_eq_zero h42)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2_H3_R1
