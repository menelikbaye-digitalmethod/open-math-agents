import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2

-- Prime certificates and successor chains adapt the merged exponent-five
-- FurtherFermatExclusions and exponent-764 FermatSeeds developments.
-- This file proves both exclusions for every exponent of the repeated prime 3.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2_H3_R2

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

theorem prime_1529992420282859521 : Nat.Prime 1529992420282859521 := by
  refine prime_of_lucas_list 1529992420282859521 11 [(2, 45), (3, 1), (5, 1), (13, 1), (223, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
theorem prime_733985329951 : Nat.Prime 733985329951 := by
  refine prime_of_lucas_list 733985329951 3 [(2, 1), (3, 3), (5, 2), (23, 1), (37, 1), (131, 1), (4877, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
theorem prime_69545110012857251 : Nat.Prime 69545110012857251 := by
  refine prime_of_lucas_list 69545110012857251 2 [(2, 1), (5, 3), (379, 1), (733985329951, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_733985329951, by reduce_mod_char; decide +kernel⟩
theorem prime_9011 : Nat.Prime 9011 := by
  refine prime_of_lucas_list 9011 2 [(2, 1), (5, 1), (17, 1), (53, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
theorem prime_23447 : Nat.Prime 23447 := by
  refine prime_of_lucas_list 23447 5 [(2, 1), (19, 1), (617, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
theorem prime_341852523707 : Nat.Prime 341852523707 := by
  refine prime_of_lucas_list 341852523707 2 [(2, 1), (809, 1), (9011, 1), (23447, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_9011, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_23447, by reduce_mod_char; decide +kernel⟩
theorem prime_26713 : Nat.Prime 26713 := by
  refine prime_of_lucas_list 26713 10 [(2, 3), (3, 2), (7, 1), (53, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
theorem prime_5235749 : Nat.Prime 5235749 := by
  refine prime_of_lucas_list 5235749 2 [(2, 2), (7, 2), (26713, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_26713, by reduce_mod_char; decide +kernel⟩
theorem prime_5034929 : Nat.Prime 5034929 := by
  refine prime_of_lucas_list 5034929 6 [(2, 4), (109, 1), (2887, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
theorem prime_161117729 : Nat.Prime 161117729 := by
  refine prime_of_lucas_list 161117729 3 [(2, 5), (5034929, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_5034929, by reduce_mod_char; decide +kernel⟩
theorem prime_1288941833 : Nat.Prime 1288941833 := by
  refine prime_of_lucas_list 1288941833 3 [(2, 3), (161117729, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_161117729, by reduce_mod_char; decide +kernel⟩
theorem prime_7482850493766970889994241 : Nat.Prime 7482850493766970889994241 := by
  refine prime_of_lucas_list 7482850493766970889994241 21 [(2, 45), (3, 1), (5, 1), (11, 1), (1288941833, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_1288941833, by reduce_mod_char; decide +kernel⟩
theorem prime_23339 : Nat.Prime 23339 := by
  refine prime_of_lucas_list 23339 2 [(2, 1), (7, 1), (1667, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

theorem dvd_F42 : 1529992420282859521 ∣ 2 ^ 2 ^ 42 + 1 :=
  dvd_fermat_of_iter 1529992420282859521 42 (by decide +kernel)

theorem dvd_F43 : 7482850493766970889994241 ∣ 2 ^ 2 ^ 43 + 1 :=
  dvd_fermat_of_iter 7482850493766970889994241 43 (by decide +kernel)

theorem k_fermat_42 {e m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 2 ^ 42 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have gF : 1529992420282859521 ∈ P :=
    S2 1529992420282859521 prime_1529992420282859521
      (by norm_num) (hnz (by norm_num)) (dvd_F42.trans hd)
  have g695 : 69545110012857251 ∈ P :=
    S1 69545110012857251 prime_69545110012857251 (by norm_num) (hnz (by norm_num))
      1529992420282859521 gF (by norm_num)
  have g341 : 341852523707 ∈ P :=
    S1 341852523707 prime_341852523707 (by norm_num) (hnz (by norm_num))
      69545110012857251 g695 (by norm_num)
  have g523 : 5235749 ∈ P :=
    S1 5235749 prime_5235749 (by norm_num) (hnz (by norm_num))
      341852523707 g341 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5235749 g523 (by norm_num)

theorem k_fermat_43 {e m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 2 ^ 43 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have gF : 7482850493766970889994241 ∈ P :=
    S2 7482850493766970889994241 prime_7482850493766970889994241
      (by norm_num) (hnz (by norm_num)) (dvd_F43.trans hd)
  have g23339 : 23339 ∈ P :=
    S1 23339 prime_23339 (by norm_num) (hnz (by norm_num))
      7482850493766970889994241 gF (by norm_num)
  have g389 : 389 ∈ P :=
    S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 23339 g23339 (by norm_num)
  have heq := S3 5 (by norm_num) (by norm_num) (hnz (by norm_num))
    23339 g23339 389 g389 (by norm_num) (by norm_num)
  norm_num at heq


theorem not_level42 (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    padicValNat 2 n % 2 ^ 43 ≠ 2 ^ 42 := by
  intro hl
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
  apply k_fermat_42 hP E
  exact two_pow_add_one_dvd_of_odd_mul (by
    simpa [show 2 * 2 ^ 42 = 2 ^ 43 from by norm_num] using hl)


theorem not_level43 (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    padicValNat 2 n % 2 ^ 44 ≠ 2 ^ 43 := by
  intro hl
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
  apply k_fermat_43 hP E
  exact two_pow_add_one_dvd_of_odd_mul (by
    simpa [show 2 * 2 ^ 43 = 2 ^ 44 from by norm_num] using hl)


def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    2 ^ 40 ∣ padicValNat 2 n → ¬ 2 ^ 42 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    2 ^ 44 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he hdvd40 => ?_⟩
  by_cases hdvd42 : 2 ^ 42 ∣ padicValNat 2 n
  · have h42 : padicValNat 2 n % 2 ^ 42 = 0 := Nat.mod_eq_zero_of_dvd hdvd42
    have ne42 : padicValNat 2 n % (2 * 2 ^ 42) ≠ 2 ^ 42 := by
      simpa [show 2 * 2 ^ 42 = 2 ^ 43 from by norm_num] using not_level42 n h hiff
    have h43 : padicValNat 2 n % 2 ^ 43 = 0 := by
      simpa [show 2 * 2 ^ 42 = 2 ^ 43 from by norm_num] using
        dbl (k := 2 ^ 42) (by norm_num) h42 ne42
    have ne43 : padicValNat 2 n % (2 * 2 ^ 43) ≠ 2 ^ 43 := by
      simpa [show 2 * 2 ^ 43 = 2 ^ 44 from by norm_num] using not_level43 n h hiff
    have h44 : padicValNat 2 n % 2 ^ 44 = 0 := by
      simpa [show 2 * 2 ^ 43 = 2 ^ 44 from by norm_num] using
        dbl (k := 2 ^ 43) (by norm_num) h43 ne43
    exact (h2 n h hiff he (Nat.dvd_of_mod_eq_zero h44)).trans (le_max_right _ _)
  · exact (h1 n h hiff he hdvd40 hdvd42).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2_H3_R2
