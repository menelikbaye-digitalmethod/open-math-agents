import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H2_R1
import Mathlib

/-!
Author: Robert Leshner (rleshner), with AI assistance.
Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R2.H2.R1.H1:
cardinality bound `S.card ≤ 121` from `65537 ∈ S`, 37 binary-divisor exclusions via
forced repeated primes violating `∏_{p ∈ S} (1 + 5/p) ≤ 5001/5000`, and even-exponent
membership for the four phase factors of `1 + 65537^(2^j)`.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

private lemma one_add_pow_dvd_of_mod {b m e : ℕ} (h : e % (2 * m) = m) :
    1 + b ^ m ∣ 1 + b ^ e := by
  obtain ⟨t, ht⟩ : ∃ t, e = m * (2 * t + 1) := ⟨e / (2 * m), by
    have := Nat.div_add_mod e (2 * m)
    rw [h] at this; linarith⟩
  have h1 := Odd.nat_add_dvd_pow_add_pow (b ^ m) 1 ⟨t, rfl⟩
  rw [ht, pow_mul, add_comm 1 (b ^ m), add_comm 1 ((b ^ m) ^ (2 * t + 1))]
  simpa [one_pow] using h1

private lemma dvd_one_add_pow_zmod {p b e : ℕ} (h : (1 : ZMod p) + (b : ZMod p) ^ e = 0) :
    p ∣ 1 + b ^ e := by
  rw [← ZMod.natCast_eq_zero_iff]
  simpa using h

private lemma zmod_ne_one_of_eq {p r : ℕ} {x : ZMod p} (hx : x = (r : ZMod p))
    (hr : r % p ≠ 1 % p) : x ≠ 1 := by
  intro h1
  have hcast : ((r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa [hx] using h1
  exact hr ((ZMod.natCast_eq_natCast_iff' r 1 p).mp hcast)

private lemma prod_dvd_cov (m : ℕ) (qs : List ℕ) (exps : List ℕ)
    (hprod : m = (List.zipWith (· ^ ·) qs exps).prod)
    (hpr : ∀ q ∈ qs, q.Prime) : ∀ q : ℕ, q.Prime → q ∣ m → q ∈ qs := by
  intro q hq hdvd
  rw [hprod] at hdvd
  clear hprod
  induction qs generalizing exps with
  | nil => simp at hdvd; exact absurd hdvd hq.ne_one
  | cons r rs ih =>
    cases exps with
    | nil => simp at hdvd; exact absurd hdvd hq.ne_one
    | cons e es =>
      simp only [List.zipWith_cons_cons, List.prod_cons] at hdvd
      rcases hq.dvd_mul.mp hdvd with h1 | h2
      · have hr : r.Prime := hpr r (by simp)
        have heq := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h1)
        simp [heq]
      · exact List.mem_cons_of_mem r (ih es (fun x hx => hpr x (List.mem_cons_of_mem r hx)) h2)

private lemma pr_2 : Nat.Prime 2 := by decide +kernel
private lemma pr_3 : Nat.Prime 3 := by decide +kernel
private lemma pr_5 : Nat.Prime 5 := by decide +kernel
private lemma pr_7 : Nat.Prime 7 := by decide +kernel
private lemma pr_11 : Nat.Prime 11 := by decide +kernel
private lemma pr_13 : Nat.Prime 13 := by decide +kernel
private lemma pr_19 : Nat.Prime 19 := by decide +kernel
private lemma pr_23 : Nat.Prime 23 := by decide +kernel
private lemma pr_29 : Nat.Prime 29 := by decide +kernel
private lemma pr_37 : Nat.Prime 37 := by decide +kernel
private lemma pr_53 : Nat.Prime 53 := by decide +kernel
private lemma pr_61 : Nat.Prime 61 := by decide +kernel
private lemma pr_67 : Nat.Prime 67 := by decide +kernel
private lemma pr_71 : Nat.Prime 71 := by decide +kernel
private lemma pr_83 : Nat.Prime 83 := by decide +kernel
private lemma pr_97 : Nat.Prime 97 := by decide +kernel
private lemma pr_113 : Nat.Prime 113 := by decide +kernel
private lemma pr_131 : Nat.Prime 131 := by decide +kernel
private lemma pr_149 : Nat.Prime 149 := by decide +kernel
private lemma pr_167 : Nat.Prime 167 := by decide +kernel
private lemma pr_173 : Nat.Prime 173 := by decide +kernel
private lemma pr_179 : Nat.Prime 179 := by decide +kernel
private lemma pr_191 : Nat.Prime 191 := by decide +kernel
private lemma pr_223 : Nat.Prime 223 := by decide +kernel
private lemma pr_257 : Nat.Prime 257 := by decide +kernel
private lemma pr_307 : Nat.Prime 307 := by decide +kernel
private lemma pr_347 : Nat.Prime 347 := by decide +kernel
private lemma pr_353 : Nat.Prime 353 := by decide +kernel
private lemma pr_401 : Nat.Prime 401 := by decide +kernel
private lemma pr_421 : Nat.Prime 421 := by decide +kernel
private lemma pr_439 : Nat.Prime 439 := by decide +kernel
private lemma pr_463 : Nat.Prime 463 := by decide +kernel
private lemma pr_509 : Nat.Prime 509 := by decide +kernel
private lemma pr_577 : Nat.Prime 577 := by decide +kernel
private lemma pr_661 : Nat.Prime 661 := by decide +kernel
private lemma pr_709 : Nat.Prime 709 := by decide +kernel
private lemma pr_757 : Nat.Prime 757 := by decide +kernel
private lemma pr_17761 : Nat.Prime 17761 := by
  refine lucas_primality 17761 (19 : ZMod 17761) (by rw [show 17761 - 1 = 17760 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 3, 5, 37] : List ℕ) := by
    refine prod_dvd_cov 17760 [2, 3, 5, 37] [5, 1, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_37
  simp at hcov
  rcases hcov with rfl | rfl | rfl | rfl
  · rw [show (17761 - 1) / 2 = 8880 by norm_num]; exact zmod_ne_one_of_eq (r := 17760) (by reduce_mod_char) (by norm_num)
  · rw [show (17761 - 1) / 3 = 5920 by norm_num]; exact zmod_ne_one_of_eq (r := 14924) (by reduce_mod_char) (by norm_num)
  · rw [show (17761 - 1) / 5 = 3552 by norm_num]; exact zmod_ne_one_of_eq (r := 4534) (by reduce_mod_char) (by norm_num)
  · rw [show (17761 - 1) / 37 = 480 by norm_num]; exact zmod_ne_one_of_eq (r := 13872) (by reduce_mod_char) (by norm_num)
private lemma pr_28097 : Nat.Prime 28097 := by
  refine lucas_primality 28097 (3 : ZMod 28097) (by rw [show 28097 - 1 = 28096 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 439] : List ℕ) := by
    refine prod_dvd_cov 28096 [2, 439] [6, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl
    · exact pr_2
    · exact pr_439
  simp at hcov
  rcases hcov with rfl | rfl
  · rw [show (28097 - 1) / 2 = 14048 by norm_num]; exact zmod_ne_one_of_eq (r := 28096) (by reduce_mod_char) (by norm_num)
  · rw [show (28097 - 1) / 439 = 64 by norm_num]; exact zmod_ne_one_of_eq (r := 12185) (by reduce_mod_char) (by norm_num)
private lemma pr_29633 : Nat.Prime 29633 := by
  refine lucas_primality 29633 (3 : ZMod 29633) (by rw [show 29633 - 1 = 29632 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 463] : List ℕ) := by
    refine prod_dvd_cov 29632 [2, 463] [6, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl
    · exact pr_2
    · exact pr_463
  simp at hcov
  rcases hcov with rfl | rfl
  · rw [show (29633 - 1) / 2 = 14816 by norm_num]; exact zmod_ne_one_of_eq (r := 29632) (by reduce_mod_char) (by norm_num)
  · rw [show (29633 - 1) / 463 = 64 by norm_num]; exact zmod_ne_one_of_eq (r := 6610) (by reduce_mod_char) (by norm_num)
private lemma pr_33889 : Nat.Prime 33889 := by
  refine lucas_primality 33889 (13 : ZMod 33889) (by rw [show 33889 - 1 = 33888 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 3, 353] : List ℕ) := by
    refine prod_dvd_cov 33888 [2, 3, 353] [5, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_353
  simp at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (33889 - 1) / 2 = 16944 by norm_num]; exact zmod_ne_one_of_eq (r := 33888) (by reduce_mod_char) (by norm_num)
  · rw [show (33889 - 1) / 3 = 11296 by norm_num]; exact zmod_ne_one_of_eq (r := 13943) (by reduce_mod_char) (by norm_num)
  · rw [show (33889 - 1) / 353 = 96 by norm_num]; exact zmod_ne_one_of_eq (r := 12635) (by reduce_mod_char) (by norm_num)
private lemma pr_35521 : Nat.Prime 35521 := by
  refine lucas_primality 35521 (7 : ZMod 35521) (by rw [show 35521 - 1 = 35520 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 3, 5, 37] : List ℕ) := by
    refine prod_dvd_cov 35520 [2, 3, 5, 37] [6, 1, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_37
  simp at hcov
  rcases hcov with rfl | rfl | rfl | rfl
  · rw [show (35521 - 1) / 2 = 17760 by norm_num]; exact zmod_ne_one_of_eq (r := 35520) (by reduce_mod_char) (by norm_num)
  · rw [show (35521 - 1) / 3 = 11840 by norm_num]; exact zmod_ne_one_of_eq (r := 25489) (by reduce_mod_char) (by norm_num)
  · rw [show (35521 - 1) / 5 = 7104 by norm_num]; exact zmod_ne_one_of_eq (r := 6499) (by reduce_mod_char) (by norm_num)
  · rw [show (35521 - 1) / 37 = 960 by norm_num]; exact zmod_ne_one_of_eq (r := 15789) (by reduce_mod_char) (by norm_num)
private lemma pr_36161 : Nat.Prime 36161 := by
  refine lucas_primality 36161 (3 : ZMod 36161) (by rw [show 36161 - 1 = 36160 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 5, 113] : List ℕ) := by
    refine prod_dvd_cov 36160 [2, 5, 113] [6, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_113
  simp at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (36161 - 1) / 2 = 18080 by norm_num]; exact zmod_ne_one_of_eq (r := 36160) (by reduce_mod_char) (by norm_num)
  · rw [show (36161 - 1) / 5 = 7232 by norm_num]; exact zmod_ne_one_of_eq (r := 14921) (by reduce_mod_char) (by norm_num)
  · rw [show (36161 - 1) / 113 = 320 by norm_num]; exact zmod_ne_one_of_eq (r := 30504) (by reduce_mod_char) (by norm_num)
private lemma pr_36929 : Nat.Prime 36929 := by
  refine lucas_primality 36929 (3 : ZMod 36929) (by rw [show 36929 - 1 = 36928 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 577] : List ℕ) := by
    refine prod_dvd_cov 36928 [2, 577] [6, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl
    · exact pr_2
    · exact pr_577
  simp at hcov
  rcases hcov with rfl | rfl
  · rw [show (36929 - 1) / 2 = 18464 by norm_num]; exact zmod_ne_one_of_eq (r := 36928) (by reduce_mod_char) (by norm_num)
  · rw [show (36929 - 1) / 577 = 64 by norm_num]; exact zmod_ne_one_of_eq (r := 17678) (by reduce_mod_char) (by norm_num)
private lemma pr_42689 : Nat.Prime 42689 := by
  refine lucas_primality 42689 (3 : ZMod 42689) (by rw [show 42689 - 1 = 42688 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 23, 29] : List ℕ) := by
    refine prod_dvd_cov 42688 [2, 23, 29] [6, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_23
    · exact pr_29
  simp at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (42689 - 1) / 2 = 21344 by norm_num]; exact zmod_ne_one_of_eq (r := 42688) (by reduce_mod_char) (by norm_num)
  · rw [show (42689 - 1) / 23 = 1856 by norm_num]; exact zmod_ne_one_of_eq (r := 21529) (by reduce_mod_char) (by norm_num)
  · rw [show (42689 - 1) / 29 = 1472 by norm_num]; exact zmod_ne_one_of_eq (r := 11797) (by reduce_mod_char) (by norm_num)
private lemma pr_44417 : Nat.Prime 44417 := by
  refine lucas_primality 44417 (3 : ZMod 44417) (by rw [show 44417 - 1 = 44416 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 347] : List ℕ) := by
    refine prod_dvd_cov 44416 [2, 347] [7, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl
    · exact pr_2
    · exact pr_347
  simp at hcov
  rcases hcov with rfl | rfl
  · rw [show (44417 - 1) / 2 = 22208 by norm_num]; exact zmod_ne_one_of_eq (r := 44416) (by reduce_mod_char) (by norm_num)
  · rw [show (44417 - 1) / 347 = 128 by norm_num]; exact zmod_ne_one_of_eq (r := 8469) (by reduce_mod_char) (by norm_num)
private lemma pr_45377 : Nat.Prime 45377 := by
  refine lucas_primality 45377 (3 : ZMod 45377) (by rw [show 45377 - 1 = 45376 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 709] : List ℕ) := by
    refine prod_dvd_cov 45376 [2, 709] [6, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl
    · exact pr_2
    · exact pr_709
  simp at hcov
  rcases hcov with rfl | rfl
  · rw [show (45377 - 1) / 2 = 22688 by norm_num]; exact zmod_ne_one_of_eq (r := 45376) (by reduce_mod_char) (by norm_num)
  · rw [show (45377 - 1) / 709 = 64 by norm_num]; exact zmod_ne_one_of_eq (r := 42934) (by reduce_mod_char) (by norm_num)
private lemma pr_47681 : Nat.Prime 47681 := by
  refine lucas_primality 47681 (3 : ZMod 47681) (by rw [show 47681 - 1 = 47680 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 5, 149] : List ℕ) := by
    refine prod_dvd_cov 47680 [2, 5, 149] [6, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_149
  simp at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (47681 - 1) / 2 = 23840 by norm_num]; exact zmod_ne_one_of_eq (r := 47680) (by reduce_mod_char) (by norm_num)
  · rw [show (47681 - 1) / 5 = 9536 by norm_num]; exact zmod_ne_one_of_eq (r := 32072) (by reduce_mod_char) (by norm_num)
  · rw [show (47681 - 1) / 149 = 320 by norm_num]; exact zmod_ne_one_of_eq (r := 9824) (by reduce_mod_char) (by norm_num)
private lemma pr_48449 : Nat.Prime 48449 := by
  refine lucas_primality 48449 (3 : ZMod 48449) (by rw [show 48449 - 1 = 48448 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 757] : List ℕ) := by
    refine prod_dvd_cov 48448 [2, 757] [6, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl
    · exact pr_2
    · exact pr_757
  simp at hcov
  rcases hcov with rfl | rfl
  · rw [show (48449 - 1) / 2 = 24224 by norm_num]; exact zmod_ne_one_of_eq (r := 48448) (by reduce_mod_char) (by norm_num)
  · rw [show (48449 - 1) / 757 = 64 by norm_num]; exact zmod_ne_one_of_eq (r := 35006) (by reduce_mod_char) (by norm_num)
private lemma pr_51329 : Nat.Prime 51329 := by
  refine lucas_primality 51329 (3 : ZMod 51329) (by rw [show 51329 - 1 = 51328 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 401] : List ℕ) := by
    refine prod_dvd_cov 51328 [2, 401] [7, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl
    · exact pr_2
    · exact pr_401
  simp at hcov
  rcases hcov with rfl | rfl
  · rw [show (51329 - 1) / 2 = 25664 by norm_num]; exact zmod_ne_one_of_eq (r := 51328) (by reduce_mod_char) (by norm_num)
  · rw [show (51329 - 1) / 401 = 128 by norm_num]; exact zmod_ne_one_of_eq (r := 29222) (by reduce_mod_char) (by norm_num)
private lemma pr_53441 : Nat.Prime 53441 := by
  refine lucas_primality 53441 (3 : ZMod 53441) (by rw [show 53441 - 1 = 53440 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 5, 167] : List ℕ) := by
    refine prod_dvd_cov 53440 [2, 5, 167] [6, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_167
  simp at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (53441 - 1) / 2 = 26720 by norm_num]; exact zmod_ne_one_of_eq (r := 53440) (by reduce_mod_char) (by norm_num)
  · rw [show (53441 - 1) / 5 = 10688 by norm_num]; exact zmod_ne_one_of_eq (r := 13731) (by reduce_mod_char) (by norm_num)
  · rw [show (53441 - 1) / 167 = 320 by norm_num]; exact zmod_ne_one_of_eq (r := 51017) (by reduce_mod_char) (by norm_num)
private lemma pr_61121 : Nat.Prime 61121 := by
  refine lucas_primality 61121 (3 : ZMod 61121) (by rw [show 61121 - 1 = 61120 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 5, 191] : List ℕ) := by
    refine prod_dvd_cov 61120 [2, 5, 191] [6, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_191
  simp at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (61121 - 1) / 2 = 30560 by norm_num]; exact zmod_ne_one_of_eq (r := 61120) (by reduce_mod_char) (by norm_num)
  · rw [show (61121 - 1) / 5 = 12224 by norm_num]; exact zmod_ne_one_of_eq (r := 53498) (by reduce_mod_char) (by norm_num)
  · rw [show (61121 - 1) / 191 = 320 by norm_num]; exact zmod_ne_one_of_eq (r := 23668) (by reduce_mod_char) (by norm_num)
private lemma pr_65537 : Nat.Prime 65537 := by
  refine lucas_primality 65537 (3 : ZMod 65537) (by rw [show 65537 - 1 = 65536 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2] : List ℕ) := by
    refine prod_dvd_cov 65536 [2] [16] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    subst hr; exact pr_2
  simp at hcov
  subst hcov
  rw [show (65537 - 1) / 2 = 32768 by norm_num]; exact zmod_ne_one_of_eq (r := 65536) (by reduce_mod_char) (by norm_num)
private lemma pr_67073 : Nat.Prime 67073 := by
  refine lucas_primality 67073 (3 : ZMod 67073) (by rw [show 67073 - 1 = 67072 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 131] : List ℕ) := by
    refine prod_dvd_cov 67072 [2, 131] [9, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl
    · exact pr_2
    · exact pr_131
  simp at hcov
  rcases hcov with rfl | rfl
  · rw [show (67073 - 1) / 2 = 33536 by norm_num]; exact zmod_ne_one_of_eq (r := 67072) (by reduce_mod_char) (by norm_num)
  · rw [show (67073 - 1) / 131 = 512 by norm_num]; exact zmod_ne_one_of_eq (r := 44703) (by reduce_mod_char) (by norm_num)
private lemma pr_67777 : Nat.Prime 67777 := by
  refine lucas_primality 67777 (5 : ZMod 67777) (by rw [show 67777 - 1 = 67776 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 3, 353] : List ℕ) := by
    refine prod_dvd_cov 67776 [2, 3, 353] [6, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_353
  simp at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (67777 - 1) / 2 = 33888 by norm_num]; exact zmod_ne_one_of_eq (r := 67776) (by reduce_mod_char) (by norm_num)
  · rw [show (67777 - 1) / 3 = 22592 by norm_num]; exact zmod_ne_one_of_eq (r := 9889) (by reduce_mod_char) (by norm_num)
  · rw [show (67777 - 1) / 353 = 192 by norm_num]; exact zmod_ne_one_of_eq (r := 17898) (by reduce_mod_char) (by norm_num)
private lemma pr_70529 : Nat.Prime 70529 := by
  refine lucas_primality 70529 (3 : ZMod 70529) (by rw [show 70529 - 1 = 70528 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 19, 29] : List ℕ) := by
    refine prod_dvd_cov 70528 [2, 19, 29] [7, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_19
    · exact pr_29
  simp at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (70529 - 1) / 2 = 35264 by norm_num]; exact zmod_ne_one_of_eq (r := 70528) (by reduce_mod_char) (by norm_num)
  · rw [show (70529 - 1) / 19 = 3712 by norm_num]; exact zmod_ne_one_of_eq (r := 7863) (by reduce_mod_char) (by norm_num)
  · rw [show (70529 - 1) / 29 = 2432 by norm_num]; exact zmod_ne_one_of_eq (r := 53802) (by reduce_mod_char) (by norm_num)
private lemma pr_70657 : Nat.Prime 70657 := by
  refine lucas_primality 70657 (7 : ZMod 70657) (by rw [show 70657 - 1 = 70656 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 3, 23] : List ℕ) := by
    refine prod_dvd_cov 70656 [2, 3, 23] [10, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_23
  simp at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (70657 - 1) / 2 = 35328 by norm_num]; exact zmod_ne_one_of_eq (r := 70656) (by reduce_mod_char) (by norm_num)
  · rw [show (70657 - 1) / 3 = 23552 by norm_num]; exact zmod_ne_one_of_eq (r := 32395) (by reduce_mod_char) (by norm_num)
  · rw [show (70657 - 1) / 23 = 3072 by norm_num]; exact zmod_ne_one_of_eq (r := 59546) (by reduce_mod_char) (by norm_num)
private lemma pr_74177 : Nat.Prime 74177 := by
  refine lucas_primality 74177 (3 : ZMod 74177) (by rw [show 74177 - 1 = 74176 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 19, 61] : List ℕ) := by
    refine prod_dvd_cov 74176 [2, 19, 61] [6, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_19
    · exact pr_61
  simp at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (74177 - 1) / 2 = 37088 by norm_num]; exact zmod_ne_one_of_eq (r := 74176) (by reduce_mod_char) (by norm_num)
  · rw [show (74177 - 1) / 19 = 3904 by norm_num]; exact zmod_ne_one_of_eq (r := 15126) (by reduce_mod_char) (by norm_num)
  · rw [show (74177 - 1) / 61 = 1216 by norm_num]; exact zmod_ne_one_of_eq (r := 23786) (by reduce_mod_char) (by norm_num)
private lemma pr_78017 : Nat.Prime 78017 := by
  refine lucas_primality 78017 (3 : ZMod 78017) (by rw [show 78017 - 1 = 78016 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 23, 53] : List ℕ) := by
    refine prod_dvd_cov 78016 [2, 23, 53] [6, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_23
    · exact pr_53
  simp at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (78017 - 1) / 2 = 39008 by norm_num]; exact zmod_ne_one_of_eq (r := 78016) (by reduce_mod_char) (by norm_num)
  · rw [show (78017 - 1) / 23 = 3392 by norm_num]; exact zmod_ne_one_of_eq (r := 6751) (by reduce_mod_char) (by norm_num)
  · rw [show (78017 - 1) / 53 = 1472 by norm_num]; exact zmod_ne_one_of_eq (r := 48390) (by reduce_mod_char) (by norm_num)
private lemma pr_78593 : Nat.Prime 78593 := by
  refine lucas_primality 78593 (3 : ZMod 78593) (by rw [show 78593 - 1 = 78592 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 307] : List ℕ) := by
    refine prod_dvd_cov 78592 [2, 307] [8, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl
    · exact pr_2
    · exact pr_307
  simp at hcov
  rcases hcov with rfl | rfl
  · rw [show (78593 - 1) / 2 = 39296 by norm_num]; exact zmod_ne_one_of_eq (r := 78592) (by reduce_mod_char) (by norm_num)
  · rw [show (78593 - 1) / 307 = 256 by norm_num]; exact zmod_ne_one_of_eq (r := 75868) (by reduce_mod_char) (by norm_num)
private lemma pr_80833 : Nat.Prime 80833 := by
  refine lucas_primality 80833 (5 : ZMod 80833) (by rw [show 80833 - 1 = 80832 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 3, 421] : List ℕ) := by
    refine prod_dvd_cov 80832 [2, 3, 421] [6, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_421
  simp at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (80833 - 1) / 2 = 40416 by norm_num]; exact zmod_ne_one_of_eq (r := 80832) (by reduce_mod_char) (by norm_num)
  · rw [show (80833 - 1) / 3 = 26944 by norm_num]; exact zmod_ne_one_of_eq (r := 48070) (by reduce_mod_char) (by norm_num)
  · rw [show (80833 - 1) / 421 = 192 by norm_num]; exact zmod_ne_one_of_eq (r := 8357) (by reduce_mod_char) (by norm_num)
private lemma pr_82241 : Nat.Prime 82241 := by
  refine lucas_primality 82241 (3 : ZMod 82241) (by rw [show 82241 - 1 = 82240 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 5, 257] : List ℕ) := by
    refine prod_dvd_cov 82240 [2, 5, 257] [6, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_257
  simp at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (82241 - 1) / 2 = 41120 by norm_num]; exact zmod_ne_one_of_eq (r := 82240) (by reduce_mod_char) (by norm_num)
  · rw [show (82241 - 1) / 5 = 16448 by norm_num]; exact zmod_ne_one_of_eq (r := 33793) (by reduce_mod_char) (by norm_num)
  · rw [show (82241 - 1) / 257 = 320 by norm_num]; exact zmod_ne_one_of_eq (r := 77217) (by reduce_mod_char) (by norm_num)
private lemma pr_97729 : Nat.Prime 97729 := by
  refine lucas_primality 97729 (13 : ZMod 97729) (by rw [show 97729 - 1 = 97728 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 3, 509] : List ℕ) := by
    refine prod_dvd_cov 97728 [2, 3, 509] [6, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_509
  simp at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (97729 - 1) / 2 = 48864 by norm_num]; exact zmod_ne_one_of_eq (r := 97728) (by reduce_mod_char) (by norm_num)
  · rw [show (97729 - 1) / 3 = 32576 by norm_num]; exact zmod_ne_one_of_eq (r := 61623) (by reduce_mod_char) (by norm_num)
  · rw [show (97729 - 1) / 509 = 192 by norm_num]; exact zmod_ne_one_of_eq (r := 27417) (by reduce_mod_char) (by norm_num)
private lemma pr_104513 : Nat.Prime 104513 := by
  refine lucas_primality 104513 (3 : ZMod 104513) (by rw [show 104513 - 1 = 104512 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 23, 71] : List ℕ) := by
    refine prod_dvd_cov 104512 [2, 23, 71] [6, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_23
    · exact pr_71
  simp at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (104513 - 1) / 2 = 52256 by norm_num]; exact zmod_ne_one_of_eq (r := 104512) (by reduce_mod_char) (by norm_num)
  · rw [show (104513 - 1) / 23 = 4544 by norm_num]; exact zmod_ne_one_of_eq (r := 29196) (by reduce_mod_char) (by norm_num)
  · rw [show (104513 - 1) / 71 = 1472 by norm_num]; exact zmod_ne_one_of_eq (r := 46850) (by reduce_mod_char) (by norm_num)
private lemma pr_107201 : Nat.Prime 107201 := by
  refine lucas_primality 107201 (7 : ZMod 107201) (by rw [show 107201 - 1 = 107200 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 5, 67] : List ℕ) := by
    refine prod_dvd_cov 107200 [2, 5, 67] [6, 2, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_67
  simp at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (107201 - 1) / 2 = 53600 by norm_num]; exact zmod_ne_one_of_eq (r := 107200) (by reduce_mod_char) (by norm_num)
  · rw [show (107201 - 1) / 5 = 21440 by norm_num]; exact zmod_ne_one_of_eq (r := 104563) (by reduce_mod_char) (by norm_num)
  · rw [show (107201 - 1) / 67 = 1600 by norm_num]; exact zmod_ne_one_of_eq (r := 35335) (by reduce_mod_char) (by norm_num)
private lemma pr_155201 : Nat.Prime 155201 := by
  refine lucas_primality 155201 (3 : ZMod 155201) (by rw [show 155201 - 1 = 155200 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 5, 97] : List ℕ) := by
    refine prod_dvd_cov 155200 [2, 5, 97] [6, 2, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_97
  simp at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (155201 - 1) / 2 = 77600 by norm_num]; exact zmod_ne_one_of_eq (r := 155200) (by reduce_mod_char) (by norm_num)
  · rw [show (155201 - 1) / 5 = 31040 by norm_num]; exact zmod_ne_one_of_eq (r := 129180) (by reduce_mod_char) (by norm_num)
  · rw [show (155201 - 1) / 97 = 1600 by norm_num]; exact zmod_ne_one_of_eq (r := 99842) (by reduce_mod_char) (by norm_num)
private lemma pr_215297 : Nat.Prime 215297 := by
  refine lucas_primality 215297 (3 : ZMod 215297) (by rw [show 215297 - 1 = 215296 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 29] : List ℕ) := by
    refine prod_dvd_cov 215296 [2, 29] [8, 2] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl
    · exact pr_2
    · exact pr_29
  simp at hcov
  rcases hcov with rfl | rfl
  · rw [show (215297 - 1) / 2 = 107648 by norm_num]; exact zmod_ne_one_of_eq (r := 215296) (by reduce_mod_char) (by norm_num)
  · rw [show (215297 - 1) / 29 = 7424 by norm_num]; exact zmod_ne_one_of_eq (r := 149418) (by reduce_mod_char) (by norm_num)
private lemma pr_265729 : Nat.Prime 265729 := by
  refine lucas_primality 265729 (19 : ZMod 265729) (by rw [show 265729 - 1 = 265728 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 3, 173] : List ℕ) := by
    refine prod_dvd_cov 265728 [2, 3, 173] [9, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_173
  simp at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (265729 - 1) / 2 = 132864 by norm_num]; exact zmod_ne_one_of_eq (r := 265728) (by reduce_mod_char) (by norm_num)
  · rw [show (265729 - 1) / 3 = 88576 by norm_num]; exact zmod_ne_one_of_eq (r := 36621) (by reduce_mod_char) (by norm_num)
  · rw [show (265729 - 1) / 173 = 1536 by norm_num]; exact zmod_ne_one_of_eq (r := 29188) (by reduce_mod_char) (by norm_num)
private lemma pr_339649 : Nat.Prime 339649 := by
  refine lucas_primality 339649 (11 : ZMod 339649) (by rw [show 339649 - 1 = 339648 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 3, 29, 61] : List ℕ) := by
    refine prod_dvd_cov 339648 [2, 3, 29, 61] [6, 1, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_29
    · exact pr_61
  simp at hcov
  rcases hcov with rfl | rfl | rfl | rfl
  · rw [show (339649 - 1) / 2 = 169824 by norm_num]; exact zmod_ne_one_of_eq (r := 339648) (by reduce_mod_char) (by norm_num)
  · rw [show (339649 - 1) / 3 = 113216 by norm_num]; exact zmod_ne_one_of_eq (r := 136971) (by reduce_mod_char) (by norm_num)
  · rw [show (339649 - 1) / 29 = 11712 by norm_num]; exact zmod_ne_one_of_eq (r := 49619) (by reduce_mod_char) (by norm_num)
  · rw [show (339649 - 1) / 61 = 5568 by norm_num]; exact zmod_ne_one_of_eq (r := 128075) (by reduce_mod_char) (by norm_num)
private lemma pr_366593 : Nat.Prime 366593 := by
  refine lucas_primality 366593 (3 : ZMod 366593) (by rw [show 366593 - 1 = 366592 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 179] : List ℕ) := by
    refine prod_dvd_cov 366592 [2, 179] [11, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl
    · exact pr_2
    · exact pr_179
  simp at hcov
  rcases hcov with rfl | rfl
  · rw [show (366593 - 1) / 2 = 183296 by norm_num]; exact zmod_ne_one_of_eq (r := 366592) (by reduce_mod_char) (by norm_num)
  · rw [show (366593 - 1) / 179 = 2048 by norm_num]; exact zmod_ne_one_of_eq (r := 25489) (by reduce_mod_char) (by norm_num)
private lemma pr_414721 : Nat.Prime 414721 := by
  refine lucas_primality 414721 (13 : ZMod 414721) (by rw [show 414721 - 1 = 414720 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 3, 5] : List ℕ) := by
    refine prod_dvd_cov 414720 [2, 3, 5] [10, 4, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
  simp at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (414721 - 1) / 2 = 207360 by norm_num]; exact zmod_ne_one_of_eq (r := 414720) (by reduce_mod_char) (by norm_num)
  · rw [show (414721 - 1) / 3 = 138240 by norm_num]; exact zmod_ne_one_of_eq (r := 114624) (by reduce_mod_char) (by norm_num)
  · rw [show (414721 - 1) / 5 = 82944 by norm_num]; exact zmod_ne_one_of_eq (r := 278647) (by reduce_mod_char) (by norm_num)
private lemma pr_786433 : Nat.Prime 786433 := by
  refine lucas_primality 786433 (10 : ZMod 786433) (by rw [show 786433 - 1 = 786432 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 3] : List ℕ) := by
    refine prod_dvd_cov 786432 [2, 3] [18, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl
    · exact pr_2
    · exact pr_3
  simp at hcov
  rcases hcov with rfl | rfl
  · rw [show (786433 - 1) / 2 = 393216 by norm_num]; exact zmod_ne_one_of_eq (r := 786432) (by reduce_mod_char) (by norm_num)
  · rw [show (786433 - 1) / 3 = 262144 by norm_num]; exact zmod_ne_one_of_eq (r := 392448) (by reduce_mod_char) (by norm_num)
private lemma pr_3604481 : Nat.Prime 3604481 := by
  refine lucas_primality 3604481 (3 : ZMod 3604481) (by rw [show 3604481 - 1 = 3604480 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 5, 11] : List ℕ) := by
    refine prod_dvd_cov 3604480 [2, 5, 11] [16, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_11
  simp at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (3604481 - 1) / 2 = 1802240 by norm_num]; exact zmod_ne_one_of_eq (r := 3604480) (by reduce_mod_char) (by norm_num)
  · rw [show (3604481 - 1) / 5 = 720896 by norm_num]; exact zmod_ne_one_of_eq (r := 1628988) (by reduce_mod_char) (by norm_num)
  · rw [show (3604481 - 1) / 11 = 327680 by norm_num]; exact zmod_ne_one_of_eq (r := 1165103) (by reduce_mod_char) (by norm_num)
private lemma pr_4513793 : Nat.Prime 4513793 := by
  refine lucas_primality 4513793 (3 : ZMod 4513793) (by rw [show 4513793 - 1 = 4513792 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 19, 29] : List ℕ) := by
    refine prod_dvd_cov 4513792 [2, 19, 29] [13, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_19
    · exact pr_29
  simp at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (4513793 - 1) / 2 = 2256896 by norm_num]; exact zmod_ne_one_of_eq (r := 4513792) (by reduce_mod_char) (by norm_num)
  · rw [show (4513793 - 1) / 19 = 237568 by norm_num]; exact zmod_ne_one_of_eq (r := 1687225) (by reduce_mod_char) (by norm_num)
  · rw [show (4513793 - 1) / 29 = 155648 by norm_num]; exact zmod_ne_one_of_eq (r := 4421521) (by reduce_mod_char) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H2_R1.H1 := by
  intro n hn S hs hsize hweight hcore hlow h65537 hphase
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2dvd : 2 ∣ n := by
    by_contra h
    have h0 : padicValNat 2 n = 0 := padicValNat.eq_zero_of_not_dvd h
    omega
  have h2fact : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
    rw [← Nat.factorization_def n Nat.prime_two, ← hprod]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩)
  have hpfact : ∀ p : ℕ, p.Prime → p ∣ n → 1 + p ^ n.factorization p ∣ 2 * n := by
    intro p hp hpn
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩)
  have prod_one_le : ∀ (U : Finset ℕ) (f : ℕ → ℚ), (∀ p ∈ U, (1 : ℚ) ≤ f p) → (1 : ℚ) ≤ ∏ p ∈ U, f p := by
    intro U f hf
    induction U using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons]
      have h1 : (1 : ℚ) ≤ f a := hf a (Finset.mem_cons_self a s)
      have h2 : (1 : ℚ) ≤ ∏ p ∈ s, f p := ih (fun p hp => hf p (Finset.mem_cons_of_mem hp))
      nlinarith only [h1, h2]
  -- Part 1: S.card ≤ 121 from 65537 ∈ S and hweight
  have hcard121 : S.card ≤ 121 := by
    have hge1 : ∀ p ∈ S, (1 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)) := by
      intro p hp
      have hsz : (S.card : ℚ) + 3 ≤ (p : ℚ) := by exact_mod_cast hsize p hp
      have hden : (0 : ℚ) < (p : ℚ) - 2 - (S.card : ℚ) := by linarith
      rw [one_le_div hden]
      have : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
      linarith
    have hterm_le : ((65537 : ℚ) + 1) / ((65537 : ℚ) - 2 - (S.card : ℚ)) ≤
        ∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))) := by
      rw [← Finset.mul_prod_erase S _ h65537]
      have hrest : (1 : ℚ) ≤ ∏ p ∈ S.erase 65537, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))) :=
        prod_one_le (S.erase 65537) _ (fun p hp => hge1 p (Finset.mem_of_mem_erase hp))
      have hpos : (0 : ℚ) ≤ ((65537 : ℚ) + 1) / ((65537 : ℚ) - 2 - (S.card : ℚ)) := by
        linarith only [hge1 65537 h65537]
      simpa using mul_le_mul_of_nonneg_left hrest hpos
    have hle : ((65537 : ℚ) + 1) / ((65537 : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 :=
      hterm_le.trans hweight
    have hden_pos : (0 : ℚ) < (65537 : ℚ) - 2 - (S.card : ℚ) := by
      have : (S.card : ℚ) + 3 ≤ 65537 := by exact_mod_cast hsize 65537 h65537
      linarith
    rw [div_le_iff₀ hden_pos] at hle
    have hq : (S.card : ℚ) < 122 := by linarith
    have hnat : S.card < 122 := by exact_mod_cast hq
    omega
  -- Helper: for any subset T ⊆ S, ∏ p ∈ T, (1 + 5/p) ≤ 5001/5000
  have hsub_prod : ∀ T : Finset ℕ, T ⊆ S → ∏ p ∈ T, (1 + 5 / (p : ℚ)) ≤ 5001 / 5000 := by
    intro T hTS
    have hge1 : ∀ p ∈ S, (1 : ℚ) ≤ 1 + 5 / (p : ℚ) := fun p _ => by
      have : (0 : ℚ) ≤ 5 / (p : ℚ) := by positivity
      linarith
    have h1 : (1 : ℚ) ≤ ∏ p ∈ S \ T, (1 + 5 / (p : ℚ)) :=
      prod_one_le (S \ T) _ (fun p hp => hge1 p (Finset.sdiff_subset hp))
    have h2 : (0 : ℚ) ≤ ∏ p ∈ T, (1 + 5 / (p : ℚ)) :=
      Finset.prod_nonneg (fun p hp => by linarith [hge1 p (hTS hp)])
    have hle : ∏ p ∈ T, (1 + 5 / (p : ℚ)) ≤ ∏ p ∈ S, (1 + 5 / (p : ℚ)) := by
      rw [← Finset.prod_sdiff hTS]
      simpa using mul_le_mul_of_nonneg_right h1 h2
    exact hle.trans hlow
  -- Every p ∈ S satisfies 25000 ≤ p
  have hS_ge25000 : ∀ p ∈ S, 25000 ≤ p := by
    intro p hp
    have h1 := hsub_prod {p} (Finset.singleton_subset_iff.mpr hp)
    simp only [Finset.prod_singleton] at h1
    have hp_pos : (0 : ℚ) < (p : ℚ) := by
      have := ((hs p).mp hp).1.pos; exact_mod_cast this
    have : 5 / (p : ℚ) ≤ 1 / 5000 := by linarith
    rw [div_le_div_iff₀ hp_pos (by norm_num)] at this
    have : (25000 : ℚ) ≤ (p : ℚ) := by linarith
    exact_mod_cast this
  -- Every p ∈ S with p ≠ 65537 satisfies 40420 ≤ p
  have hS_ge40420 : ∀ p ∈ S, p ≠ 65537 → 40420 ≤ p := by
    intro p hp hne
    have hsub : ({65537, p} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h1 := hsub_prod {65537, p} hsub
    rw [Finset.prod_pair hne.symm] at h1
    have hp_pos : (0 : ℚ) < (p : ℚ) := by
      have := ((hs p).mp hp).1.pos; exact_mod_cast this
    have h2 : (1 + 5 / (65537 : ℚ)) * (1 + 5 / (p : ℚ)) ≤ 5001 / 5000 := h1
    have h3 : 5 / (p : ℚ) ≤ (5001 / 5000 : ℚ) / (1 + 5 / (65537 : ℚ)) - 1 := by
      have hpos6 : (0 : ℚ) < 1 + 5 / (65537 : ℚ) := by norm_num
      have := (le_div_iff₀' hpos6).mpr h2
      linarith
    have h4 : (5001 / 5000 : ℚ) / (1 + 5 / (65537 : ℚ)) - 1 < 5 / 40420 := by norm_num
    have h5 : 5 / (p : ℚ) < 5 / 40420 := lt_of_le_of_lt h3 h4
    rw [div_lt_div_iff₀ hp_pos (by norm_num)] at h5
    have : (40420 : ℚ) < (p : ℚ) := by linarith
    have : 40420 < p := by exact_mod_cast this
    omega
  have simple_of_lt25000 : ∀ p : ℕ, p.Prime → p ≠ 2 → p < 25000 → p ∣ n → n.factorization p = 1 := by
    intro p hp hp2 hlt hpn
    have hnotS : p ∉ S := fun h => by have := hS_ge25000 p h; omega
    have hnsq : ¬ p ^ 2 ∣ n := fun hsq => hnotS ((hs p).mpr ⟨hp, hp2, hsq⟩)
    have hpos : 0 < n.factorization p := by
      rw [Nat.factorization_def n hp]
      have : Fact p.Prime := ⟨hp⟩
      exact one_le_padicValNat_of_dvd hn0 hpn
    by_contra hne
    have hge2 : 2 ≤ n.factorization p := by omega
    exact hnsq (dvd_trans (pow_dvd_pow p hge2) (Nat.ordProj_dvd n p))
  have odd_of_lt40420 : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 65537 → p < 40420 → p ∣ n → n.factorization p % 2 = 1 := by
    intro p hp hp2 hp6 hlt hpn
    have hnotS : p ∉ S := fun h => by have := hS_ge40420 p h hp6; omega
    have hnsq : ¬ p ^ 2 ∣ n := fun hsq => hnotS ((hs p).mpr ⟨hp, hp2, hsq⟩)
    have hpos : 0 < n.factorization p := by
      rw [Nat.factorization_def n hp]
      have : Fact p.Prime := ⟨hp⟩
      exact one_le_padicValNat_of_dvd hn0 hpn
    have hval1 : n.factorization p = 1 := by
      by_contra hne
      have hge2 : 2 ≤ n.factorization p := by omega
      exact hnsq (dvd_trans (pow_dvd_pow p hge2) (Nat.ordProj_dvd n p))
    omega
  have step_odd : ∀ p q : ℕ, p.Prime → p ∣ n → n.factorization p % 2 = 1 →
      q.Prime → q ≠ 2 → q ∣ p + 1 → q ∣ n := by
    intro p q hp hpn hodd hq hq2 hqp
    have h1 : 1 + p ^ 1 ∣ 1 + p ^ n.factorization p := one_add_pow_dvd_of_mod (b := p) (m := 1) hodd
    rw [pow_one, add_comm] at h1
    have h2 : q ∣ 2 * n := dvd_trans hqp (dvd_trans h1 (hpfact p hp hpn))
    exact (hq.dvd_mul.mp h2).resolve_left (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  have not_odd_of_sq : ∀ p q : ℕ, p.Prime → p ∣ n → q.Prime → q ≠ 2 → q < 25000 →
      q ^ 2 ∣ p + 1 → n.factorization p % 2 ≠ 1 := by
    intro p q hp hpn hq hq2 hqlt hqsq hodd
    have h1 : 1 + p ^ 1 ∣ 1 + p ^ n.factorization p := one_add_pow_dvd_of_mod (b := p) (m := 1) hodd
    rw [pow_one, add_comm] at h1
    have h2 : q ^ 2 ∣ 2 * n := dvd_trans hqsq (dvd_trans h1 (hpfact p hp hpn))
    have hcop : Nat.Coprime (q ^ 2) 2 :=
      ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_left 2
    have hqn : q ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left h2
    have hqS : q ∈ S := (hs q).mpr ⟨hq, hq2, hqn⟩
    have := hS_ge25000 q hqS
    omega
  have not_odd_of_supplied : ∀ p q r : ℕ, p.Prime → p ∣ n → q.Prime → q ≠ 2 → q < 25000 →
      r.Prime → r ∣ n → r ≠ 2 → r < 25000 → p ≠ r → q ∣ r + 1 → q ∣ p + 1 →
      n.factorization p % 2 ≠ 1 := by
    intro p q r hp hpn hq hq2 hqlt hr hrn hr2 hrlt hpr hqr hqp hodd
    have hvalr : n.factorization r = 1 := simple_of_lt25000 r hr hr2 hrlt hrn
    have h1p : q ∣ 1 + p ^ n.factorization p := by
      have h1 := one_add_pow_dvd_of_mod (b := p) (m := 1) hodd
      rw [pow_one, add_comm] at h1
      exact dvd_trans hqp h1
    have h1r : q ∣ 1 + r ^ n.factorization r := by
      rw [hvalr, pow_one, add_comm]; exact hqr
    have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩
    have hmul : (1 + p ^ n.factorization p) * (1 + r ^ n.factorization r) ∣ 2 * n := by
      have h := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x ^ n.factorization x) hsub
      rw [hprod, Finset.prod_pair hpr] at h
      exact h
    have hqsq : q ^ 2 ∣ 2 * n := by rw [sq]; exact dvd_trans (mul_dvd_mul h1p h1r) hmul
    have hcop : Nat.Coprime (q ^ 2) 2 :=
      ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_left 2
    have hqn : q ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hqsq
    have hqS : q ∈ S := (hs q).mpr ⟨hq, hq2, hqn⟩
    have := hS_ge25000 q hqS
    omega
  have memS_and_even : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → n.factorization p % 2 ≠ 1 →
      p ∈ S ∧ Even (n.factorization p) := by
    intro p hp hp2 hpn hno
    have hpos : 0 < n.factorization p := by
      rw [Nat.factorization_def n hp]
      have : Fact p.Prime := ⟨hp⟩
      exact one_le_padicValNat_of_dvd hn0 hpn
    have heven : Even (n.factorization p) := Nat.even_iff.mpr (by omega)
    have hge2 : 2 ≤ n.factorization p := by omega
    have hsq : p ^ 2 ∣ n := dvd_trans (pow_dvd_pow p hge2) (Nat.ordProj_dvd n p)
    exact ⟨(hs p).mpr ⟨hp, hp2, hsq⟩, heven⟩
  have startD : ∀ (d p : ℕ), d ∣ padicValNat 2 n → Odd d → p.Prime → p ≠ 2 →
      p ∣ 1 + 2 ^ (16 * d) → p ∣ n := by
    intro d p hdvd hdodd hp hp2 hpd
    have hmod : padicValNat 2 n % (2 * (16 * d)) = 16 * d := by
      rcases hdvd with ⟨k, hk⟩
      have hd16 : 16 ∣ k := by
        have h16 : 16 ∣ padicValNat 2 n := by omega
        rw [hk] at h16
        have hcop : Nat.Coprime 16 d := by
          rcases hdodd with ⟨m, rfl⟩
          exact (Nat.coprime_two_left.mpr (by exact ⟨m, rfl⟩)).pow_left 4
        exact hcop.dvd_of_dvd_mul_left h16
      rcases hd16 with ⟨t, rfl⟩
      have ht_odd : t % 2 = 1 := by
        have : padicValNat 2 n = 16 * (d * t) := by rw [hk]; ring
        have hmod32 : (16 * (d * t)) % 32 = 16 := by omega
        have hdt_odd : (d * t) % 2 = 1 := by omega
        rcases hdodd with ⟨m, hm⟩
        by_contra h
        have ht0 : t % 2 = 0 := by omega
        have : (d * t) % 2 = 0 := by rw [Nat.mul_mod, ht0]; simp
        omega
      have hdpos : 0 < d := by rcases hdodd with ⟨m, rfl⟩; omega
      have hrew : padicValNat 2 n = 16 * d + (2 * (16 * d)) * (t / 2) := by
        have ht2 : t = 2 * (t / 2) + 1 := by omega
        calc padicValNat 2 n = d * (16 * t) := hk
          _ = d * (16 * (2 * (t / 2) + 1)) := by rw [← ht2]
          _ = 16 * d + (2 * (16 * d)) * (t / 2) := by ring
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have h1 : p ∣ 2 * n := dvd_trans hpd (dvd_trans (one_add_pow_dvd_of_mod (b := 2) hmod) h2fact)
    exact (hp.dvd_mul.mp h1).resolve_left (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  refine ⟨hcard121, ?_, ?_⟩
  · intro d hd hdvd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd

    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- d = 185, forced = [35521]
      have hn_35521 : 35521 ∣ n := startD 185 35521 hdvd (by decide) pr_35521 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_35521 : 35521 ∈ S := (memS_and_even 35521 pr_35521 (by decide) hn_35521 ((fun hodd => let hqn := step_odd 35521 17761 pr_35521 hn_35521 hodd pr_17761 (by decide) (by decide); (fun hodd => let hqn := step_odd 17761 83 pr_17761 hqn hodd pr_83 (by decide) (by decide); not_odd_of_supplied 83 3 5 pr_83 hqn pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (odd_of_lt40420 83 pr_83 (by decide) (by decide) (by decide) hqn)) (odd_of_lt40420 17761 pr_17761 (by decide) (by decide) (by decide) hqn)))).1
      have hsub : ({65537, 35521} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h65537
        · exact hS_35521
      have hbound := hsub_prod ({65537, 35521} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 439, forced = [28097]
      have hn_28097 : 28097 ∣ n := startD 439 28097 hdvd (by decide) pr_28097 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_28097 : 28097 ∈ S := (memS_and_even 28097 pr_28097 (by decide) hn_28097 (not_odd_of_supplied 28097 3 5 pr_28097 hn_28097 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 28097} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h65537
        · exact hS_28097
      have hbound := hsub_prod ({65537, 28097} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 463, forced = [29633]
      have hn_29633 : 29633 ∣ n := startD 463 29633 hdvd (by decide) pr_29633 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_29633 : 29633 ∈ S := (memS_and_even 29633 pr_29633 (by decide) hn_29633 (not_odd_of_supplied 29633 3 5 pr_29633 hn_29633 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 29633} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h65537
        · exact hS_29633
      have hbound := hsub_prod ({65537, 29633} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 565, forced = [36161]
      have hn_36161 : 36161 ∣ n := startD 565 36161 hdvd (by decide) pr_36161 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_36161 : 36161 ∈ S := (memS_and_even 36161 pr_36161 (by decide) hn_36161 (not_odd_of_supplied 36161 3 5 pr_36161 hn_36161 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 36161} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h65537
        · exact hS_36161
      have hbound := hsub_prod ({65537, 36161} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 577, forced = [36929]
      have hn_36929 : 36929 ∣ n := startD 577 36929 hdvd (by decide) pr_36929 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_36929 : 36929 ∈ S := (memS_and_even 36929 pr_36929 (by decide) hn_36929 (not_odd_of_supplied 36929 3 5 pr_36929 hn_36929 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 36929} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h65537
        · exact hS_36929
      have hbound := hsub_prod ({65537, 36929} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 1735, forced = [44417, 414721]
      have hn_44417 : 44417 ∣ n := startD 1735 44417 hdvd (by decide) pr_44417 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_44417 : 44417 ∈ S := (memS_and_even 44417 pr_44417 (by decide) hn_44417 (not_odd_of_supplied 44417 3 5 pr_44417 hn_44417 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_414721 : 414721 ∣ n := startD 1735 414721 hdvd (by decide) pr_414721 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_414721 : 414721 ∈ S := (memS_and_even 414721 pr_414721 (by decide) hn_414721 (not_odd_of_supplied 414721 7 223 pr_414721 hn_414721 pr_7 (by decide) (by decide) pr_223 (hcore 223 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 44417, 414721} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_44417
        · exact hS_414721
      have hbound := hsub_prod ({65537, 44417, 414721} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 3335, forced = [42689, 414721]
      have hn_42689 : 42689 ∣ n := startD 3335 42689 hdvd (by decide) pr_42689 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_42689 : 42689 ∈ S := (memS_and_even 42689 pr_42689 (by decide) hn_42689 (not_odd_of_supplied 42689 3 5 pr_42689 hn_42689 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_414721 : 414721 ∣ n := startD 3335 414721 hdvd (by decide) pr_414721 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_414721 : 414721 ∈ S := (memS_and_even 414721 pr_414721 (by decide) hn_414721 (not_odd_of_supplied 414721 7 223 pr_414721 hn_414721 pr_7 (by decide) (by decide) pr_223 (hcore 223 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 42689, 414721} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_42689
        · exact hS_414721
      have hbound := hsub_prod ({65537, 42689, 414721} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 12673, forced = [42689, 70529]
      have hn_42689 : 42689 ∣ n := startD 12673 42689 hdvd (by decide) pr_42689 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_42689 : 42689 ∈ S := (memS_and_even 42689 pr_42689 (by decide) hn_42689 (not_odd_of_supplied 42689 3 5 pr_42689 hn_42689 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_70529 : 70529 ∣ n := startD 12673 70529 hdvd (by decide) pr_70529 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_70529 : 70529 ∈ S := (memS_and_even 70529 pr_70529 (by decide) hn_70529 (not_odd_of_supplied 70529 3 5 pr_70529 hn_70529 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 42689, 70529} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_42689
        · exact hS_70529
      have hbound := hsub_prod ({65537, 42689, 70529} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 12797, forced = [61121, 107201]
      have hn_61121 : 61121 ∣ n := startD 12797 61121 hdvd (by decide) pr_61121 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_61121 : 61121 ∈ S := (memS_and_even 61121 pr_61121 (by decide) hn_61121 (not_odd_of_supplied 61121 3 5 pr_61121 hn_61121 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_107201 : 107201 ∣ n := startD 12797 107201 hdvd (by decide) pr_107201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_107201 : 107201 ∈ S := (memS_and_even 107201 pr_107201 (by decide) hn_107201 (not_odd_of_supplied 107201 3 5 pr_107201 hn_107201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 61121, 107201} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_61121
        · exact hS_107201
      have hbound := hsub_prod ({65537, 61121, 107201} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 19343, forced = [42689, 215297]
      have hn_42689 : 42689 ∣ n := startD 19343 42689 hdvd (by decide) pr_42689 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_42689 : 42689 ∈ S := (memS_and_even 42689 pr_42689 (by decide) hn_42689 (not_odd_of_supplied 42689 3 5 pr_42689 hn_42689 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_215297 : 215297 ∣ n := startD 19343 215297 hdvd (by decide) pr_215297 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_215297 : 215297 ∈ S := (memS_and_even 215297 pr_215297 (by decide) hn_215297 (not_odd_of_supplied 215297 3 5 pr_215297 hn_215297 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 42689, 215297} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_42689
        · exact hS_215297
      have hbound := hsub_prod ({65537, 42689, 215297} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 23249, forced = [44417, 107201]
      have hn_44417 : 44417 ∣ n := startD 23249 44417 hdvd (by decide) pr_44417 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_44417 : 44417 ∈ S := (memS_and_even 44417 pr_44417 (by decide) hn_44417 (not_odd_of_supplied 44417 3 5 pr_44417 hn_44417 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_107201 : 107201 ∣ n := startD 23249 107201 hdvd (by decide) pr_107201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_107201 : 107201 ∈ S := (memS_and_even 107201 pr_107201 (by decide) hn_107201 (not_odd_of_supplied 107201 3 5 pr_107201 hn_107201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 44417, 107201} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_44417
        · exact hS_107201
      have hbound := hsub_prod ({65537, 44417, 107201} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 25021, forced = [61121, 67073]
      have hn_61121 : 61121 ∣ n := startD 25021 61121 hdvd (by decide) pr_61121 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_61121 : 61121 ∈ S := (memS_and_even 61121 pr_61121 (by decide) hn_61121 (not_odd_of_supplied 61121 3 5 pr_61121 hn_61121 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_67073 : 67073 ∣ n := startD 25021 67073 hdvd (by decide) pr_67073 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_67073 : 67073 ∈ S := (memS_and_even 67073 pr_67073 (by decide) hn_67073 (not_odd_of_supplied 67073 3 5 pr_67073 hn_67073 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 61121, 67073} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_61121
        · exact hS_67073
      have hbound := hsub_prod ({65537, 61121, 67073} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 26867, forced = [51329, 107201]
      have hn_51329 : 51329 ∣ n := startD 26867 51329 hdvd (by decide) pr_51329 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_51329 : 51329 ∈ S := (memS_and_even 51329 pr_51329 (by decide) hn_51329 (not_odd_of_supplied 51329 3 5 pr_51329 hn_51329 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_107201 : 107201 ∣ n := startD 26867 107201 hdvd (by decide) pr_107201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_107201 : 107201 ∈ S := (memS_and_even 107201 pr_107201 (by decide) hn_107201 (not_odd_of_supplied 107201 3 5 pr_107201 hn_107201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 51329, 107201} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_51329
        · exact hS_107201
      have hbound := hsub_prod ({65537, 51329, 107201} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 33611, forced = [70529, 74177]
      have hn_70529 : 70529 ∣ n := startD 33611 70529 hdvd (by decide) pr_70529 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_70529 : 70529 ∈ S := (memS_and_even 70529 pr_70529 (by decide) hn_70529 (not_odd_of_supplied 70529 3 5 pr_70529 hn_70529 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_74177 : 74177 ∣ n := startD 33611 74177 hdvd (by decide) pr_74177 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_74177 : 74177 ∈ S := (memS_and_even 74177 pr_74177 (by decide) hn_74177 (not_odd_of_supplied 74177 3 5 pr_74177 hn_74177 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 70529, 74177} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_70529
        · exact hS_74177
      have hbound := hsub_prod ({65537, 70529, 74177} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 33659, forced = [44417, 155201]
      have hn_44417 : 44417 ∣ n := startD 33659 44417 hdvd (by decide) pr_44417 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_44417 : 44417 ∈ S := (memS_and_even 44417 pr_44417 (by decide) hn_44417 (not_odd_of_supplied 44417 3 5 pr_44417 hn_44417 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_155201 : 155201 ∣ n := startD 33659 155201 hdvd (by decide) pr_155201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_155201 : 155201 ∈ S := (memS_and_even 155201 pr_155201 (by decide) hn_155201 (not_odd_of_supplied 155201 3 5 pr_155201 hn_155201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 44417, 155201} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_44417
        · exact hS_155201
      have hbound := hsub_prod ({65537, 44417, 155201} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 33667, forced = [67073, 82241]
      have hn_67073 : 67073 ∣ n := startD 33667 67073 hdvd (by decide) pr_67073 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_67073 : 67073 ∈ S := (memS_and_even 67073 pr_67073 (by decide) hn_67073 (not_odd_of_supplied 67073 3 5 pr_67073 hn_67073 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_82241 : 82241 ∣ n := startD 33667 82241 hdvd (by decide) pr_82241 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_82241 : 82241 ∈ S := (memS_and_even 82241 pr_82241 (by decide) hn_82241 (not_odd_of_supplied 82241 3 5 pr_82241 hn_82241 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 67073, 82241} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_67073
        · exact hS_82241
      have hbound := hsub_prod ({65537, 67073, 82241} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 35351, forced = [42689, 78017]
      have hn_42689 : 42689 ∣ n := startD 35351 42689 hdvd (by decide) pr_42689 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_42689 : 42689 ∈ S := (memS_and_even 42689 pr_42689 (by decide) hn_42689 (not_odd_of_supplied 42689 3 5 pr_42689 hn_42689 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_78017 : 78017 ∣ n := startD 35351 78017 hdvd (by decide) pr_78017 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_78017 : 78017 ∈ S := (memS_and_even 78017 pr_78017 (by decide) hn_78017 (not_odd_of_supplied 78017 3 5 pr_78017 hn_78017 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 42689, 78017} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_42689
        · exact hS_78017
      have hbound := hsub_prod ({65537, 42689, 78017} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 38897, forced = [51329, 155201]
      have hn_51329 : 51329 ∣ n := startD 38897 51329 hdvd (by decide) pr_51329 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_51329 : 51329 ∈ S := (memS_and_even 51329 pr_51329 (by decide) hn_51329 (not_odd_of_supplied 51329 3 5 pr_51329 hn_51329 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_155201 : 155201 ∣ n := startD 38897 155201 hdvd (by decide) pr_155201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_155201 : 155201 ∈ S := (memS_and_even 155201 pr_155201 (by decide) hn_155201 (not_odd_of_supplied 155201 3 5 pr_155201 hn_155201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 51329, 155201} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_51329
        · exact hS_155201
      have hbound := hsub_prod ({65537, 51329, 155201} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 40217, forced = [67073, 78593]
      have hn_67073 : 67073 ∣ n := startD 40217 67073 hdvd (by decide) pr_67073 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_67073 : 67073 ∈ S := (memS_and_even 67073 pr_67073 (by decide) hn_67073 (not_odd_of_supplied 67073 3 5 pr_67073 hn_67073 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_78593 : 78593 ∣ n := startD 40217 78593 hdvd (by decide) pr_78593 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_78593 : 78593 ∈ S := (memS_and_even 78593 pr_78593 (by decide) hn_78593 (not_odd_of_supplied 78593 3 5 pr_78593 hn_78593 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 67073, 78593} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_67073
        · exact hS_78593
      have hbound := hsub_prod ({65537, 67073, 78593} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 40687, forced = [42689, 339649]
      have hn_42689 : 42689 ∣ n := startD 40687 42689 hdvd (by decide) pr_42689 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_42689 : 42689 ∈ S := (memS_and_even 42689 pr_42689 (by decide) hn_42689 (not_odd_of_supplied 42689 3 5 pr_42689 hn_42689 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_339649 : 339649 ∣ n := startD 40687 339649 hdvd (by decide) pr_339649 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_339649 : 339649 ∈ S := (memS_and_even 339649 pr_339649 (by decide) hn_339649 (not_odd_of_supplied 339649 5 19 pr_339649 hn_339649 pr_5 (by decide) (by decide) pr_19 (hcore 19 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 42689, 339649} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_42689
        · exact hS_339649
      have hbound := hsub_prod ({65537, 42689, 339649} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 44689, forced = [42689, 107201]
      have hn_42689 : 42689 ∣ n := startD 44689 42689 hdvd (by decide) pr_42689 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_42689 : 42689 ∈ S := (memS_and_even 42689 pr_42689 (by decide) hn_42689 (not_odd_of_supplied 42689 3 5 pr_42689 hn_42689 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_107201 : 107201 ∣ n := startD 44689 107201 hdvd (by decide) pr_107201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_107201 : 107201 ∈ S := (memS_and_even 107201 pr_107201 (by decide) hn_107201 (not_odd_of_supplied 107201 3 5 pr_107201 hn_107201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 42689, 107201} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_42689
        · exact hS_107201
      have hbound := hsub_prod ({65537, 42689, 107201} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 45457, forced = [44417, 67073]
      have hn_44417 : 44417 ∣ n := startD 45457 44417 hdvd (by decide) pr_44417 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_44417 : 44417 ∈ S := (memS_and_even 44417 pr_44417 (by decide) hn_44417 (not_odd_of_supplied 44417 3 5 pr_44417 hn_44417 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_67073 : 67073 ∣ n := startD 45457 67073 hdvd (by decide) pr_67073 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_67073 : 67073 ∈ S := (memS_and_even 67073 pr_67073 (by decide) hn_67073 (not_odd_of_supplied 67073 3 5 pr_67073 hn_67073 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 44417, 67073} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_44417
        · exact hS_67073
      have hbound := hsub_prod ({65537, 44417, 67073} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 46243, forced = [67073, 67777]
      have hn_67073 : 67073 ∣ n := startD 46243 67073 hdvd (by decide) pr_67073 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_67073 : 67073 ∈ S := (memS_and_even 67073 pr_67073 (by decide) hn_67073 (not_odd_of_supplied 67073 3 5 pr_67073 hn_67073 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_67777 : 67777 ∣ n := startD 46243 67777 hdvd (by decide) pr_67777 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_67777 : 67777 ∈ S := (memS_and_even 67777 pr_67777 (by decide) hn_67777 ((fun hodd => let hqn := step_odd 67777 33889 pr_67777 hn_67777 hodd pr_33889 (by decide) (by decide); not_odd_of_supplied 33889 5 19 pr_33889 hqn pr_5 (by decide) (by decide) pr_19 (hcore 19 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (odd_of_lt40420 33889 pr_33889 (by decide) (by decide) (by decide) hqn)))).1
      have hsub : ({65537, 67073, 67777} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_67073
        · exact hS_67777
      have hbound := hsub_prod ({65537, 67073, 67777} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 47357, forced = [42689, 104513]
      have hn_42689 : 42689 ∣ n := startD 47357 42689 hdvd (by decide) pr_42689 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_42689 : 42689 ∈ S := (memS_and_even 42689 pr_42689 (by decide) hn_42689 (not_odd_of_supplied 42689 3 5 pr_42689 hn_42689 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_104513 : 104513 ∣ n := startD 47357 104513 hdvd (by decide) pr_104513 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_104513 : 104513 ∈ S := (memS_and_even 104513 pr_104513 (by decide) hn_104513 (not_odd_of_supplied 104513 3 5 pr_104513 hn_104513 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 42689, 104513} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_42689
        · exact hS_104513
      have hbound := hsub_prod ({65537, 42689, 104513} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 47503, forced = [45377, 107201]
      have hn_45377 : 45377 ∣ n := startD 47503 45377 hdvd (by decide) pr_45377 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_45377 : 45377 ∈ S := (memS_and_even 45377 pr_45377 (by decide) hn_45377 (not_odd_of_supplied 45377 3 5 pr_45377 hn_45377 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_107201 : 107201 ∣ n := startD 47503 107201 hdvd (by decide) pr_107201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_107201 : 107201 ∈ S := (memS_and_even 107201 pr_107201 (by decide) hn_107201 (not_odd_of_supplied 107201 3 5 pr_107201 hn_107201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 45377, 107201} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_45377
        · exact hS_107201
      have hbound := hsub_prod ({65537, 45377, 107201} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 49087, forced = [61121, 82241]
      have hn_61121 : 61121 ∣ n := startD 49087 61121 hdvd (by decide) pr_61121 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_61121 : 61121 ∈ S := (memS_and_even 61121 pr_61121 (by decide) hn_61121 (not_odd_of_supplied 61121 3 5 pr_61121 hn_61121 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_82241 : 82241 ∣ n := startD 49087 82241 hdvd (by decide) pr_82241 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_82241 : 82241 ∈ S := (memS_and_even 82241 pr_82241 (by decide) hn_82241 (not_odd_of_supplied 82241 3 5 pr_82241 hn_82241 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 61121, 82241} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_61121
        · exact hS_82241
      have hbound := hsub_prod ({65537, 61121, 82241} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 49915, forced = [47681, 107201]
      have hn_47681 : 47681 ∣ n := startD 49915 47681 hdvd (by decide) pr_47681 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_47681 : 47681 ∈ S := (memS_and_even 47681 pr_47681 (by decide) hn_47681 (not_odd_of_supplied 47681 3 5 pr_47681 hn_47681 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_107201 : 107201 ∣ n := startD 49915 107201 hdvd (by decide) pr_107201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_107201 : 107201 ∈ S := (memS_and_even 107201 pr_107201 (by decide) hn_107201 (not_odd_of_supplied 107201 3 5 pr_107201 hn_107201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 47681, 107201} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_47681
        · exact hS_107201
      have hbound := hsub_prod ({65537, 47681, 107201} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 50719, forced = [48449, 107201]
      have hn_48449 : 48449 ∣ n := startD 50719 48449 hdvd (by decide) pr_48449 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_48449 : 48449 ∈ S := (memS_and_even 48449 pr_48449 (by decide) hn_48449 (not_odd_of_supplied 48449 3 5 pr_48449 hn_48449 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_107201 : 107201 ∣ n := startD 50719 107201 hdvd (by decide) pr_107201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_107201 : 107201 ∈ S := (memS_and_even 107201 pr_107201 (by decide) hn_107201 (not_odd_of_supplied 107201 3 5 pr_107201 hn_107201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 48449, 107201} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_48449
        · exact hS_107201
      have hbound := hsub_prod ({65537, 48449, 107201} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 52531, forced = [51329, 67073]
      have hn_51329 : 51329 ∣ n := startD 52531 51329 hdvd (by decide) pr_51329 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_51329 : 51329 ∈ S := (memS_and_even 51329 pr_51329 (by decide) hn_51329 (not_odd_of_supplied 51329 3 5 pr_51329 hn_51329 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_67073 : 67073 ∣ n := startD 52531 67073 hdvd (by decide) pr_67073 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_67073 : 67073 ∈ S := (memS_and_even 67073 pr_67073 (by decide) hn_67073 (not_odd_of_supplied 67073 3 5 pr_67073 hn_67073 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 51329, 67073} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_51329
        · exact hS_67073
      have hbound := hsub_prod ({65537, 51329, 67073} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 55151, forced = [67073, 80833]
      have hn_67073 : 67073 ∣ n := startD 55151 67073 hdvd (by decide) pr_67073 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_67073 : 67073 ∈ S := (memS_and_even 67073 pr_67073 (by decide) hn_67073 (not_odd_of_supplied 67073 3 5 pr_67073 hn_67073 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_80833 : 80833 ∣ n := startD 55151 80833 hdvd (by decide) pr_80833 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_80833 : 80833 ∈ S := (memS_and_even 80833 pr_80833 (by decide) hn_80833 ((fun hodd => let hqn := step_odd 80833 13 pr_80833 hn_80833 hodd pr_13 (by decide) (by decide); not_odd_of_supplied 13 7 223 pr_13 hqn pr_7 (by decide) (by decide) pr_223 (hcore 223 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (odd_of_lt40420 13 pr_13 (by decide) (by decide) (by decide) hqn)))).1
      have hsub : ({65537, 67073, 80833} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_67073
        · exact hS_80833
      have hbound := hsub_prod ({65537, 67073, 80833} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 55945, forced = [53441, 107201]
      have hn_53441 : 53441 ∣ n := startD 55945 53441 hdvd (by decide) pr_53441 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_53441 : 53441 ∈ S := (memS_and_even 53441 pr_53441 (by decide) hn_53441 (not_odd_of_supplied 53441 3 5 pr_53441 hn_53441 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_107201 : 107201 ∣ n := startD 55945 107201 hdvd (by decide) pr_107201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_107201 : 107201 ∈ S := (memS_and_even 107201 pr_107201 (by decide) hn_107201 (not_odd_of_supplied 107201 3 5 pr_107201 hn_107201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 53441, 107201} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_53441
        · exact hS_107201
      have hbound := hsub_prod ({65537, 53441, 107201} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 58637, forced = [61121, 78593]
      have hn_61121 : 61121 ∣ n := startD 58637 61121 hdvd (by decide) pr_61121 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_61121 : 61121 ∈ S := (memS_and_even 61121 pr_61121 (by decide) hn_61121 (not_odd_of_supplied 61121 3 5 pr_61121 hn_61121 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_78593 : 78593 ∣ n := startD 58637 78593 hdvd (by decide) pr_78593 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_78593 : 78593 ∈ S := (memS_and_even 78593 pr_78593 (by decide) hn_78593 (not_odd_of_supplied 78593 3 5 pr_78593 hn_78593 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 61121, 78593} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_61121
        · exact hS_78593
      have hbound := hsub_prod ({65537, 61121, 78593} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 60031, forced = [44417, 265729]
      have hn_44417 : 44417 ∣ n := startD 60031 44417 hdvd (by decide) pr_44417 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_44417 : 44417 ∈ S := (memS_and_even 44417 pr_44417 (by decide) hn_44417 (not_odd_of_supplied 44417 3 5 pr_44417 hn_44417 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_265729 : 265729 ∣ n := startD 60031 265729 hdvd (by decide) pr_265729 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_265729 : 265729 ∈ S := (memS_and_even 265729 pr_265729 (by decide) hn_265729 (not_odd_of_supplied 265729 5 19 pr_265729 hn_265729 pr_5 (by decide) (by decide) pr_19 (hcore 19 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 44417, 265729} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_44417
        · exact hS_265729
      have hbound := hsub_prod ({65537, 44417, 265729} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 62113, forced = [44417, 366593]
      have hn_44417 : 44417 ∣ n := startD 62113 44417 hdvd (by decide) pr_44417 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_44417 : 44417 ∈ S := (memS_and_even 44417 pr_44417 (by decide) hn_44417 (not_odd_of_supplied 44417 3 5 pr_44417 hn_44417 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_366593 : 366593 ∣ n := startD 62113 366593 hdvd (by decide) pr_366593 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_366593 : 366593 ∈ S := (memS_and_even 366593 pr_366593 (by decide) hn_366593 (not_odd_of_supplied 366593 3 5 pr_366593 hn_366593 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 44417, 366593} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_44417
        · exact hS_366593
      have hbound := hsub_prod ({65537, 44417, 366593} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 64699, forced = [42689, 155201]
      have hn_42689 : 42689 ∣ n := startD 64699 42689 hdvd (by decide) pr_42689 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_42689 : 42689 ∈ S := (memS_and_even 42689 pr_42689 (by decide) hn_42689 (not_odd_of_supplied 42689 3 5 pr_42689 hn_42689 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_155201 : 155201 ∣ n := startD 64699 155201 hdvd (by decide) pr_155201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_155201 : 155201 ∈ S := (memS_and_even 155201 pr_155201 (by decide) hn_155201 (not_odd_of_supplied 155201 3 5 pr_155201 hn_155201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 42689, 155201} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_42689
        · exact hS_155201
      have hbound := hsub_prod ({65537, 42689, 155201} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 66277, forced = [44417, 61121]
      have hn_44417 : 44417 ∣ n := startD 66277 44417 hdvd (by decide) pr_44417 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_44417 : 44417 ∈ S := (memS_and_even 44417 pr_44417 (by decide) hn_44417 (not_odd_of_supplied 44417 3 5 pr_44417 hn_44417 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_61121 : 61121 ∣ n := startD 66277 61121 hdvd (by decide) pr_61121 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_61121 : 61121 ∈ S := (memS_and_even 61121 pr_61121 (by decide) hn_61121 (not_odd_of_supplied 61121 3 5 pr_61121 hn_61121 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 44417, 61121} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_44417
        · exact hS_61121
      have hbound := hsub_prod ({65537, 44417, 61121} : Finset ℕ) hsub
      norm_num at hbound
    · -- d = 66679, forced = [67073, 97729]
      have hn_67073 : 67073 ∣ n := startD 66679 67073 hdvd (by decide) pr_67073 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_67073 : 67073 ∈ S := (memS_and_even 67073 pr_67073 (by decide) hn_67073 (not_odd_of_supplied 67073 3 5 pr_67073 hn_67073 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_97729 : 97729 ∣ n := startD 66679 97729 hdvd (by decide) pr_97729 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_97729 : 97729 ∈ S := (memS_and_even 97729 pr_97729 (by decide) hn_97729 (not_odd_of_supplied 97729 5 19 pr_97729 hn_97729 pr_5 (by decide) (by decide) pr_19 (hcore 19 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hsub : ({65537, 67073, 97729} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h65537
        · exact hS_67073
        · exact hS_97729
      have hbound := hsub_prod ({65537, 67073, 97729} : Finset ℕ) hsub
      norm_num at hbound
  · intro j q hjq hmod
    have h65537n : 65537 ∣ n := dvd_trans (dvd_pow_self 65537 (by decide)) ((hs 65537).mp h65537).2.2
    have start65537 : ∀ (j q : ℕ), n.factorization 65537 % 2 ^ (j + 1) = 2 ^ j →
        q.Prime → q ≠ 2 → q ∣ 1 + 65537 ^ (2 ^ j) → q ∣ n := by
      intro j q hmod' hq hq2 hqd
      have hmod2 : n.factorization 65537 % (2 * 2 ^ j) = 2 ^ j := by
        simpa [pow_succ, mul_comm] using hmod'
      have h1 : q ∣ 2 * n := dvd_trans hqd (dvd_trans (one_add_pow_dvd_of_mod hmod2) (hpfact 65537 pr_65537 h65537n))
      exact (hq.dvd_mul.mp h1).resolve_left (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hjq
    rcases hjq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hqn : 70657 ∣ n := start65537 9 70657 hmod pr_70657 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      exact memS_and_even 70657 pr_70657 (by decide) hqn
        (not_odd_of_supplied 70657 7 223 pr_70657 hqn pr_7 (by decide) (by decide) pr_223 (hcore 223 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))
    · have hqn : 4513793 ∣ n := start65537 12 4513793 hmod pr_4513793 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      exact memS_and_even 4513793 pr_4513793 (by decide) hqn
        (not_odd_of_supplied 4513793 3 5 pr_4513793 hqn pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))
    · have hqn : 3604481 ∣ n := start65537 15 3604481 hmod pr_3604481 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      exact memS_and_even 3604481 pr_3604481 (by decide) hqn
        (not_odd_of_supplied 3604481 3 5 pr_3604481 hqn pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))
    · have hqn : 786433 ∣ n := start65537 17 786433 hmod pr_786433 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      exact memS_and_even 786433 pr_786433 (by decide) hqn (fun hodd =>
        let h11 : 11 ∣ n := step_odd 786433 11 pr_786433 hqn hodd pr_11 (by decide) (by decide)
        not_odd_of_supplied 11 3 5 pr_11 h11 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
          (odd_of_lt40420 11 pr_11 (by decide) (by decide) (by decide) h11))

