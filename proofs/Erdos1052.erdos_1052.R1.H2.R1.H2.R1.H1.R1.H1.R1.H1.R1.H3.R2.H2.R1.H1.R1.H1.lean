import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1
import Mathlib

/-!
Author: Robert Leshner (rleshner), with AI assistance.
Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H2.R1.H1.R1.H1:
the two prime factors of F_7 = 2^128 + 1 are forced into the repeated-prime set S
and constrained to the stated 2-adic valuation classes via small-prime and 7-collision tests.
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
private lemma pr_17 : Nat.Prime 17 := by decide +kernel
private lemma pr_71 : Nat.Prime 71 := by decide +kernel
private lemma pr_97 : Nat.Prime 97 := by decide +kernel
private lemma pr_113 : Nat.Prime 113 := by decide +kernel
private lemma pr_139 : Nat.Prime 139 := by decide +kernel
private lemma pr_181 : Nat.Prime 181 := by decide +kernel
private lemma pr_223 : Nat.Prime 223 := by decide +kernel
private lemma pr_257 : Nat.Prime 257 := by decide +kernel
private lemma pr_277 : Nat.Prime 277 := by decide +kernel
private lemma pr_367 : Nat.Prime 367 := by decide +kernel
private lemma pr_449 : Nat.Prime 449 := by decide +kernel
private lemma pr_733 : Nat.Prime 733 := by decide +kernel
private lemma pr_769 : Nat.Prime 769 := by decide +kernel
private lemma pr_823 : Nat.Prime 823 := by decide +kernel
private lemma pr_1409 : Nat.Prime 1409 := by
  refine lucas_primality 1409 (3 : ZMod 1409) (by rw [show 1409 - 1 = 1408 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 11] : List ℕ) := by
    refine prod_dvd_cov 1408 [2, 11] [7, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact pr_2
    · exact pr_11
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcov
  rcases hcov with rfl | rfl
  · rw [show (1409 - 1) / 2 = 704 by norm_num]; exact zmod_ne_one_of_eq (r := 1408) (by reduce_mod_char) (by norm_num)
  · rw [show (1409 - 1) / 11 = 128 by norm_num]; exact zmod_ne_one_of_eq (r := 992) (by reduce_mod_char) (by norm_num)
private lemma pr_1783 : Nat.Prime 1783 := by
  refine lucas_primality 1783 (10 : ZMod 1783) (by rw [show 1783 - 1 = 1782 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 3, 11] : List ℕ) := by
    refine prod_dvd_cov 1782 [2, 3, 11] [1, 4, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_11
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (1783 - 1) / 2 = 891 by norm_num]; exact zmod_ne_one_of_eq (r := 1782) (by reduce_mod_char) (by norm_num)
  · rw [show (1783 - 1) / 3 = 594 by norm_num]; exact zmod_ne_one_of_eq (r := 1589) (by reduce_mod_char) (by norm_num)
  · rw [show (1783 - 1) / 11 = 162 by norm_num]; exact zmod_ne_one_of_eq (r := 367) (by reduce_mod_char) (by norm_num)
private lemma pr_2203 : Nat.Prime 2203 := by
  refine lucas_primality 2203 (5 : ZMod 2203) (by rw [show 2203 - 1 = 2202 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 3, 367] : List ℕ) := by
    refine prod_dvd_cov 2202 [2, 3, 367] [1, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_367
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (2203 - 1) / 2 = 1101 by norm_num]; exact zmod_ne_one_of_eq (r := 2202) (by reduce_mod_char) (by norm_num)
  · rw [show (2203 - 1) / 3 = 734 by norm_num]; exact zmod_ne_one_of_eq (r := 285) (by reduce_mod_char) (by norm_num)
  · rw [show (2203 - 1) / 367 = 6 by norm_num]; exact zmod_ne_one_of_eq (r := 204) (by reduce_mod_char) (by norm_num)
private lemma pr_12497 : Nat.Prime 12497 := by
  refine lucas_primality 12497 (3 : ZMod 12497) (by rw [show 12497 - 1 = 12496 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 11, 71] : List ℕ) := by
    refine prod_dvd_cov 12496 [2, 11, 71] [4, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_11
    · exact pr_71
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (12497 - 1) / 2 = 6248 by norm_num]; exact zmod_ne_one_of_eq (r := 12496) (by reduce_mod_char) (by norm_num)
  · rw [show (12497 - 1) / 11 = 1136 by norm_num]; exact zmod_ne_one_of_eq (r := 5687) (by reduce_mod_char) (by norm_num)
  · rw [show (12497 - 1) / 71 = 176 by norm_num]; exact zmod_ne_one_of_eq (r := 9013) (by reduce_mod_char) (by norm_num)
private lemma pr_52673 : Nat.Prime 52673 := by
  refine lucas_primality 52673 (3 : ZMod 52673) (by rw [show 52673 - 1 = 52672 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 823] : List ℕ) := by
    refine prod_dvd_cov 52672 [2, 823] [6, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact pr_2
    · exact pr_823
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcov
  rcases hcov with rfl | rfl
  · rw [show (52673 - 1) / 2 = 26336 by norm_num]; exact zmod_ne_one_of_eq (r := 52672) (by reduce_mod_char) (by norm_num)
  · rw [show (52673 - 1) / 823 = 64 by norm_num]; exact zmod_ne_one_of_eq (r := 26011) (by reduce_mod_char) (by norm_num)
private lemma pr_1896229 : Nat.Prime 1896229 := by
  refine lucas_primality 1896229 (2 : ZMod 1896229) (by rw [show 1896229 - 1 = 1896228 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 3, 52673] : List ℕ) := by
    refine prod_dvd_cov 1896228 [2, 3, 52673] [2, 2, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_52673
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcov
  rcases hcov with rfl | rfl | rfl
  · rw [show (1896229 - 1) / 2 = 948114 by norm_num]; exact zmod_ne_one_of_eq (r := 1896228) (by reduce_mod_char) (by norm_num)
  · rw [show (1896229 - 1) / 3 = 632076 by norm_num]; exact zmod_ne_one_of_eq (r := 1634291) (by reduce_mod_char) (by norm_num)
  · rw [show (1896229 - 1) / 52673 = 36 by norm_num]; exact zmod_ne_one_of_eq (r := 137776) (by reduce_mod_char) (by norm_num)
private lemma pr_6939437 : Nat.Prime 6939437 := by
  refine lucas_primality 6939437 (2 : ZMod 6939437) (by rw [show 6939437 - 1 = 6939436 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 7, 139, 1783] : List ℕ) := by
    refine prod_dvd_cov 6939436 [2, 7, 139, 1783] [2, 1, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_7
    · exact pr_139
    · exact pr_1783
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcov
  rcases hcov with rfl | rfl | rfl | rfl
  · rw [show (6939437 - 1) / 2 = 3469718 by norm_num]; exact zmod_ne_one_of_eq (r := 6939436) (by reduce_mod_char) (by norm_num)
  · rw [show (6939437 - 1) / 7 = 991348 by norm_num]; exact zmod_ne_one_of_eq (r := 4173844) (by reduce_mod_char) (by norm_num)
  · rw [show (6939437 - 1) / 139 = 49924 by norm_num]; exact zmod_ne_one_of_eq (r := 4771566) (by reduce_mod_char) (by norm_num)
  · rw [show (6939437 - 1) / 1783 = 3892 by norm_num]; exact zmod_ne_one_of_eq (r := 1814079) (by reduce_mod_char) (by norm_num)
private lemma pr_55515497 : Nat.Prime 55515497 := by
  refine lucas_primality 55515497 (3 : ZMod 55515497) (by rw [show 55515497 - 1 = 55515496 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 6939437] : List ℕ) := by
    refine prod_dvd_cov 55515496 [2, 6939437] [3, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact pr_2
    · exact pr_6939437
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcov
  rcases hcov with rfl | rfl
  · rw [show (55515497 - 1) / 2 = 27757748 by norm_num]; exact zmod_ne_one_of_eq (r := 55515496) (by reduce_mod_char) (by norm_num)
  · rw [show (55515497 - 1) / 6939437 = 8 by norm_num]; exact zmod_ne_one_of_eq (r := 6561) (by reduce_mod_char) (by norm_num)
private lemma pr_18533742247 : Nat.Prime 18533742247 := by
  refine lucas_primality 18533742247 (6 : ZMod 18533742247) (by rw [show 18533742247 - 1 = 18533742246 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 3, 181, 1896229] : List ℕ) := by
    refine prod_dvd_cov 18533742246 [2, 3, 181, 1896229] [1, 3, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_181
    · exact pr_1896229
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcov
  rcases hcov with rfl | rfl | rfl | rfl
  · rw [show (18533742247 - 1) / 2 = 9266871123 by norm_num]; exact zmod_ne_one_of_eq (r := 18533742246) (by reduce_mod_char) (by norm_num)
  · rw [show (18533742247 - 1) / 3 = 6177914082 by norm_num]; exact zmod_ne_one_of_eq (r := 17436423204) (by reduce_mod_char) (by norm_num)
  · rw [show (18533742247 - 1) / 181 = 102396366 by norm_num]; exact zmod_ne_one_of_eq (r := 4318986892) (by reduce_mod_char) (by norm_num)
  · rw [show (18533742247 - 1) / 1896229 = 9774 by norm_num]; exact zmod_ne_one_of_eq (r := 16378712013) (by reduce_mod_char) (by norm_num)
private lemma pr_733803839347 : Nat.Prime 733803839347 := by
  refine lucas_primality 733803839347 (2 : ZMod 733803839347) (by rw [show 733803839347 - 1 = 733803839346 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 3, 2203, 55515497] : List ℕ) := by
    refine prod_dvd_cov 733803839346 [2, 3, 2203, 55515497] [1, 1, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_2203
    · exact pr_55515497
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcov
  rcases hcov with rfl | rfl | rfl | rfl
  · rw [show (733803839347 - 1) / 2 = 366901919673 by norm_num]; exact zmod_ne_one_of_eq (r := 733803839346) (by reduce_mod_char) (by norm_num)
  · rw [show (733803839347 - 1) / 3 = 244601279782 by norm_num]; exact zmod_ne_one_of_eq (r := 401179229705) (by reduce_mod_char) (by norm_num)
  · rw [show (733803839347 - 1) / 2203 = 333092982 by norm_num]; exact zmod_ne_one_of_eq (r := 589562106673) (by reduce_mod_char) (by norm_num)
  · rw [show (733803839347 - 1) / 55515497 = 13218 by norm_num]; exact zmod_ne_one_of_eq (r := 232562832822) (by reduce_mod_char) (by norm_num)
private lemma pr_116503103764643 : Nat.Prime 116503103764643 := by
  refine lucas_primality 116503103764643 (2 : ZMod 116503103764643) (by rw [show 116503103764643 - 1 = 116503103764642 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 7, 449, 18533742247] : List ℕ) := by
    refine prod_dvd_cov 116503103764642 [2, 7, 449, 18533742247] [1, 1, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_7
    · exact pr_449
    · exact pr_18533742247
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcov
  rcases hcov with rfl | rfl | rfl | rfl
  · rw [show (116503103764643 - 1) / 2 = 58251551882321 by norm_num]; exact zmod_ne_one_of_eq (r := 116503103764642) (by reduce_mod_char) (by norm_num)
  · rw [show (116503103764643 - 1) / 7 = 16643300537806 by norm_num]; exact zmod_ne_one_of_eq (r := 10593569056013) (by reduce_mod_char) (by norm_num)
  · rw [show (116503103764643 - 1) / 449 = 259472391458 by norm_num]; exact zmod_ne_one_of_eq (r := 12829831376547) (by reduce_mod_char) (by norm_num)
  · rw [show (116503103764643 - 1) / 18533742247 = 6286 by norm_num]; exact zmod_ne_one_of_eq (r := 65489195555553) (by reduce_mod_char) (by norm_num)
private lemma pr_59649589127497217 : Nat.Prime 59649589127497217 := by
  refine lucas_primality 59649589127497217 (3 : ZMod 59649589127497217) (by rw [show 59649589127497217 - 1 = 59649589127497216 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 116503103764643] : List ℕ) := by
    refine prod_dvd_cov 59649589127497216 [2, 116503103764643] [9, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact pr_2
    · exact pr_116503103764643
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcov
  rcases hcov with rfl | rfl
  · rw [show (59649589127497217 - 1) / 2 = 29824794563748608 by norm_num]; exact zmod_ne_one_of_eq (r := 59649589127497216) (by reduce_mod_char) (by norm_num)
  · rw [show (59649589127497217 - 1) / 116503103764643 = 512 by norm_num]; exact zmod_ne_one_of_eq (r := 20416608684428934) (by reduce_mod_char) (by norm_num)
private lemma pr_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  refine lucas_primality 5704689200685129054721 (21 : ZMod 5704689200685129054721) (by rw [show 5704689200685129054721 - 1 = 5704689200685129054720 by norm_num]; reduce_mod_char) ?_
  intro q hq hqdvd
  have hcov : q ∈ ([2, 3, 5, 12497, 733803839347] : List ℕ) := by
    refine prod_dvd_cov 5704689200685129054720 [2, 3, 5, 12497, 733803839347] [9, 5, 1, 1, 1] (by norm_num) ?_ q hq hqdvd
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_12497
    · exact pr_733803839347
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcov
  rcases hcov with rfl | rfl | rfl | rfl | rfl
  · rw [show (5704689200685129054721 - 1) / 2 = 2852344600342564527360 by norm_num]; exact zmod_ne_one_of_eq (r := 5704689200685129054720) (by reduce_mod_char) (by norm_num)
  · rw [show (5704689200685129054721 - 1) / 3 = 1901563066895043018240 by norm_num]; exact zmod_ne_one_of_eq (r := 2079877874432748107725) (by reduce_mod_char) (by norm_num)
  · rw [show (5704689200685129054721 - 1) / 5 = 1140937840137025810944 by norm_num]; exact zmod_ne_one_of_eq (r := 10029027896913374990) (by reduce_mod_char) (by norm_num)
  · rw [show (5704689200685129054721 - 1) / 12497 = 456484692380981760 by norm_num]; exact zmod_ne_one_of_eq (r := 1509085296944985134886) (by reduce_mod_char) (by norm_num)
  · rw [show (5704689200685129054721 - 1) / 733803839347 = 7774133760 by norm_num]; exact zmod_ne_one_of_eq (r := 5188443542004454288865) (by reduce_mod_char) (by norm_num)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1.H1 := by
  intro n S
  dsimp only
  intro hn hs hsize hweight _ _ h223 _ hsmall hcard hphase
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2dvd : 2 ∣ n := by
    by_contra h
    have h0 : padicValNat 2 n = 0 := padicValNat.eq_zero_of_not_dvd h
    rw [h0] at hphase
    exact (by decide : 0 % 256 ≠ 128) hphase
  have h2fact : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
    rw [← Nat.factorization_def n Nat.prime_two, ← hprod]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩)
  have hf7_dvd : 1 + 2 ^ 128 ∣ 2 * n :=
    dvd_trans (one_add_pow_dvd_of_mod (b := 2) (m := 128) hphase) h2fact
  have hf7_eq : 59649589127497217 * 5704689200685129054721 = 1 + 2 ^ 128 := by norm_num
  have hPn : 59649589127497217 ∣ n := by
    have h1 : 59649589127497217 ∣ 2 * n :=
      dvd_trans (hf7_eq ▸ dvd_mul_right _ _) hf7_dvd
    exact (pr_59649589127497217.dvd_mul.mp h1).resolve_left
      (fun h => (by norm_num : 59649589127497217 ≠ 2)
        ((Nat.prime_dvd_prime_iff_eq pr_59649589127497217 Nat.prime_two).mp h))
  have hQn : 5704689200685129054721 ∣ n := by
    have h1 : 5704689200685129054721 ∣ 2 * n :=
      dvd_trans (hf7_eq ▸ dvd_mul_left _ _) hf7_dvd
    exact (pr_5704689200685129054721.dvd_mul.mp h1).resolve_left
      (fun h => (by norm_num : 5704689200685129054721 ≠ 2)
        ((Nat.prime_dvd_prime_iff_eq pr_5704689200685129054721 Nat.prime_two).mp h))
  clear hf7_eq hf7_dvd h2fact h2dvd
  have hpfact : ∀ p : ℕ, p.Prime → p ∣ n → 1 + p ^ n.factorization p ∣ 2 * n := by
    intro p hp hpn
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩)
  have kill_small : ∀ (X m q : ℕ), X.Prime → X ∣ n →
      n.factorization X % (2 * m) = m →
      q.Prime → q ≠ 2 → q < 2100 →
      ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      q ∣ 1 + X ^ m → False := by
    intro X m q hX hXn hmod hq hq2 hqlt hqforb hqd
    have h1 : q ∣ 2 * n :=
      dvd_trans hqd (dvd_trans (one_add_pow_dvd_of_mod hmod) (hpfact X hX hXn))
    have hqn : q ∣ n := (hq.dvd_mul.mp h1).resolve_left
      (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
    exact hqforb (hsmall q hq hqn hqlt)
  have prod_one_le : ∀ (U : Finset ℕ) (f : ℕ → ℚ), (∀ p ∈ U, (1 : ℚ) ≤ f p) → (1 : ℚ) ≤ ∏ p ∈ U, f p := by
    intro U f hf
    induction U using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons]
      have h1 : (1 : ℚ) ≤ f a := hf a (Finset.mem_cons_self a s)
      have h2 : (1 : ℚ) ≤ ∏ p ∈ s, f p := ih (fun p hp => hf p (Finset.mem_cons_of_mem hp))
      nlinarith only [h1, h2]
  have h223_not_S : 223 ∉ S := by
    intro hmem
    have hge1 : ∀ p ∈ S, (1 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)) := by
      intro p hp
      have hsz := (hsize p hp).2
      have hden : (0 : ℚ) < (p : ℚ) - 2 - (S.card : ℚ) := by
        have h1 : (S.card : ℚ) + 3 ≤ (p : ℚ) := by exact_mod_cast hsz
        linarith only [h1]
      rw [one_le_div hden]
      have h0 : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
      linarith only [h0]
    have hterm_le : ((223 : ℚ) + 1) / ((223 : ℚ) - 2 - (S.card : ℚ)) ≤
        ∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))) := by
      rw [← Finset.mul_prod_erase S _ hmem]
      have hrest : (1 : ℚ) ≤ ∏ p ∈ S.erase 223, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))) :=
        prod_one_le (S.erase 223) _ (fun p hp => hge1 p (Finset.mem_of_mem_erase hp))
      have hpos : (0 : ℚ) ≤ ((223 : ℚ) + 1) / ((223 : ℚ) - 2 - (S.card : ℚ)) := by
        linarith only [hge1 223 hmem]
      simpa using mul_le_mul_of_nonneg_left hrest hpos
    have hle : ((223 : ℚ) + 1) / ((223 : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 :=
      hterm_le.trans hweight
    have hden_pos : (0 : ℚ) < (223 : ℚ) - 2 - (S.card : ℚ) := by
      have hsz : (S.card : ℚ) + 3 ≤ 223 := by exact_mod_cast (hsize 223 hmem).2
      linarith only [hsz]
    have hcardQ : (3 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard
    rw [div_le_iff₀ hden_pos] at hle
    linarith only [hle, hcardQ]
  have hval223 : n.factorization 223 = 1 := by
    have hnsq : ¬ 223 ^ 2 ∣ n := fun hsq => h223_not_S ((hs 223).mpr ⟨pr_223, by decide, hsq⟩)
    have hpos : 0 < n.factorization 223 := by
      rw [Nat.factorization_def n pr_223]
      have : Fact (Nat.Prime 223) := ⟨pr_223⟩
      exact one_le_padicValNat_of_dvd hn0 h223
    by_contra hne
    have hge2 : 2 ≤ n.factorization 223 := by clear * - hpos hne; omega
    exact hnsq (dvd_trans (pow_dvd_pow 223 hge2) (Nat.ordProj_dvd n 223))
  have hQ_not_odd : n.factorization 5704689200685129054721 % 2 ≠ 1 := by
    intro hodd
    have h7Q : 7 ∣ 1 + 5704689200685129054721 ^ n.factorization 5704689200685129054721 :=
      dvd_trans (by norm_num : 7 ∣ 1 + 5704689200685129054721 ^ 1)
        (one_add_pow_dvd_of_mod (b := 5704689200685129054721) (m := 1) hodd)
    have h7_223 : 7 ∣ 1 + 223 ^ n.factorization 223 := by rw [hval223]; decide
    have hpair_sub : ({223, 5704689200685129054721} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨pr_223, h223, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨pr_5704689200685129054721, hQn, hn0⟩
    have hmul_dvd : (1 + 223 ^ n.factorization 223) *
        (1 + 5704689200685129054721 ^ n.factorization 5704689200685129054721) ∣ 2 * n := by
      have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hpair_sub
      rw [hprod, Finset.prod_pair (by norm_num)] at h1
      exact h1
    have h49 : 7 ^ 2 ∣ 2 * n := by
      rw [sq]
      exact dvd_trans (mul_dvd_mul h7_223 h7Q) hmul_dvd
    have h49n : 7 ^ 2 ∣ n :=
      (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime (7 ^ 2) 2) h49)
    have h7S : 7 ∈ S := (hs 7).mpr ⟨pr_7, by decide, h49n⟩
    have h128 := (hsize 7 h7S).1
    exact (by decide : ¬ 128 ≤ 7) h128
  have he_pos : 0 < n.factorization 59649589127497217 := by
    rw [Nat.factorization_def n pr_59649589127497217]
    have : Fact (Nat.Prime 59649589127497217) := ⟨pr_59649589127497217⟩
    exact one_le_padicValNat_of_dvd hn0 hPn
  have hf_pos : 0 < n.factorization 5704689200685129054721 := by
    rw [Nat.factorization_def n pr_5704689200685129054721]
    have : Fact (Nat.Prime 5704689200685129054721) := ⟨pr_5704689200685129054721⟩
    exact one_le_padicValNat_of_dvd hn0 hQn
  have he1 : n.factorization 59649589127497217 % 2 ≠ 1 := fun h =>
    kill_small 59649589127497217 1 733 pr_59649589127497217 hPn h pr_733 (by decide) (by decide) (by decide)
      (dvd_one_add_pow_zmod (by reduce_mod_char))
  have he2 : n.factorization 59649589127497217 % 4 ≠ 2 := fun h =>
    kill_small 59649589127497217 2 17 pr_59649589127497217 hPn h pr_17 (by decide) (by decide) (by decide)
      (dvd_one_add_pow_zmod (by reduce_mod_char))
  have he4 : n.factorization 59649589127497217 % 8 ≠ 4 := fun h =>
    kill_small 59649589127497217 4 97 pr_59649589127497217 hPn h pr_97 (by decide) (by decide) (by decide)
      (dvd_one_add_pow_zmod (by reduce_mod_char))
  have he8 : n.factorization 59649589127497217 % 16 ≠ 8 := fun h =>
    kill_small 59649589127497217 8 113 pr_59649589127497217 hPn h pr_113 (by decide) (by decide) (by decide)
      (dvd_one_add_pow_zmod (by reduce_mod_char))
  have he64 : n.factorization 59649589127497217 % 128 ≠ 64 := fun h =>
    kill_small 59649589127497217 64 1409 pr_59649589127497217 hPn h pr_1409 (by decide) (by decide) (by decide)
      (dvd_one_add_pow_zmod (by reduce_mod_char))
  have he128 : n.factorization 59649589127497217 % 256 ≠ 128 := fun h =>
    kill_small 59649589127497217 128 257 pr_59649589127497217 hPn h pr_257 (by decide) (by decide) (by decide)
      (dvd_one_add_pow_zmod (by reduce_mod_char))
  have hf2 : n.factorization 5704689200685129054721 % 4 ≠ 2 := fun h =>
    kill_small 5704689200685129054721 2 277 pr_5704689200685129054721 hQn h pr_277 (by decide) (by decide) (by decide)
      (dvd_one_add_pow_zmod (by reduce_mod_char))
  have hf4 : n.factorization 5704689200685129054721 % 8 ≠ 4 := fun h =>
    kill_small 5704689200685129054721 4 17 pr_5704689200685129054721 hQn h pr_17 (by decide) (by decide) (by decide)
      (dvd_one_add_pow_zmod (by reduce_mod_char))
  have hf64 : n.factorization 5704689200685129054721 % 128 ≠ 64 := fun h =>
    kill_small 5704689200685129054721 64 769 pr_5704689200685129054721 hQn h pr_769 (by decide) (by decide) (by decide)
      (dvd_one_add_pow_zmod (by reduce_mod_char))
  have hf128 : n.factorization 5704689200685129054721 % 256 ≠ 128 := fun h =>
    kill_small 5704689200685129054721 128 257 pr_5704689200685129054721 hQn h pr_257 (by decide) (by decide) (by decide)
      (dvd_one_add_pow_zmod (by reduce_mod_char))
  have he16 : n.factorization 59649589127497217 % 16 = 0 := by
    clear * - he1 he2 he4 he8; omega
  have hf8 : n.factorization 5704689200685129054721 % 8 = 0 := by
    clear * - hQ_not_odd hf2 hf4; omega
  have hPS : 59649589127497217 ∈ S := by
    refine (hs _).mpr ⟨pr_59649589127497217, by norm_num, ?_⟩
    have hge2 : 2 ≤ n.factorization 59649589127497217 := by clear * - he_pos he16; omega
    exact dvd_trans (pow_dvd_pow _ hge2)
      (Nat.ordProj_dvd n 59649589127497217)
  have hQS : 5704689200685129054721 ∈ S := by
    refine (hs _).mpr ⟨pr_5704689200685129054721, by norm_num, ?_⟩
    have hge2 : 2 ≤ n.factorization 5704689200685129054721 := by clear * - hf_pos hf8; omega
    exact dvd_trans (pow_dvd_pow _ hge2)
      (Nat.ordProj_dvd n 5704689200685129054721)
  exact ⟨hPS, hQS, he16, hf8, he64, he128, hf64, hf128⟩

