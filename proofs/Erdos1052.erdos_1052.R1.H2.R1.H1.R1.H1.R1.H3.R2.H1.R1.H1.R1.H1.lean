import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1
import Mathlib

/-!
Author: Robert Leshner (rleshner), with AI assistance.
Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H1 via explicit
ordinary-prime weight lower bounds checked in the Lean kernel.
-/

private def powMod (b e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let h := powMod b (e / 2) m
    if e % 2 = 0 then (h * h) % m else (h * h % m * b) % m

private lemma powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    unfold powMod
    split_ifs with h0 he
    · simp [h0]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      rw [ih (e / 2) hlt, ← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = e by omega]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      dsimp only
      rw [ih (e / 2) hlt, ← Nat.mul_mod, Nat.mod_mul_mod, ← pow_add, ← pow_succ,
        show e / 2 + e / 2 + 1 = e by omega]

private lemma dvd_pow_add_one {p b e : ℕ} (hp : 1 < p) (h : powMod b e p = p - 1) :
    p ∣ b ^ e + 1 := by
  rw [powMod_eq] at h
  have : (b ^ e + 1) % p = 0 := by
    rw [Nat.add_mod, h, Nat.mod_eq_of_lt hp, show (p - 1) + 1 = p by omega, Nat.mod_self]
  exact Nat.dvd_of_mod_eq_zero this

private lemma pow_add_one_dvd_of_odd_mul {b d e : ℕ} (hodd : e % 2 = 1) (hd : d ∣ e) :
    b ^ d + 1 ∣ b ^ e + 1 := by
  rcases hd with ⟨k, rfl⟩
  have hk_odd : Odd k := by
    rw [Nat.odd_iff]
    by_contra h
    have hk0 : k % 2 = 0 := by omega
    have : (d * k) % 2 = 0 := by rw [Nat.mul_mod, hk0]; simp
    omega
  have h1 := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 hk_odd
  simpa [pow_mul, one_pow] using h1

private lemma pow_add_one_dvd_of_mod {b i a : ℕ} (h : a % (2 * i) = i) :
    b ^ i + 1 ∣ b ^ a + 1 := by
  obtain ⟨t, ht⟩ : ∃ t, a = i * (2 * t + 1) := ⟨a / (2 * i), by
    have := Nat.div_add_mod a (2 * i)
    rw [h] at this; linarith⟩
  have h1 := Odd.nat_add_dvd_pow_add_pow (b ^ i) 1 ⟨t, rfl⟩
  rw [ht, pow_mul]
  simpa [one_pow] using h1

private lemma prime_of_lucas (p a : ℕ) (hp : 2 ≤ p) (ha1 : powMod a (p - 1) p = 1)
    (qs : List ℕ) (hqs : ∀ q ∈ qs, q.Prime ∧ q ∣ p - 1 ∧ powMod a ((p - 1) / q) p ≠ 1)
    (hcov : ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∈ qs) : p.Prime := by
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [powMod_eq] at ha1
    have h1 : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff]
      change a ^ (p - 1) % p = 1 % p
      rw [ha1, Nat.mod_eq_of_lt (by omega)]
    simpa using h1
  · intro q hq hqdvd
    have hmem := hcov q hq hqdvd
    have hne := (hqs q hmem).2.2
    rw [powMod_eq] at hne
    intro heq
    apply hne
    have hcast : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using heq
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    change a ^ ((p - 1) / q) % p = 1 % p at hmod
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod
    exact hmod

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
private lemma pr_17 : Nat.Prime 17 := by decide +kernel
private lemma pr_19 : Nat.Prime 19 := by decide +kernel
private lemma pr_23 : Nat.Prime 23 := by decide +kernel
private lemma pr_29 : Nat.Prime 29 := by decide +kernel
private lemma pr_31 : Nat.Prime 31 := by decide +kernel
private lemma pr_37 : Nat.Prime 37 := by decide +kernel
private lemma pr_41 : Nat.Prime 41 := by decide +kernel
private lemma pr_43 : Nat.Prime 43 := by decide +kernel
private lemma pr_47 : Nat.Prime 47 := by decide +kernel
private lemma pr_53 : Nat.Prime 53 := by decide +kernel
private lemma pr_59 : Nat.Prime 59 := by decide +kernel
private lemma pr_67 : Nat.Prime 67 := by decide +kernel
private lemma pr_73 : Nat.Prime 73 := by decide +kernel
private lemma pr_79 : Nat.Prime 79 := by decide +kernel
private lemma pr_83 : Nat.Prime 83 := by decide +kernel
private lemma pr_89 : Nat.Prime 89 := by decide +kernel
private lemma pr_97 : Nat.Prime 97 := by decide +kernel
private lemma pr_103 : Nat.Prime 103 := by decide +kernel
private lemma pr_109 : Nat.Prime 109 := by decide +kernel
private lemma pr_131 : Nat.Prime 131 := by decide +kernel
private lemma pr_139 : Nat.Prime 139 := by decide +kernel
private lemma pr_149 : Nat.Prime 149 := by decide +kernel
private lemma pr_151 : Nat.Prime 151 := by decide +kernel
private lemma pr_157 : Nat.Prime 157 := by decide +kernel
private lemma pr_167 : Nat.Prime 167 := by decide +kernel
private lemma pr_193 : Nat.Prime 193 := by decide +kernel
private lemma pr_197 : Nat.Prime 197 := by decide +kernel
private lemma pr_211 : Nat.Prime 211 := by decide +kernel
private lemma pr_227 : Nat.Prime 227 := by decide +kernel
private lemma pr_229 : Nat.Prime 229 := by decide +kernel
private lemma pr_233 : Nat.Prime 233 := by decide +kernel
private lemma pr_239 : Nat.Prime 239 := by decide +kernel
private lemma pr_241 : Nat.Prime 241 := by decide +kernel
private lemma pr_257 : Nat.Prime 257 := by decide +kernel
private lemma pr_263 : Nat.Prime 263 := by decide +kernel
private lemma pr_269 : Nat.Prime 269 := by decide +kernel
private lemma pr_271 : Nat.Prime 271 := by decide +kernel
private lemma pr_277 : Nat.Prime 277 := by decide +kernel
private lemma pr_281 : Nat.Prime 281 := by decide +kernel
private lemma pr_283 : Nat.Prime 283 := by decide +kernel
private lemma pr_293 : Nat.Prime 293 := by decide +kernel
private lemma pr_307 : Nat.Prime 307 := by decide +kernel
private lemma pr_311 : Nat.Prime 311 := by decide +kernel
private lemma pr_313 : Nat.Prime 313 := by decide +kernel
private lemma pr_317 : Nat.Prime 317 := by decide +kernel
private lemma pr_331 : Nat.Prime 331 := by decide +kernel
private lemma pr_337 : Nat.Prime 337 := by decide +kernel
private lemma pr_347 : Nat.Prime 347 := by decide +kernel
private lemma pr_349 : Nat.Prime 349 := by decide +kernel
private lemma pr_359 : Nat.Prime 359 := by decide +kernel
private lemma pr_367 : Nat.Prime 367 := by decide +kernel
private lemma pr_373 : Nat.Prime 373 := by decide +kernel
private lemma pr_379 : Nat.Prime 379 := by decide +kernel
private lemma pr_389 : Nat.Prime 389 := by decide +kernel
private lemma pr_397 : Nat.Prime 397 := by decide +kernel
private lemma pr_431 : Nat.Prime 431 := by decide +kernel
private lemma pr_433 : Nat.Prime 433 := by decide +kernel
private lemma pr_439 : Nat.Prime 439 := by decide +kernel
private lemma pr_443 : Nat.Prime 443 := by decide +kernel
private lemma pr_449 : Nat.Prime 449 := by decide +kernel
private lemma pr_467 : Nat.Prime 467 := by decide +kernel
private lemma pr_479 : Nat.Prime 479 := by decide +kernel
private lemma pr_499 : Nat.Prime 499 := by decide +kernel
private lemma pr_503 : Nat.Prime 503 := by decide +kernel
private lemma pr_547 : Nat.Prime 547 := by decide +kernel
private lemma pr_569 : Nat.Prime 569 := by decide +kernel
private lemma pr_571 : Nat.Prime 571 := by decide +kernel
private lemma pr_577 : Nat.Prime 577 := by decide +kernel
private lemma pr_587 : Nat.Prime 587 := by decide +kernel
private lemma pr_601 : Nat.Prime 601 := by decide +kernel
private lemma pr_607 : Nat.Prime 607 := by decide +kernel
private lemma pr_613 : Nat.Prime 613 := by decide +kernel
private lemma pr_617 : Nat.Prime 617 := by decide +kernel
private lemma pr_631 : Nat.Prime 631 := by decide +kernel
private lemma pr_641 : Nat.Prime 641 := by decide +kernel
private lemma pr_647 : Nat.Prime 647 := by decide +kernel
private lemma pr_653 : Nat.Prime 653 := by decide +kernel
private lemma pr_659 : Nat.Prime 659 := by decide +kernel
private lemma pr_661 : Nat.Prime 661 := by decide +kernel
private lemma pr_673 : Nat.Prime 673 := by decide +kernel
private lemma pr_683 : Nat.Prime 683 := by decide +kernel
private lemma pr_719 : Nat.Prime 719 := by decide +kernel
private lemma pr_727 : Nat.Prime 727 := by decide +kernel
private lemma pr_757 : Nat.Prime 757 := by decide +kernel
private lemma pr_761 : Nat.Prime 761 := by decide +kernel
private lemma pr_797 : Nat.Prime 797 := by decide +kernel
private lemma pr_809 : Nat.Prime 809 := by decide +kernel
private lemma pr_821 : Nat.Prime 821 := by decide +kernel
private lemma pr_829 : Nat.Prime 829 := by decide +kernel
private lemma pr_859 : Nat.Prime 859 := by decide +kernel
private lemma pr_863 : Nat.Prime 863 := by decide +kernel
private lemma pr_881 : Nat.Prime 881 := by decide +kernel
private lemma pr_883 : Nat.Prime 883 := by decide +kernel
private lemma pr_887 : Nat.Prime 887 := by decide +kernel
private lemma pr_911 : Nat.Prime 911 := by decide +kernel
private lemma pr_919 : Nat.Prime 919 := by decide +kernel
private lemma pr_937 : Nat.Prime 937 := by decide +kernel
private lemma pr_941 : Nat.Prime 941 := by decide +kernel
private lemma pr_967 : Nat.Prime 967 := by decide +kernel
private lemma pr_977 : Nat.Prime 977 := by decide +kernel
private lemma pr_997 : Nat.Prime 997 := by decide +kernel
private lemma pr_1013 : Nat.Prime 1013 := by
  refine prime_of_lucas 1013 3 (by decide) (by decide +kernel) [2, 11, 23] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_11, by decide, by decide +kernel⟩
    · exact ⟨pr_23, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1012 [2, 11, 23] [2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_11
    · exact pr_23
private lemma pr_1021 : Nat.Prime 1021 := by
  refine prime_of_lucas 1021 10 (by decide) (by decide +kernel) [2, 3, 5, 17] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_17, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1020 [2, 3, 5, 17] [2, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_17
private lemma pr_1033 : Nat.Prime 1033 := by
  refine prime_of_lucas 1033 5 (by decide) (by decide +kernel) [2, 3, 43] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_43, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1032 [2, 3, 43] [3, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_43
private lemma pr_1049 : Nat.Prime 1049 := by
  refine prime_of_lucas 1049 3 (by decide) (by decide +kernel) [2, 131] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_131, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1048 [2, 131] [3, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_131
private lemma pr_1061 : Nat.Prime 1061 := by
  refine prime_of_lucas 1061 2 (by decide) (by decide +kernel) [2, 5, 53] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_53, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1060 [2, 5, 53] [2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_53
private lemma pr_1181 : Nat.Prime 1181 := by
  refine prime_of_lucas 1181 7 (by decide) (by decide +kernel) [2, 5, 59] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_59, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1180 [2, 5, 59] [2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_59
private lemma pr_1319 : Nat.Prime 1319 := by
  refine prime_of_lucas 1319 13 (by decide) (by decide +kernel) [2, 659] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_659, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1318 [2, 659] [1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_659
private lemma pr_1367 : Nat.Prime 1367 := by
  refine prime_of_lucas 1367 5 (by decide) (by decide +kernel) [2, 683] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_683, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1366 [2, 683] [1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_683
private lemma pr_1399 : Nat.Prime 1399 := by
  refine prime_of_lucas 1399 13 (by decide) (by decide +kernel) [2, 3, 233] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_233, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1398 [2, 3, 233] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_233
private lemma pr_1493 : Nat.Prime 1493 := by
  refine prime_of_lucas 1493 2 (by decide) (by decide +kernel) [2, 373] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_373, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1492 [2, 373] [2, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_373
private lemma pr_1543 : Nat.Prime 1543 := by
  refine prime_of_lucas 1543 5 (by decide) (by decide +kernel) [2, 3, 257] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_257, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1542 [2, 3, 257] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_257
private lemma pr_1663 : Nat.Prime 1663 := by
  refine prime_of_lucas 1663 3 (by decide) (by decide +kernel) [2, 3, 277] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_277, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1662 [2, 3, 277] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_277
private lemma pr_1699 : Nat.Prime 1699 := by
  refine prime_of_lucas 1699 3 (by decide) (by decide +kernel) [2, 3, 283] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_283, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1698 [2, 3, 283] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_283
private lemma pr_1759 : Nat.Prime 1759 := by
  refine prime_of_lucas 1759 6 (by decide) (by decide +kernel) [2, 3, 293] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_293, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1758 [2, 3, 293] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_293
private lemma pr_1823 : Nat.Prime 1823 := by
  refine prime_of_lucas 1823 5 (by decide) (by decide +kernel) [2, 911] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_911, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1822 [2, 911] [1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_911
private lemma pr_1867 : Nat.Prime 1867 := by
  refine prime_of_lucas 1867 2 (by decide) (by decide +kernel) [2, 3, 311] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_311, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1866 [2, 3, 311] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_311
private lemma pr_1879 : Nat.Prime 1879 := by
  refine prime_of_lucas 1879 6 (by decide) (by decide +kernel) [2, 3, 313] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_313, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1878 [2, 3, 313] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_313
private lemma pr_1987 : Nat.Prime 1987 := by
  refine prime_of_lucas 1987 2 (by decide) (by decide +kernel) [2, 3, 331] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_331, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1986 [2, 3, 331] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_331
private lemma pr_2099 : Nat.Prime 2099 := by
  refine prime_of_lucas 2099 2 (by decide) (by decide +kernel) [2, 1049] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_1049, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 2098 [2, 1049] [1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_1049
private lemma pr_2203 : Nat.Prime 2203 := by
  refine prime_of_lucas 2203 5 (by decide) (by decide +kernel) [2, 3, 367] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_367, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 2202 [2, 3, 367] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_367
private lemma pr_2213 : Nat.Prime 2213 := by
  refine prime_of_lucas 2213 2 (by decide) (by decide +kernel) [2, 7, 79] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_79, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 2212 [2, 7, 79] [2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_7
    · exact pr_79
private lemma pr_2383 : Nat.Prime 2383 := by
  refine prime_of_lucas 2383 5 (by decide) (by decide +kernel) [2, 3, 397] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_397, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 2382 [2, 3, 397] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_397
private lemma pr_2687 : Nat.Prime 2687 := by
  refine prime_of_lucas 2687 5 (by decide) (by decide +kernel) [2, 17, 79] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_17, by decide, by decide +kernel⟩
    · exact ⟨pr_79, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 2686 [2, 17, 79] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_17
    · exact pr_79
private lemma pr_2731 : Nat.Prime 2731 := by
  refine prime_of_lucas 2731 3 (by decide) (by decide +kernel) [2, 3, 5, 7, 13] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 2730 [2, 3, 5, 7, 13] [1, 1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_7
    · exact pr_13
private lemma pr_2749 : Nat.Prime 2749 := by
  refine prime_of_lucas 2749 6 (by decide) (by decide +kernel) [2, 3, 229] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_229, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 2748 [2, 3, 229] [2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_229
private lemma pr_3001 : Nat.Prime 3001 := by
  refine prime_of_lucas 3001 14 (by decide) (by decide +kernel) [2, 3, 5] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 3000 [2, 3, 5] [3, 1, 3] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
private lemma pr_3019 : Nat.Prime 3019 := by
  refine prime_of_lucas 3019 2 (by decide) (by decide +kernel) [2, 3, 503] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_503, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 3018 [2, 3, 503] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_503
private lemma pr_3331 : Nat.Prime 3331 := by
  refine prime_of_lucas 3331 3 (by decide) (by decide +kernel) [2, 3, 5, 37] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_37, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 3330 [2, 3, 5, 37] [1, 2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_37
private lemma pr_3517 : Nat.Prime 3517 := by
  refine prime_of_lucas 3517 2 (by decide) (by decide +kernel) [2, 3, 293] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_293, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 3516 [2, 3, 293] [2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_293
private lemma pr_3607 : Nat.Prime 3607 := by
  refine prime_of_lucas 3607 5 (by decide) (by decide +kernel) [2, 3, 601] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_601, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 3606 [2, 3, 601] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_601
private lemma pr_3719 : Nat.Prime 3719 := by
  refine prime_of_lucas 3719 7 (by decide) (by decide +kernel) [2, 11, 13] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_11, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 3718 [2, 11, 13] [1, 1, 2] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_11
    · exact pr_13
private lemma pr_3769 : Nat.Prime 3769 := by
  refine prime_of_lucas 3769 7 (by decide) (by decide +kernel) [2, 3, 157] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_157, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 3768 [2, 3, 157] [3, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_157
private lemma pr_4099 : Nat.Prime 4099 := by
  refine prime_of_lucas 4099 2 (by decide) (by decide +kernel) [2, 3, 683] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_683, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 4098 [2, 3, 683] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_683
private lemma pr_4447 : Nat.Prime 4447 := by
  refine prime_of_lucas 4447 3 (by decide) (by decide +kernel) [2, 3, 13, 19] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
    · exact ⟨pr_19, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 4446 [2, 3, 13, 19] [1, 2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_13
    · exact pr_19
private lemma pr_4903 : Nat.Prime 4903 := by
  refine prime_of_lucas 4903 3 (by decide) (by decide +kernel) [2, 3, 19, 43] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_19, by decide, by decide +kernel⟩
    · exact ⟨pr_43, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 4902 [2, 3, 19, 43] [1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_19
    · exact pr_43
private lemma pr_5179 : Nat.Prime 5179 := by
  refine prime_of_lucas 5179 2 (by decide) (by decide +kernel) [2, 3, 863] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_863, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 5178 [2, 3, 863] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_863
private lemma pr_5323 : Nat.Prime 5323 := by
  refine prime_of_lucas 5323 5 (by decide) (by decide +kernel) [2, 3, 887] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_887, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 5322 [2, 3, 887] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_887
private lemma pr_5419 : Nat.Prime 5419 := by
  refine prime_of_lucas 5419 3 (by decide) (by decide +kernel) [2, 3, 7, 43] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_43, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 5418 [2, 3, 7, 43] [1, 2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_43
private lemma pr_5623 : Nat.Prime 5623 := by
  refine prime_of_lucas 5623 5 (by decide) (by decide +kernel) [2, 3, 937] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_937, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 5622 [2, 3, 937] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_937
private lemma pr_5653 : Nat.Prime 5653 := by
  refine prime_of_lucas 5653 5 (by decide) (by decide +kernel) [2, 3, 157] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_157, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 5652 [2, 3, 157] [2, 2, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_157
private lemma pr_6067 : Nat.Prime 6067 := by
  refine prime_of_lucas 6067 2 (by decide) (by decide +kernel) [2, 3, 337] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_337, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 6066 [2, 3, 337] [1, 2, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_337
private lemma pr_6079 : Nat.Prime 6079 := by
  refine prime_of_lucas 6079 17 (by decide) (by decide +kernel) [2, 3, 1013] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_1013, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 6078 [2, 3, 1013] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_1013
private lemma pr_6247 : Nat.Prime 6247 := by
  refine prime_of_lucas 6247 5 (by decide) (by decide +kernel) [2, 3, 347] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_347, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 6246 [2, 3, 347] [1, 2, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_347
private lemma pr_6829 : Nat.Prime 6829 := by
  refine prime_of_lucas 6829 2 (by decide) (by decide +kernel) [2, 3, 569] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_569, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 6828 [2, 3, 569] [2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_569
private lemma pr_7151 : Nat.Prime 7151 := by
  refine prime_of_lucas 7151 7 (by decide) (by decide +kernel) [2, 5, 11, 13] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_11, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 7150 [2, 5, 11, 13] [1, 2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_11
    · exact pr_13
private lemma pr_7213 : Nat.Prime 7213 := by
  refine prime_of_lucas 7213 5 (by decide) (by decide +kernel) [2, 3, 601] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_601, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 7212 [2, 3, 601] [2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_601
private lemma pr_7369 : Nat.Prime 7369 := by
  refine prime_of_lucas 7369 7 (by decide) (by decide +kernel) [2, 3, 307] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_307, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 7368 [2, 3, 307] [3, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_307
private lemma pr_8219 : Nat.Prime 8219 := by
  refine prime_of_lucas 8219 2 (by decide) (by decide +kernel) [2, 7, 587] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_587, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 8218 [2, 7, 587] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_7
    · exact pr_587
private lemma pr_8779 : Nat.Prime 8779 := by
  refine prime_of_lucas 8779 11 (by decide) (by decide +kernel) [2, 3, 7, 11, 19] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_11, by decide, by decide +kernel⟩
    · exact ⟨pr_19, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 8778 [2, 3, 7, 11, 19] [1, 1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_11
    · exact pr_19
private lemma pr_8893 : Nat.Prime 8893 := by
  refine prime_of_lucas 8893 5 (by decide) (by decide +kernel) [2, 3, 13, 19] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
    · exact ⟨pr_19, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 8892 [2, 3, 13, 19] [2, 2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_13
    · exact pr_19
private lemma pr_9949 : Nat.Prime 9949 := by
  refine prime_of_lucas 9949 2 (by decide) (by decide +kernel) [2, 3, 829] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_829, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 9948 [2, 3, 829] [2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_829
private lemma pr_10597 : Nat.Prime 10597 := by
  refine prime_of_lucas 10597 5 (by decide) (by decide +kernel) [2, 3, 883] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_883, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 10596 [2, 3, 883] [2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_883
private lemma pr_10937 : Nat.Prime 10937 := by
  refine prime_of_lucas 10937 3 (by decide) (by decide +kernel) [2, 1367] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_1367, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 10936 [2, 1367] [3, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_1367
private lemma pr_13171 : Nat.Prime 13171 := by
  refine prime_of_lucas 13171 11 (by decide) (by decide +kernel) [2, 3, 5, 439] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_439, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 13170 [2, 3, 5, 439] [1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_439
private lemma pr_14929 : Nat.Prime 14929 := by
  refine prime_of_lucas 14929 7 (by decide) (by decide +kernel) [2, 3, 311] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_311, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 14928 [2, 3, 311] [4, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_311
private lemma pr_19759 : Nat.Prime 19759 := by
  refine prime_of_lucas 19759 3 (by decide) (by decide +kernel) [2, 3, 37, 89] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_37, by decide, by decide +kernel⟩
    · exact ⟨pr_89, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 19758 [2, 3, 37, 89] [1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_37
    · exact pr_89
private lemma pr_22613 : Nat.Prime 22613 := by
  refine prime_of_lucas 22613 2 (by decide) (by decide +kernel) [2, 5653] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5653, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 22612 [2, 5653] [2, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_5653
private lemma pr_23911 : Nat.Prime 23911 := by
  refine prime_of_lucas 23911 6 (by decide) (by decide +kernel) [2, 3, 5, 797] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_797, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 23910 [2, 3, 5, 797] [1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_797
private lemma pr_25981 : Nat.Prime 25981 := by
  refine prime_of_lucas 25981 11 (by decide) (by decide +kernel) [2, 3, 5, 433] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_433, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 25980 [2, 3, 5, 433] [2, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_433
private lemma pr_28603 : Nat.Prime 28603 := by
  refine prime_of_lucas 28603 2 (by decide) (by decide +kernel) [2, 3, 7, 227] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_227, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 28602 [2, 3, 7, 227] [1, 2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_227
private lemma pr_29017 : Nat.Prime 29017 := by
  refine prime_of_lucas 29017 5 (by decide) (by decide +kernel) [2, 3, 13, 31] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
    · exact ⟨pr_31, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 29016 [2, 3, 13, 31] [3, 2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_13
    · exact pr_31
private lemma pr_32797 : Nat.Prime 32797 := by
  refine prime_of_lucas 32797 2 (by decide) (by decide +kernel) [2, 3, 911] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_911, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 32796 [2, 3, 911] [2, 2, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_911
private lemma pr_35407 : Nat.Prime 35407 := by
  refine prime_of_lucas 35407 6 (by decide) (by decide +kernel) [2, 3, 7, 281] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_281, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 35406 [2, 3, 7, 281] [1, 2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_281
private lemma pr_37189 : Nat.Prime 37189 := by
  refine prime_of_lucas 37189 2 (by decide) (by decide +kernel) [2, 3, 1033] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_1033, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 37188 [2, 3, 1033] [2, 2, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_1033
private lemma pr_43691 : Nat.Prime 43691 := by
  refine prime_of_lucas 43691 6 (by decide) (by decide +kernel) [2, 5, 17, 257] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_17, by decide, by decide +kernel⟩
    · exact ⟨pr_257, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 43690 [2, 5, 17, 257] [1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_17
    · exact pr_257
private lemma pr_44909 : Nat.Prime 44909 := by
  refine prime_of_lucas 44909 2 (by decide) (by decide +kernel) [2, 103, 109] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_103, by decide, by decide +kernel⟩
    · exact ⟨pr_109, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 44908 [2, 103, 109] [2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_103
    · exact pr_109
private lemma pr_46549 : Nat.Prime 46549 := by
  refine prime_of_lucas 46549 2 (by decide) (by decide +kernel) [2, 3, 431] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_431, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 46548 [2, 3, 431] [2, 3, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_431
private lemma pr_46633 : Nat.Prime 46633 := by
  refine prime_of_lucas 46633 5 (by decide) (by decide +kernel) [2, 3, 29, 67] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_29, by decide, by decide +kernel⟩
    · exact ⟨pr_67, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 46632 [2, 3, 29, 67] [3, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_29
    · exact pr_67
private lemma pr_49031 : Nat.Prime 49031 := by
  refine prime_of_lucas 49031 13 (by decide) (by decide +kernel) [2, 5, 4903] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_4903, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 49030 [2, 5, 4903] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_4903
private lemma pr_54577 : Nat.Prime 54577 := by
  refine prime_of_lucas 54577 5 (by decide) (by decide +kernel) [2, 3, 379] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_379, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 54576 [2, 3, 379] [4, 2, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_379
private lemma pr_54631 : Nat.Prime 54631 := by
  refine prime_of_lucas 54631 6 (by decide) (by decide +kernel) [2, 3, 5, 607] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_607, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 54630 [2, 3, 5, 607] [1, 2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_607
private lemma pr_58771 : Nat.Prime 58771 := by
  refine prime_of_lucas 58771 11 (by decide) (by decide +kernel) [2, 3, 5, 653] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_653, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 58770 [2, 3, 5, 653] [1, 2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_653
private lemma pr_59113 : Nat.Prime 59113 := by
  refine prime_of_lucas 59113 7 (by decide) (by decide +kernel) [2, 3, 821] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_821, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 59112 [2, 3, 821] [3, 2, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_821
private lemma pr_61333 : Nat.Prime 61333 := by
  refine prime_of_lucas 61333 2 (by decide) (by decide +kernel) [2, 3, 19, 269] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_19, by decide, by decide +kernel⟩
    · exact ⟨pr_269, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 61332 [2, 3, 19, 269] [2, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_19
    · exact pr_269
private lemma pr_65537 : Nat.Prime 65537 := by
  refine prime_of_lucas 65537 3 (by decide) (by decide +kernel) [2] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; exact ⟨pr_2, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 65536 [2] [16] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; exact pr_2
private lemma pr_77479 : Nat.Prime 77479 := by
  refine prime_of_lucas 77479 6 (by decide) (by decide +kernel) [2, 3, 37, 349] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_37, by decide, by decide +kernel⟩
    · exact ⟨pr_349, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 77478 [2, 3, 37, 349] [1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_37
    · exact pr_349
private lemma pr_82189 : Nat.Prime 82189 := by
  refine prime_of_lucas 82189 10 (by decide) (by decide +kernel) [2, 3, 761] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_761, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 82188 [2, 3, 761] [2, 3, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_761
private lemma pr_93097 : Nat.Prime 93097 := by
  refine prime_of_lucas 93097 10 (by decide) (by decide +kernel) [2, 3, 431] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_431, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 93096 [2, 3, 431] [3, 3, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_431
private lemma pr_101917 : Nat.Prime 101917 := by
  refine prime_of_lucas 101917 5 (by decide) (by decide +kernel) [2, 3, 19, 149] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_19, by decide, by decide +kernel⟩
    · exact ⟨pr_149, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 101916 [2, 3, 19, 149] [2, 2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_19
    · exact pr_149
private lemma pr_109279 : Nat.Prime 109279 := by
  refine prime_of_lucas 109279 11 (by decide) (by decide +kernel) [2, 3, 13, 467] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
    · exact ⟨pr_467, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 109278 [2, 3, 13, 467] [1, 2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_13
    · exact pr_467
private lemma pr_121579 : Nat.Prime 121579 := by
  refine prime_of_lucas 121579 10 (by decide) (by decide +kernel) [2, 3, 23, 881] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_23, by decide, by decide +kernel⟩
    · exact ⟨pr_881, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 121578 [2, 3, 23, 881] [1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_23
    · exact pr_881
private lemma pr_127819 : Nat.Prime 127819 := by
  refine prime_of_lucas 127819 2 (by decide) (by decide +kernel) [2, 3, 263] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_263, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 127818 [2, 3, 263] [1, 5, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_263
private lemma pr_133447 : Nat.Prime 133447 := by
  refine prime_of_lucas 133447 13 (by decide) (by decide +kernel) [2, 3, 23, 967] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_23, by decide, by decide +kernel⟩
    · exact ⟨pr_967, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 133446 [2, 3, 23, 967] [1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_23
    · exact pr_967
private lemma pr_147517 : Nat.Prime 147517 := by
  refine prime_of_lucas 147517 2 (by decide) (by decide +kernel) [2, 3, 19, 647] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_19, by decide, by decide +kernel⟩
    · exact ⟨pr_647, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 147516 [2, 3, 19, 647] [2, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_19
    · exact pr_647
private lemma pr_158071 : Nat.Prime 158071 := by
  refine prime_of_lucas 158071 6 (by decide) (by decide +kernel) [2, 3, 5, 11, 479] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_11, by decide, by decide +kernel⟩
    · exact ⟨pr_479, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 158070 [2, 3, 5, 11, 479] [1, 1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_11
    · exact pr_479
private lemma pr_170647 : Nat.Prime 170647 := by
  refine prime_of_lucas 170647 6 (by decide) (by decide +kernel) [2, 3, 7, 17, 239] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_17, by decide, by decide +kernel⟩
    · exact ⟨pr_239, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 170646 [2, 3, 7, 17, 239] [1, 1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_17
    · exact pr_239
private lemma pr_174763 : Nat.Prime 174763 := by
  refine prime_of_lucas 174763 17 (by decide) (by decide +kernel) [2, 3, 7, 19, 73] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_19, by decide, by decide +kernel⟩
    · exact ⟨pr_73, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 174762 [2, 3, 7, 19, 73] [1, 2, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_19
    · exact pr_73
private lemma pr_174991 : Nat.Prime 174991 := by
  refine prime_of_lucas 174991 11 (by decide) (by decide +kernel) [2, 3, 5, 19, 307] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_19, by decide, by decide +kernel⟩
    · exact ⟨pr_307, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 174990 [2, 3, 5, 19, 307] [1, 1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_19
    · exact pr_307
private lemma pr_223133 : Nat.Prime 223133 := by
  refine prime_of_lucas 223133 2 (by decide) (by decide +kernel) [2, 7, 13, 613] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
    · exact ⟨pr_613, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 223132 [2, 7, 13, 613] [2, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_7
    · exact pr_13
    · exact pr_613
private lemma pr_226129 : Nat.Prime 226129 := by
  refine prime_of_lucas 226129 17 (by decide) (by decide +kernel) [2, 3, 7, 673] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_673, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 226128 [2, 3, 7, 673] [4, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_673
private lemma pr_255637 : Nat.Prime 255637 := by
  refine prime_of_lucas 255637 2 (by decide) (by decide +kernel) [2, 3, 263] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_263, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 255636 [2, 3, 263] [2, 5, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_263
private lemma pr_281971 : Nat.Prime 281971 := by
  refine prime_of_lucas 281971 2 (by decide) (by decide +kernel) [2, 3, 5, 13, 241] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
    · exact ⟨pr_241, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 281970 [2, 3, 5, 13, 241] [1, 2, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_13
    · exact pr_241
private lemma pr_295033 : Nat.Prime 295033 := by
  refine prime_of_lucas 295033 10 (by decide) (by decide +kernel) [2, 3, 19, 647] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_19, by decide, by decide +kernel⟩
    · exact ⟨pr_647, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 295032 [2, 3, 19, 647] [3, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_19
    · exact pr_647
private lemma pr_305803 : Nat.Prime 305803 := by
  refine prime_of_lucas 305803 7 (by decide) (by decide +kernel) [2, 3, 7, 809] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_809, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 305802 [2, 3, 7, 809] [1, 3, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_809
private lemma pr_318793 : Nat.Prime 318793 := by
  refine prime_of_lucas 318793 7 (by decide) (by decide +kernel) [2, 3, 37, 359] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_37, by decide, by decide +kernel⟩
    · exact ⟨pr_359, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 318792 [2, 3, 37, 359] [3, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_37
    · exact pr_359
private lemma pr_336113 : Nat.Prime 336113 := by
  refine prime_of_lucas 336113 3 (by decide) (by decide +kernel) [2, 7, 3001] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_3001, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 336112 [2, 7, 3001] [4, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_7
    · exact pr_3001
private lemma pr_357739 : Nat.Prime 357739 := by
  refine prime_of_lucas 357739 2 (by decide) (by decide +kernel) [2, 3, 109, 547] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_109, by decide, by decide +kernel⟩
    · exact ⟨pr_547, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 357738 [2, 3, 109, 547] [1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_109
    · exact pr_547
private lemma pr_362377 : Nat.Prime 362377 := by
  refine prime_of_lucas 362377 5 (by decide) (by decide +kernel) [2, 3, 7, 719] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_719, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 362376 [2, 3, 7, 719] [3, 2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_719
private lemma pr_373063 : Nat.Prime 373063 := by
  refine prime_of_lucas 373063 5 (by decide) (by decide +kernel) [2, 3, 97, 641] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_97, by decide, by decide +kernel⟩
    · exact ⟨pr_641, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 373062 [2, 3, 97, 641] [1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_97
    · exact pr_641
private lemma pr_398581 : Nat.Prime 398581 := by
  refine prime_of_lucas 398581 2 (by decide) (by decide +kernel) [2, 3, 5, 7, 13, 73] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
    · exact ⟨pr_73, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 398580 [2, 3, 5, 7, 13, 73] [2, 1, 1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_7
    · exact pr_13
    · exact pr_73
private lemma pr_454579 : Nat.Prime 454579 := by
  refine prime_of_lucas 454579 2 (by decide) (by decide +kernel) [2, 3, 239, 317] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_239, by decide, by decide +kernel⟩
    · exact ⟨pr_317, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 454578 [2, 3, 239, 317] [1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_239
    · exact pr_317
private lemma pr_490309 : Nat.Prime 490309 := by
  refine prime_of_lucas 490309 10 (by decide) (by decide +kernel) [2, 3, 7, 13, 449] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
    · exact ⟨pr_449, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 490308 [2, 3, 7, 13, 449] [2, 1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_13
    · exact pr_449
private lemma pr_580339 : Nat.Prime 580339 := by
  refine prime_of_lucas 580339 2 (by decide) (by decide +kernel) [2, 3, 11, 977] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_11, by decide, by decide +kernel⟩
    · exact ⟨pr_977, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 580338 [2, 3, 11, 977] [1, 3, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_11
    · exact pr_977
private lemma pr_827581 : Nat.Prime 827581 := by
  refine prime_of_lucas 827581 2 (by decide) (by decide +kernel) [2, 3, 5, 13, 1061] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
    · exact ⟨pr_1061, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 827580 [2, 3, 5, 13, 1061] [2, 1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_13
    · exact pr_1061
private lemma pr_892531 : Nat.Prime 892531 := by
  refine prime_of_lucas 892531 2 (by decide) (by decide +kernel) [2, 3, 5, 47, 211] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_47, by decide, by decide +kernel⟩
    · exact ⟨pr_211, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 892530 [2, 3, 5, 47, 211] [1, 2, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_47
    · exact pr_211
private lemma pr_1003549 : Nat.Prime 1003549 := by
  refine prime_of_lucas 1003549 10 (by decide) (by decide +kernel) [2, 3, 7, 13, 919] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
    · exact ⟨pr_919, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1003548 [2, 3, 7, 13, 919] [2, 1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_13
    · exact pr_919
private lemma pr_1677199 : Nat.Prime 1677199 := by
  refine prime_of_lucas 1677199 3 (by decide) (by decide +kernel) [2, 3, 443, 631] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_443, by decide, by decide +kernel⟩
    · exact ⟨pr_631, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1677198 [2, 3, 443, 631] [1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_443
    · exact pr_631
private lemma pr_1942543 : Nat.Prime 1942543 := by
  refine prime_of_lucas 1942543 5 (by decide) (by decide +kernel) [2, 3, 7, 571] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_571, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1942542 [2, 3, 7, 571] [1, 5, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_571
private lemma pr_2230873 : Nat.Prime 2230873 := by
  refine prime_of_lucas 2230873 5 (by decide) (by decide +kernel) [2, 3, 7, 271] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_271, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 2230872 [2, 3, 7, 271] [3, 1, 3, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_271
private lemma pr_3354397 : Nat.Prime 3354397 := by
  refine prime_of_lucas 3354397 2 (by decide) (by decide +kernel) [2, 3, 443, 631] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_443, by decide, by decide +kernel⟩
    · exact ⟨pr_631, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 3354396 [2, 3, 443, 631] [2, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_443
    · exact pr_631
private lemma pr_3391669 : Nat.Prime 3391669 := by
  refine prime_of_lucas 3391669 2 (by decide) (by decide +kernel) [2, 3, 7, 43, 313] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_43, by decide, by decide +kernel⟩
    · exact ⟨pr_313, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 3391668 [2, 3, 7, 43, 313] [2, 2, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_43
    · exact pr_313
private lemma pr_5377807 : Nat.Prime 5377807 := by
  refine prime_of_lucas 5377807 13 (by decide) (by decide +kernel) [2, 3, 7, 41, 347] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_41, by decide, by decide +kernel⟩
    · exact ⟨pr_347, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 5377806 [2, 3, 7, 41, 347] [1, 3, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_41
    · exact pr_347
private lemma pr_6107623 : Nat.Prime 6107623 := by
  refine prime_of_lucas 6107623 5 (by decide) (by decide +kernel) [2, 3, 997, 1021] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_997, by decide, by decide +kernel⟩
    · exact ⟨pr_1021, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 6107622 [2, 3, 997, 1021] [1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_997
    · exact pr_1021

set_option maxHeartbeats 4000000 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H1 := by
  intro W hAdd hTwo hThree hPrime e a hOdd hOrd
  have w_dvd : ∀ b x y, x ≠ 0 → y ≠ 0 → x ∣ y → W b x ≤ W b y := by
    intro b x y hx hy hxy
    rcases hxy with ⟨k, rfl⟩
    have hk : k ≠ 0 := by intro hk0; subst hk0; simp at hy
    rw [hAdd b x k hx hk]; omega
  have w_self : ∀ b, b.Prime → 5 ≤ b → 1 ≤ W b b := by
    intro b hb hb5; rw [hPrime b b hb hb5]; simp
  have w_step : ∀ b p q, p.Prime → 5 ≤ p → q ∣ p + 1 → 1 ≤ W b q → 1 ≤ W b p := by
    intro b p q hp hp5 hqp hq
    have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hqp
    have hle := w_dvd b q (p + 1) hq0 (by omega) hqp
    rw [hPrime b p hp hp5]; omega
  have w_lift2 : ∀ b p q, p.Prime → 5 ≤ p → q ∣ p + 1 → 2 ≤ W b q → 2 ≤ W b p := by
    intro b p q hp hp5 hqp hq
    have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hqp
    have hle := w_dvd b q (p + 1) hq0 (by omega) hqp
    rw [hPrime b p hp hp5]; omega
  have w_sq_child : ∀ b p q, p.Prime → 5 ≤ p → q * q ∣ p + 1 → 1 ≤ W b q → 2 ≤ W b p := by
    intro b p q hp hp5 hqp hq
    have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hqp
    have hle := w_dvd b (q * q) (p + 1) (mul_ne_zero hq0 hq0) (by omega) hqp
    rw [hAdd b q q hq0 hq0] at hle
    rw [hPrime b p hp hp5]; omega
  have w_two_children : ∀ b p q1 q2, p.Prime → 5 ≤ p → q1 * q2 ∣ p + 1 →
      1 ≤ W b q1 → 1 ≤ W b q2 → 2 ≤ W b p := by
    intro b p q1 q2 hp hp5 hqp h1 h2
    have hq1 : q1 ≠ 0 := by intro h0; subst h0; simp at hqp
    have hq2 : q2 ≠ 0 := by intro h0; subst h0; simp at hqp
    have hle := w_dvd b (q1 * q2) (p + 1) (mul_ne_zero hq1 hq2) (by omega) hqp
    rw [hAdd b q1 q2 hq1 hq2] at hle
    rw [hPrime b p hp hp5]; omega
  have kill3_sq : ∀ d p, d ∣ e → p.Prime → 5 ≤ p → p * p ∣ 3 ^ d + 1 → False := by
    intro d p hd hp hp5 hpp
    have hdvd : p * p ∣ 3 ^ e + 1 := dvd_trans hpp (pow_add_one_dvd_of_odd_mul hOdd hd)
    have hp0 : p ≠ 0 := hp.ne_zero
    have hle := w_dvd p (p * p) (3 ^ e + 1) (mul_ne_zero hp0 hp0) (by positivity) hdvd
    rw [hAdd p p p hp0 hp0] at hle
    have hs := w_self p hp hp5
    have ho := hOrd p hp hp5
    omega
  have kill3_w2 : ∀ d p b, d ∣ e → b.Prime → 5 ≤ b → p ≠ 0 → p ∣ 3 ^ d + 1 → 2 ≤ W b p → False := by
    intro d p b hd hb hb5 hp0 hp h2
    have hdvd : p ∣ 3 ^ e + 1 := dvd_trans hp (pow_add_one_dvd_of_odd_mul hOdd hd)
    have hle := w_dvd b p (3 ^ e + 1) hp0 (by positivity) hdvd
    have ho := hOrd b hb hb5
    omega
  have kill3_pair : ∀ d p1 p2 b, d ∣ e → b.Prime → 5 ≤ b → p1.Prime → p2.Prime → p1 ≠ p2 →
      p1 ∣ 3 ^ d + 1 → p2 ∣ 3 ^ d + 1 → 1 ≤ W b p1 → 1 ≤ W b p2 → False := by
    intro d p1 p2 b hd hb hb5 hp1 hp2 hne hd1 hd2 h1 h2
    have hcop : Nat.Coprime p1 p2 := (Nat.coprime_primes hp1 hp2).mpr hne
    have hmul : p1 * p2 ∣ 3 ^ d + 1 := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
    have hdvd : p1 * p2 ∣ 3 ^ e + 1 := dvd_trans hmul (pow_add_one_dvd_of_odd_mul hOdd hd)
    have hle := w_dvd b (p1 * p2) (3 ^ e + 1) (mul_ne_zero hp1.ne_zero hp2.ne_zero) (by positivity) hdvd
    rw [hAdd b p1 p2 hp1.ne_zero hp2.ne_zero] at hle
    have ho := hOrd b hb hb5
    omega
  have kill_pair : ∀ d i p2 p3 b, d ∣ e → a % (2 * i) = i → b.Prime → 5 ≤ b →
      p2 ≠ 0 → p3 ≠ 0 → p2 ∣ 2 ^ i + 1 → p3 ∣ 3 ^ d + 1 → 1 ≤ W b p2 → 1 ≤ W b p3 → False := by
    intro d i p2 p3 b hd hi hb hb5 hp20 hp30 hd2 hd3 h2 h3
    have h2e := w_dvd b p2 (2 ^ a + 1) hp20 (by positivity) (dvd_trans hd2 (pow_add_one_dvd_of_mod hi))
    have h3e := w_dvd b p3 (3 ^ e + 1) hp30 (by positivity) (dvd_trans hd3 (pow_add_one_dvd_of_odd_mul hOdd hd))
    have ho := hOrd b hb hb5
    omega
  constructor
  · intro d hd hdvd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact kill3_w2 209 8779 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 5 8779 5 439 pr_8779 (by decide) (by decide) (w_self 5 pr_5 (by decide)) (w_step 5 439 5 pr_439 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill3_w2 211 892531 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_lift2 5 892531 223133 pr_892531 (by decide) (by decide) (w_lift2 5 223133 37189 pr_223133 (by decide) (by decide) (w_two_children 5 37189 5 3719 pr_37189 (by decide) (by decide) (w_self 5 pr_5 (by decide)) (w_step 5 3719 5 pr_3719 (by decide) (by decide) (w_self 5 pr_5 (by decide))))))
    · exact kill3_w2 227 28603 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_lift2 5 28603 7151 pr_28603 (by decide) (by decide) (w_lift2 5 7151 149 pr_7151 (by decide) (by decide) (w_sq_child 5 149 5 pr_149 (by decide) (by decide) (w_self 5 pr_5 (by decide)))))
    · exact kill3_w2 233 1399 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_sq_child 5 1399 5 pr_1399 (by decide) (by decide) (w_self 5 pr_5 (by decide)))
    · exact kill3_w2 241 281971 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 5 281971 157 449 pr_281971 (by decide) (by decide) (w_step 5 157 79 pr_157 (by decide) (by decide) (w_step 5 79 5 pr_79 (by decide) (by decide) (w_self 5 pr_5 (by decide)))) (w_step 5 449 5 pr_449 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill3_pair 247 8893 101917 5 hdvd pr_5 (by decide) pr_8893 pr_101917 (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 5 8893 4447 pr_8893 (by decide) (by decide) (w_step 5 4447 139 pr_4447 (by decide) (by decide) (w_step 5 139 5 pr_139 (by decide) (by decide) (w_self 5 pr_5 (by decide))))) (w_step 5 101917 389 pr_101917 (by decide) (by decide) (w_step 5 389 5 pr_389 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill3_w2 257 1543 7 hdvd pr_7 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_lift2 7 1543 193 pr_1543 (by decide) (by decide) (w_lift2 7 193 97 pr_193 (by decide) (by decide) (w_sq_child 7 97 7 pr_97 (by decide) (by decide) (w_self 7 pr_7 (by decide)))))
    · exact kill3_w2 263 255637 7 hdvd pr_7 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_lift2 7 255637 127819 pr_255637 (by decide) (by decide) (w_two_children 7 127819 7 83 pr_127819 (by decide) (by decide) (w_self 7 pr_7 (by decide)) (w_step 7 83 7 pr_83 (by decide) (by decide) (w_self 7 pr_7 (by decide)))))
    · exact kill3_w2 269 61333 7 hdvd pr_7 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 7 61333 7 13 pr_61333 (by decide) (by decide) (w_self 7 pr_7 (by decide)) (w_step 7 13 7 pr_13 (by decide) (by decide) (w_self 7 pr_7 (by decide))))
    · exact kill3_pair 293 1759 3517 5 hdvd pr_5 (by decide) pr_1759 pr_3517 (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 5 1759 5 pr_1759 (by decide) (by decide) (w_self 5 pr_5 (by decide))) (w_step 5 3517 1759 pr_3517 (by decide) (by decide) (w_step 5 1759 5 pr_1759 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill3_pair 307 7369 174991 5 hdvd pr_5 (by decide) pr_7369 pr_174991 (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 5 7369 5 pr_7369 (by decide) (by decide) (w_self 5 pr_5 (by decide))) (w_step 5 174991 10937 pr_174991 (by decide) (by decide) (w_step 5 10937 1823 pr_10937 (by decide) (by decide) (w_step 5 1823 19 pr_1823 (by decide) (by decide) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide))))))
    · exact kill3_pair 311 1867 14929 7 hdvd pr_7 (by decide) pr_1867 pr_14929 (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 7 1867 467 pr_1867 (by decide) (by decide) (w_step 7 467 13 pr_467 (by decide) (by decide) (w_step 7 13 7 pr_13 (by decide) (by decide) (w_self 7 pr_7 (by decide))))) (w_step 7 14929 1493 pr_14929 (by decide) (by decide) (w_step 7 1493 83 pr_1493 (by decide) (by decide) (w_step 7 83 7 pr_83 (by decide) (by decide) (w_self 7 pr_7 (by decide)))))
    · exact kill3_pair 313 1879 3391669 5 hdvd pr_5 (by decide) pr_1879 pr_3391669 (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 5 1879 5 pr_1879 (by decide) (by decide) (w_self 5 pr_5 (by decide))) (w_step 5 3391669 5 pr_3391669 (by decide) (by decide) (w_self 5 pr_5 (by decide)))
    · exact kill3_w2 367 2203 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 5 2203 19 29 pr_2203 (by decide) (by decide) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide))) (w_step 5 29 5 pr_29 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill3_w2 379 54577 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 5 54577 29 941 pr_54577 (by decide) (by decide) (w_step 5 29 5 pr_29 (by decide) (by decide) (w_self 5 pr_5 (by decide))) (w_step 5 941 157 pr_941 (by decide) (by decide) (w_step 5 157 79 pr_157 (by decide) (by decide) (w_step 5 79 5 pr_79 (by decide) (by decide) (w_self 5 pr_5 (by decide))))))
    · exact kill3_w2 397 2383 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_lift2 5 2383 149 pr_2383 (by decide) (by decide) (w_sq_child 5 149 5 pr_149 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill3_w2 431 93097 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_lift2 5 93097 46549 pr_93097 (by decide) (by decide) (w_sq_child 5 46549 5 pr_46549 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill3_w2 433 25981 11 hdvd pr_11 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 11 25981 11 1181 pr_25981 (by decide) (by decide) (w_self 11 pr_11 (by decide)) (w_step 11 1181 197 pr_1181 (by decide) (by decide) (w_step 11 197 11 pr_197 (by decide) (by decide) (w_self 11 pr_11 (by decide)))))
    · exact kill3_w2 439 13171 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 5 13171 37 89 pr_13171 (by decide) (by decide) (w_step 5 37 19 pr_37 (by decide) (by decide) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide)))) (w_step 5 89 5 pr_89 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill3_w2 449 490309 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 5 490309 5 49031 pr_490309 (by decide) (by decide) (w_self 5 pr_5 (by decide)) (w_step 5 49031 227 pr_49031 (by decide) (by decide) (w_step 5 227 19 pr_227 (by decide) (by decide) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide))))))
    · exact kill3_w2 467 109279 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 5 109279 5 683 pr_109279 (by decide) (by decide) (w_self 5 pr_5 (by decide)) (w_step 5 683 19 pr_683 (by decide) (by decide) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide)))))
    · exact kill3_w2 479 158071 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_lift2 5 158071 19759 pr_158071 (by decide) (by decide) (w_two_children 5 19759 5 19 pr_19759 (by decide) (by decide) (w_self 5 pr_5 (by decide)) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide)))))
    · exact kill3_w2 503 3019 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 5 3019 5 151 pr_3019 (by decide) (by decide) (w_self 5 pr_5 (by decide)) (w_step 5 151 19 pr_151 (by decide) (by decide) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide)))))
    · exact kill3_w2 547 357739 17 hdvd pr_17 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_lift2 17 357739 577 pr_357739 (by decide) (by decide) (w_sq_child 17 577 17 pr_577 (by decide) (by decide) (w_self 17 pr_17 (by decide))))
    · exact kill3_w2 571 1942543 7 hdvd pr_7 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 7 1942543 167 727 pr_1942543 (by decide) (by decide) (w_step 7 167 7 pr_167 (by decide) (by decide) (w_self 7 pr_7 (by decide))) (w_step 7 727 7 pr_727 (by decide) (by decide) (w_self 7 pr_7 (by decide))))
    · exact kill3_pair 601 3607 7213 7 hdvd pr_7 (by decide) pr_3607 pr_7213 (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 7 3607 41 pr_3607 (by decide) (by decide) (w_step 7 41 7 pr_41 (by decide) (by decide) (w_self 7 pr_7 (by decide)))) (w_step 7 7213 3607 pr_7213 (by decide) (by decide) (w_step 7 3607 41 pr_3607 (by decide) (by decide) (w_step 7 41 7 pr_41 (by decide) (by decide) (w_self 7 pr_7 (by decide)))))
    · exact kill3_w2 607 54631 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_lift2 5 54631 6829 pr_54631 (by decide) (by decide) (w_two_children 5 6829 5 683 pr_6829 (by decide) (by decide) (w_self 5 pr_5 (by decide)) (w_step 5 683 19 pr_683 (by decide) (by decide) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide))))))
    · exact kill3_w2 631 3354397 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_lift2 5 3354397 1677199 pr_3354397 (by decide) (by decide) (w_sq_child 5 1677199 5 pr_1677199 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill3_w2 641 373063 7 hdvd pr_7 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_lift2 7 373063 46633 pr_373063 (by decide) (by decide) (w_two_children 7 46633 7 3331 pr_46633 (by decide) (by decide) (w_self 7 pr_7 (by decide)) (w_step 7 3331 7 pr_3331 (by decide) (by decide) (w_self 7 pr_7 (by decide)))))
    · exact kill3_w2 647 295033 7 hdvd pr_7 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_lift2 7 295033 147517 pr_295033 (by decide) (by decide) (w_two_children 7 147517 7 41 pr_147517 (by decide) (by decide) (w_self 7 pr_7 (by decide)) (w_step 7 41 7 pr_41 (by decide) (by decide) (w_self 7 pr_7 (by decide)))))
    · exact kill3_w2 653 58771 7 hdvd pr_7 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 7 58771 7 2099 pr_58771 (by decide) (by decide) (w_self 7 pr_7 (by decide)) (w_step 7 2099 7 pr_2099 (by decide) (by decide) (w_self 7 pr_7 (by decide))))
    · exact kill3_w2 673 226129 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 5 226129 5 22613 pr_226129 (by decide) (by decide) (w_self 5 pr_5 (by decide)) (w_step 5 22613 3769 pr_22613 (by decide) (by decide) (w_step 5 3769 5 pr_3769 (by decide) (by decide) (w_self 5 pr_5 (by decide)))))
    · exact kill3_w2 683 4099 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_sq_child 5 4099 5 pr_4099 (by decide) (by decide) (w_self 5 pr_5 (by decide)))
    · exact kill3_w2 687 2749 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_sq_child 5 2749 5 pr_2749 (by decide) (by decide) (w_self 5 pr_5 (by decide)))
    · exact kill3_pair 717 7 170647 7 hdvd pr_7 (by decide) pr_7 pr_170647 (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_self 7 pr_7 (by decide)) (w_step 7 170647 83 pr_170647 (by decide) (by decide) (w_step 7 83 7 pr_83 (by decide) (by decide) (w_self 7 pr_7 (by decide))))
    · exact kill3_w2 719 362377 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 5 362377 37 59 pr_362377 (by decide) (by decide) (w_step 5 37 19 pr_37 (by decide) (by decide) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide)))) (w_step 5 59 5 pr_59 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill3_w2 761 82189 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 5 82189 5 8219 pr_82189 (by decide) (by decide) (w_self 5 pr_5 (by decide)) (w_step 5 8219 5 pr_8219 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill3_w2 797 23911 7 hdvd pr_7 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_sq_child 7 23911 7 pr_23911 (by decide) (by decide) (w_self 7 pr_7 (by decide)))
    · exact kill3_w2 809 305803 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 5 305803 89 859 pr_305803 (by decide) (by decide) (w_step 5 89 5 pr_89 (by decide) (by decide) (w_self 5 pr_5 (by decide))) (w_step 5 859 5 pr_859 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill3_w2 813 2230873 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 5 2230873 89 151 pr_2230873 (by decide) (by decide) (w_step 5 89 5 pr_89 (by decide) (by decide) (w_self 5 pr_5 (by decide))) (w_step 5 151 19 pr_151 (by decide) (by decide) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide)))))
    · exact kill3_w2 829 9949 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_sq_child 5 9949 5 pr_9949 (by decide) (by decide) (w_self 5 pr_5 (by decide)))
    · exact kill3_pair 831 7 1663 7 hdvd pr_7 (by decide) pr_7 pr_1663 (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_self 7 pr_7 (by decide)) (w_step 7 1663 13 pr_1663 (by decide) (by decide) (w_step 7 13 7 pr_13 (by decide) (by decide) (w_self 7 pr_7 (by decide))))
    · exact kill3_pair 843 7 35407 7 hdvd pr_7 (by decide) pr_7 pr_35407 (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_self 7 pr_7 (by decide)) (w_step 7 35407 2213 pr_35407 (by decide) (by decide) (w_step 7 2213 41 pr_2213 (by decide) (by decide) (w_step 7 41 7 pr_41 (by decide) (by decide) (w_self 7 pr_7 (by decide)))))
    · exact kill3_w2 849 1699 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_sq_child 5 1699 5 pr_1699 (by decide) (by decide) (w_self 5 pr_5 (by decide)))
    · exact kill3_w2 863 5179 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 5 5179 5 37 pr_5179 (by decide) (by decide) (w_self 5 pr_5 (by decide)) (w_step 5 37 19 pr_37 (by decide) (by decide) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide)))))
    · exact kill3_w2 881 121579 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 5 121579 5 6079 pr_121579 (by decide) (by decide) (w_self 5 pr_5 (by decide)) (w_step 5 6079 5 pr_6079 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill3_w2 883 10597 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_lift2 5 10597 757 pr_10597 (by decide) (by decide) (w_lift2 5 757 379 pr_757 (by decide) (by decide) (w_two_children 5 379 5 19 pr_379 (by decide) (by decide) (w_self 5 pr_5 (by decide)) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide))))))
    · exact kill3_w2 887 5323 11 hdvd pr_11 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_sq_child 11 5323 11 pr_5323 (by decide) (by decide) (w_self 11 pr_11 (by decide)))
    · exact kill3_w2 911 32797 23 hdvd pr_23 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_sq_child 23 32797 23 pr_32797 (by decide) (by decide) (w_self 23 pr_23 (by decide)))
    · exact kill3_w2 919 1003549 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_sq_child 5 1003549 5 pr_1003549 (by decide) (by decide) (w_self 5 pr_5 (by decide)))
    · exact kill3_w2 937 5623 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 5 5623 19 37 pr_5623 (by decide) (by decide) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide))) (w_step 5 37 19 pr_37 (by decide) (by decide) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide)))))
    · exact kill3_pair 951 7 454579 7 hdvd pr_7 (by decide) pr_7 pr_454579 (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_self 7 pr_7 (by decide)) (w_step 7 454579 7 pr_454579 (by decide) (by decide) (w_self 7 pr_7 (by decide)))
    · exact kill3_w2 967 133447 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_lift2 5 133447 2383 pr_133447 (by decide) (by decide) (w_lift2 5 2383 149 pr_2383 (by decide) (by decide) (w_sq_child 5 149 5 pr_149 (by decide) (by decide) (w_self 5 pr_5 (by decide)))))
    · exact kill3_w2 977 580339 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 5 580339 5 29017 pr_580339 (by decide) (by decide) (w_self 5 pr_5 (by decide)) (w_step 5 29017 1319 pr_29017 (by decide) (by decide) (w_step 5 1319 5 pr_1319 (by decide) (by decide) (w_self 5 pr_5 (by decide)))))
    · exact kill3_pair 993 7 1987 7 hdvd pr_7 (by decide) pr_7 pr_1987 (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_self 7 pr_7 (by decide)) (w_step 7 1987 7 pr_1987 (by decide) (by decide) (w_self 7 pr_7 (by decide)))
    · exact kill3_w2 997 6107623 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_lift2 5 6107623 44909 pr_6107623 (by decide) (by decide) (w_two_children 5 44909 5 499 pr_44909 (by decide) (by decide) (w_self 5 pr_5 (by decide)) (w_step 5 499 5 pr_499 (by decide) (by decide) (w_self 5 pr_5 (by decide)))))
    · exact kill3_pair 1011 7 6067 7 hdvd pr_7 (by decide) pr_7 pr_6067 (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_self 7 pr_7 (by decide)) (w_step 7 6067 41 pr_6067 (by decide) (by decide) (w_step 7 41 7 pr_41 (by decide) (by decide) (w_self 7 pr_7 (by decide))))
    · exact kill3_w2 1013 6079 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 5 6079 5 19 pr_6079 (by decide) (by decide) (w_self 5 pr_5 (by decide)) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill3_pair 1041 6247 5377807 11 hdvd pr_11 (by decide) pr_6247 pr_5377807 (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 11 6247 11 pr_6247 (by decide) (by decide) (w_self 11 pr_11 (by decide))) (w_step 11 5377807 336113 pr_5377807 (by decide) (by decide) (w_step 11 336113 263 pr_336113 (by decide) (by decide) (w_step 11 263 11 pr_263 (by decide) (by decide) (w_self 11 pr_11 (by decide)))))
    · exact kill3_w2 1047 77479 5 hdvd pr_5 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 5 77479 5 149 pr_77479 (by decide) (by decide) (w_self 5 pr_5 (by decide)) (w_step 5 149 5 pr_149 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill3_w2 1061 827581 7 hdvd pr_7 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_two_children 7 827581 7 59113 pr_827581 (by decide) (by decide) (w_self 7 pr_7 (by decide)) (w_step 7 59113 2687 pr_59113 (by decide) (by decide) (w_step 7 2687 7 pr_2687 (by decide) (by decide) (w_self 7 pr_7 (by decide)))))
    · exact kill3_w2 1077 318793 7 hdvd pr_7 (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_sq_child 7 318793 7 pr_318793 (by decide) (by decide) (w_self 7 pr_7 (by decide)))
  · intro d i hdi hdvd hmod
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hdi
    rcases hdi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact kill_pair 3 17 43691 7 7 hdvd hmod pr_7 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 7 43691 331 pr_43691 (by decide) (by decide) (w_step 7 331 83 pr_331 (by decide) (by decide) (w_step 7 83 7 pr_83 (by decide) (by decide) (w_self 7 pr_7 (by decide))))) (w_self 7 pr_7 (by decide))
    · exact kill_pair 3 19 174763 7 7 hdvd hmod pr_7 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 7 174763 43691 pr_174763 (by decide) (by decide) (w_step 7 43691 331 pr_43691 (by decide) (by decide) (w_step 7 331 83 pr_331 (by decide) (by decide) (w_step 7 83 7 pr_83 (by decide) (by decide) (w_self 7 pr_7 (by decide)))))) (w_self 7 pr_7 (by decide))
    · exact kill_pair 11 15 331 661 7 hdvd hmod pr_7 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 7 331 83 pr_331 (by decide) (by decide) (w_step 7 83 7 pr_83 (by decide) (by decide) (w_self 7 pr_7 (by decide)))) (w_step 7 661 331 pr_661 (by decide) (by decide) (w_step 7 331 83 pr_331 (by decide) (by decide) (w_step 7 83 7 pr_83 (by decide) (by decide) (w_self 7 pr_7 (by decide)))))
    · exact kill_pair 11 16 65537 661 7 hdvd hmod pr_7 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 7 65537 331 pr_65537 (by decide) (by decide) (w_step 7 331 83 pr_331 (by decide) (by decide) (w_step 7 83 7 pr_83 (by decide) (by decide) (w_self 7 pr_7 (by decide))))) (w_step 7 661 331 pr_661 (by decide) (by decide) (w_step 7 331 83 pr_331 (by decide) (by decide) (w_step 7 83 7 pr_83 (by decide) (by decide) (w_self 7 pr_7 (by decide)))))
    · exact kill_pair 11 17 43691 661 7 hdvd hmod pr_7 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 7 43691 331 pr_43691 (by decide) (by decide) (w_step 7 331 83 pr_331 (by decide) (by decide) (w_step 7 83 7 pr_83 (by decide) (by decide) (w_self 7 pr_7 (by decide))))) (w_step 7 661 331 pr_661 (by decide) (by decide) (w_step 7 331 83 pr_331 (by decide) (by decide) (w_step 7 83 7 pr_83 (by decide) (by decide) (w_self 7 pr_7 (by decide)))))
    · exact kill_pair 11 19 174763 661 7 hdvd hmod pr_7 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 7 174763 43691 pr_174763 (by decide) (by decide) (w_step 7 43691 331 pr_43691 (by decide) (by decide) (w_step 7 331 83 pr_331 (by decide) (by decide) (w_step 7 83 7 pr_83 (by decide) (by decide) (w_self 7 pr_7 (by decide)))))) (w_step 7 661 331 pr_661 (by decide) (by decide) (w_step 7 331 83 pr_331 (by decide) (by decide) (w_step 7 83 7 pr_83 (by decide) (by decide) (w_self 7 pr_7 (by decide)))))
    · exact kill_pair 11 21 5419 67 17 hdvd hmod pr_17 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 17 5419 271 pr_5419 (by decide) (by decide) (w_step 17 271 17 pr_271 (by decide) (by decide) (w_self 17 pr_17 (by decide)))) (w_step 17 67 17 pr_67 (by decide) (by decide) (w_self 17 pr_17 (by decide)))
    · exact kill_pair 13 2 5 398581 5 hdvd hmod pr_5 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_self 5 pr_5 (by decide)) (w_step 5 398581 19 pr_398581 (by decide) (by decide) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill_pair 13 4 17 398581 17 hdvd hmod pr_17 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_self 17 pr_17 (by decide)) (w_step 17 398581 17 pr_398581 (by decide) (by decide) (w_self 17 pr_17 (by decide)))
    · exact kill_pair 13 9 19 398581 5 hdvd hmod pr_5 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide))) (w_step 5 398581 19 pr_398581 (by decide) (by decide) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill_pair 13 11 683 398581 5 hdvd hmod pr_5 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 5 683 19 pr_683 (by decide) (by decide) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide)))) (w_step 5 398581 19 pr_398581 (by decide) (by decide) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill_pair 13 13 2731 398581 5 hdvd hmod pr_5 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 5 2731 683 pr_2731 (by decide) (by decide) (w_step 5 683 19 pr_683 (by decide) (by decide) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide))))) (w_step 5 398581 19 pr_398581 (by decide) (by decide) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill_pair 13 15 331 398581 7 hdvd hmod pr_7 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 7 331 83 pr_331 (by decide) (by decide) (w_step 7 83 7 pr_83 (by decide) (by decide) (w_self 7 pr_7 (by decide)))) (w_step 7 398581 617 pr_398581 (by decide) (by decide) (w_step 7 617 103 pr_617 (by decide) (by decide) (w_step 7 103 13 pr_103 (by decide) (by decide) (w_step 7 13 7 pr_13 (by decide) (by decide) (w_self 7 pr_7 (by decide))))))
    · exact kill_pair 13 16 65537 398581 7 hdvd hmod pr_7 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 7 65537 331 pr_65537 (by decide) (by decide) (w_step 7 331 83 pr_331 (by decide) (by decide) (w_step 7 83 7 pr_83 (by decide) (by decide) (w_self 7 pr_7 (by decide))))) (w_step 7 398581 617 pr_398581 (by decide) (by decide) (w_step 7 617 103 pr_617 (by decide) (by decide) (w_step 7 103 13 pr_103 (by decide) (by decide) (w_step 7 13 7 pr_13 (by decide) (by decide) (w_self 7 pr_7 (by decide))))))
    · exact kill_pair 13 17 43691 398581 7 hdvd hmod pr_7 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 7 43691 331 pr_43691 (by decide) (by decide) (w_step 7 331 83 pr_331 (by decide) (by decide) (w_step 7 83 7 pr_83 (by decide) (by decide) (w_self 7 pr_7 (by decide))))) (w_step 7 398581 617 pr_398581 (by decide) (by decide) (w_step 7 617 103 pr_617 (by decide) (by decide) (w_step 7 103 13 pr_103 (by decide) (by decide) (w_step 7 13 7 pr_13 (by decide) (by decide) (w_self 7 pr_7 (by decide))))))
    · exact kill_pair 13 19 174763 398581 7 hdvd hmod pr_7 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 7 174763 43691 pr_174763 (by decide) (by decide) (w_step 7 43691 331 pr_43691 (by decide) (by decide) (w_step 7 331 83 pr_331 (by decide) (by decide) (w_step 7 83 7 pr_83 (by decide) (by decide) (w_self 7 pr_7 (by decide)))))) (w_step 7 398581 617 pr_398581 (by decide) (by decide) (w_step 7 617 103 pr_617 (by decide) (by decide) (w_step 7 103 13 pr_103 (by decide) (by decide) (w_step 7 13 7 pr_13 (by decide) (by decide) (w_self 7 pr_7 (by decide))))))
    · exact kill_pair 13 21 5419 398581 5 hdvd hmod pr_5 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 5 5419 5 pr_5419 (by decide) (by decide) (w_self 5 pr_5 (by decide))) (w_step 5 398581 19 pr_398581 (by decide) (by decide) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill_pair 19 2 5 101917 5 hdvd hmod pr_5 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_self 5 pr_5 (by decide)) (w_step 5 101917 389 pr_101917 (by decide) (by decide) (w_step 5 389 5 pr_389 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill_pair 19 5 11 101917 11 hdvd hmod pr_11 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_self 11 pr_11 (by decide)) (w_step 11 101917 131 pr_101917 (by decide) (by decide) (w_step 11 131 11 pr_131 (by decide) (by decide) (w_self 11 pr_11 (by decide))))
    · exact kill_pair 19 7 43 101917 11 hdvd hmod pr_11 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 11 43 11 pr_43 (by decide) (by decide) (w_self 11 pr_11 (by decide))) (w_step 11 101917 131 pr_101917 (by decide) (by decide) (w_step 11 131 11 pr_131 (by decide) (by decide) (w_self 11 pr_11 (by decide))))
    · exact kill_pair 19 8 257 101917 11 hdvd hmod pr_11 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 11 257 43 pr_257 (by decide) (by decide) (w_step 11 43 11 pr_43 (by decide) (by decide) (w_self 11 pr_11 (by decide)))) (w_step 11 101917 131 pr_101917 (by decide) (by decide) (w_step 11 131 11 pr_131 (by decide) (by decide) (w_self 11 pr_11 (by decide))))
    · exact kill_pair 19 9 19 101917 5 hdvd hmod pr_5 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide))) (w_step 5 101917 389 pr_101917 (by decide) (by decide) (w_step 5 389 5 pr_389 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill_pair 19 11 683 101917 5 hdvd hmod pr_5 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 5 683 19 pr_683 (by decide) (by decide) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide)))) (w_step 5 101917 389 pr_101917 (by decide) (by decide) (w_step 5 389 5 pr_389 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill_pair 19 13 2731 101917 5 hdvd hmod pr_5 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 5 2731 683 pr_2731 (by decide) (by decide) (w_step 5 683 19 pr_683 (by decide) (by decide) (w_step 5 19 5 pr_19 (by decide) (by decide) (w_self 5 pr_5 (by decide))))) (w_step 5 101917 389 pr_101917 (by decide) (by decide) (w_step 5 389 5 pr_389 (by decide) (by decide) (w_self 5 pr_5 (by decide))))
    · exact kill_pair 19 16 65537 101917 7 hdvd hmod pr_7 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 7 65537 331 pr_65537 (by decide) (by decide) (w_step 7 331 83 pr_331 (by decide) (by decide) (w_step 7 83 7 pr_83 (by decide) (by decide) (w_self 7 pr_7 (by decide))))) (w_step 7 101917 389 pr_101917 (by decide) (by decide) (w_step 7 389 13 pr_389 (by decide) (by decide) (w_step 7 13 7 pr_13 (by decide) (by decide) (w_self 7 pr_7 (by decide)))))
    · exact kill_pair 19 17 43691 101917 7 hdvd hmod pr_7 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 7 43691 331 pr_43691 (by decide) (by decide) (w_step 7 331 83 pr_331 (by decide) (by decide) (w_step 7 83 7 pr_83 (by decide) (by decide) (w_self 7 pr_7 (by decide))))) (w_step 7 101917 389 pr_101917 (by decide) (by decide) (w_step 7 389 13 pr_389 (by decide) (by decide) (w_step 7 13 7 pr_13 (by decide) (by decide) (w_self 7 pr_7 (by decide)))))
    · exact kill_pair 19 19 174763 101917 7 hdvd hmod pr_7 (by decide) (by decide) (by decide) (dvd_pow_add_one (by decide) (by decide +kernel)) (dvd_pow_add_one (by decide) (by decide +kernel)) (w_step 7 174763 43691 pr_174763 (by decide) (by decide) (w_step 7 43691 331 pr_43691 (by decide) (by decide) (w_step 7 331 83 pr_331 (by decide) (by decide) (w_step 7 83 7 pr_83 (by decide) (by decide) (w_self 7 pr_7 (by decide)))))) (w_step 7 101917 389 pr_101917 (by decide) (by decide) (w_step 7 389 13 pr_389 (by decide) (by decide) (w_step 7 13 7 pr_13 (by decide) (by decide) (w_self 7 pr_7 (by decide)))))
