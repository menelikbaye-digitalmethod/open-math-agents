import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2_H2_R1
import Mathlib

/-!
Author: Robert Leshner (rleshner), with AI assistance.
Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R2.H2.R1.H1 via explicit
root and successor certificates checked in the Lean kernel.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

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

private lemma dvd_one_add_pow {p b e : ℕ} (hp : 1 < p) (h : powMod b e p = p - 1) :
    p ∣ 1 + b ^ e := by
  rw [powMod_eq] at h
  have : (1 + b ^ e) % p = 0 := by
    rw [Nat.add_mod, h, Nat.mod_eq_of_lt hp, show 1 + (p - 1) = p by omega, Nat.mod_self]
  exact Nat.dvd_of_mod_eq_zero this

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
private lemma pr_41 : Nat.Prime 41 := by decide +kernel
private lemma pr_43 : Nat.Prime 43 := by decide +kernel
private lemma pr_47 : Nat.Prime 47 := by decide +kernel
private lemma pr_53 : Nat.Prime 53 := by decide +kernel
private lemma pr_59 : Nat.Prime 59 := by decide +kernel
private lemma pr_61 : Nat.Prime 61 := by decide +kernel
private lemma pr_67 : Nat.Prime 67 := by decide +kernel
private lemma pr_83 : Nat.Prime 83 := by decide +kernel
private lemma pr_89 : Nat.Prime 89 := by decide +kernel
private lemma pr_97 : Nat.Prime 97 := by decide +kernel
private lemma pr_101 : Nat.Prime 101 := by decide +kernel
private lemma pr_107 : Nat.Prime 107 := by decide +kernel
private lemma pr_113 : Nat.Prime 113 := by decide +kernel
private lemma pr_131 : Nat.Prime 131 := by decide +kernel
private lemma pr_149 : Nat.Prime 149 := by decide +kernel
private lemma pr_157 : Nat.Prime 157 := by decide +kernel
private lemma pr_163 : Nat.Prime 163 := by decide +kernel
private lemma pr_167 : Nat.Prime 167 := by decide +kernel
private lemma pr_173 : Nat.Prime 173 := by decide +kernel
private lemma pr_179 : Nat.Prime 179 := by decide +kernel
private lemma pr_181 : Nat.Prime 181 := by decide +kernel
private lemma pr_191 : Nat.Prime 191 := by decide +kernel
private lemma pr_193 : Nat.Prime 193 := by decide +kernel
private lemma pr_211 : Nat.Prime 211 := by decide +kernel
private lemma pr_223 : Nat.Prime 223 := by decide +kernel
private lemma pr_229 : Nat.Prime 229 := by decide +kernel
private lemma pr_233 : Nat.Prime 233 := by decide +kernel
private lemma pr_257 : Nat.Prime 257 := by decide +kernel
private lemma pr_311 : Nat.Prime 311 := by decide +kernel
private lemma pr_317 : Nat.Prime 317 := by decide +kernel
private lemma pr_331 : Nat.Prime 331 := by decide +kernel
private lemma pr_347 : Nat.Prime 347 := by decide +kernel
private lemma pr_353 : Nat.Prime 353 := by decide +kernel
private lemma pr_359 : Nat.Prime 359 := by decide +kernel
private lemma pr_373 : Nat.Prime 373 := by decide +kernel
private lemma pr_383 : Nat.Prime 383 := by decide +kernel
private lemma pr_389 : Nat.Prime 389 := by decide +kernel
private lemma pr_397 : Nat.Prime 397 := by decide +kernel
private lemma pr_409 : Nat.Prime 409 := by decide +kernel
private lemma pr_443 : Nat.Prime 443 := by decide +kernel
private lemma pr_449 : Nat.Prime 449 := by decide +kernel
private lemma pr_457 : Nat.Prime 457 := by decide +kernel
private lemma pr_463 : Nat.Prime 463 := by decide +kernel
private lemma pr_479 : Nat.Prime 479 := by decide +kernel
private lemma pr_487 : Nat.Prime 487 := by decide +kernel
private lemma pr_503 : Nat.Prime 503 := by decide +kernel
private lemma pr_523 : Nat.Prime 523 := by decide +kernel
private lemma pr_547 : Nat.Prime 547 := by decide +kernel
private lemma pr_563 : Nat.Prime 563 := by decide +kernel
private lemma pr_571 : Nat.Prime 571 := by decide +kernel
private lemma pr_587 : Nat.Prime 587 := by decide +kernel
private lemma pr_613 : Nat.Prime 613 := by decide +kernel
private lemma pr_659 : Nat.Prime 659 := by decide +kernel
private lemma pr_661 : Nat.Prime 661 := by decide +kernel
private lemma pr_673 : Nat.Prime 673 := by decide +kernel
private lemma pr_677 : Nat.Prime 677 := by decide +kernel
private lemma pr_701 : Nat.Prime 701 := by decide +kernel
private lemma pr_739 : Nat.Prime 739 := by decide +kernel
private lemma pr_751 : Nat.Prime 751 := by decide +kernel
private lemma pr_757 : Nat.Prime 757 := by decide +kernel
private lemma pr_769 : Nat.Prime 769 := by decide +kernel
private lemma pr_821 : Nat.Prime 821 := by decide +kernel
private lemma pr_827 : Nat.Prime 827 := by decide +kernel
private lemma pr_839 : Nat.Prime 839 := by decide +kernel
private lemma pr_853 : Nat.Prime 853 := by decide +kernel
private lemma pr_859 : Nat.Prime 859 := by decide +kernel
private lemma pr_863 : Nat.Prime 863 := by decide +kernel
private lemma pr_881 : Nat.Prime 881 := by decide +kernel
private lemma pr_907 : Nat.Prime 907 := by decide +kernel
private lemma pr_941 : Nat.Prime 941 := by decide +kernel
private lemma pr_953 : Nat.Prime 953 := by decide +kernel
private lemma pr_991 : Nat.Prime 991 := by decide +kernel
private lemma pr_1019 : Nat.Prime 1019 := by decide +kernel
private lemma pr_1091 : Nat.Prime 1091 := by decide +kernel
private lemma pr_1151 : Nat.Prime 1151 := by decide +kernel
private lemma pr_1163 : Nat.Prime 1163 := by decide +kernel
private lemma pr_1193 : Nat.Prime 1193 := by decide +kernel
private lemma pr_1321 : Nat.Prime 1321 := by decide +kernel
private lemma pr_1373 : Nat.Prime 1373 := by decide +kernel
private lemma pr_1483 : Nat.Prime 1483 := by decide +kernel
private lemma pr_1601 : Nat.Prime 1601 := by decide +kernel
private lemma pr_1669 : Nat.Prime 1669 := by decide +kernel
private lemma pr_1697 : Nat.Prime 1697 := by decide +kernel
private lemma pr_2647 : Nat.Prime 2647 := by
  refine prime_of_lucas 2647 3 (by decide) (by decide +kernel) [2, 3, 7] ?_ (prod_dvd_cov 2646 [2, 3, 7] [1, 3, 2] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
private lemma pr_2683 : Nat.Prime 2683 := by
  refine prime_of_lucas 2683 2 (by decide) (by decide +kernel) [2, 3, 149] ?_ (prod_dvd_cov 2682 [2, 3, 149] [1, 2, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_149, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_149
private lemma pr_2897 : Nat.Prime 2897 := by
  refine prime_of_lucas 2897 3 (by decide) (by decide +kernel) [2, 181] ?_ (prod_dvd_cov 2896 [2, 181] [4, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_181, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_181
private lemma pr_3389 : Nat.Prime 3389 := by
  refine prime_of_lucas 3389 3 (by decide) (by decide +kernel) [2, 7, 11] ?_ (prod_dvd_cov 3388 [2, 7, 11] [2, 1, 2] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_11, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_7
    · exact pr_11
private lemma pr_3413 : Nat.Prime 3413 := by
  refine prime_of_lucas 3413 2 (by decide) (by decide +kernel) [2, 853] ?_ (prod_dvd_cov 3412 [2, 853] [2, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_853, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_853
private lemma pr_3739 : Nat.Prime 3739 := by
  refine prime_of_lucas 3739 7 (by decide) (by decide +kernel) [2, 3, 7, 89] ?_ (prod_dvd_cov 3738 [2, 3, 7, 89] [1, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_89, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_89
private lemma pr_4129 : Nat.Prime 4129 := by
  refine prime_of_lucas 4129 13 (by decide) (by decide +kernel) [2, 3, 43] ?_ (prod_dvd_cov 4128 [2, 3, 43] [5, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_43, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_43
private lemma pr_4177 : Nat.Prime 4177 := by
  refine prime_of_lucas 4177 5 (by decide) (by decide +kernel) [2, 3, 29] ?_ (prod_dvd_cov 4176 [2, 3, 29] [4, 2, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_29, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_29
private lemma pr_4289 : Nat.Prime 4289 := by
  refine prime_of_lucas 4289 3 (by decide) (by decide +kernel) [2, 67] ?_ (prod_dvd_cov 4288 [2, 67] [6, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_67, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_67
private lemma pr_4397 : Nat.Prime 4397 := by
  refine prime_of_lucas 4397 2 (by decide) (by decide +kernel) [2, 7, 157] ?_ (prod_dvd_cov 4396 [2, 7, 157] [2, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_157, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_7
    · exact pr_157
private lemma pr_4603 : Nat.Prime 4603 := by
  refine prime_of_lucas 4603 2 (by decide) (by decide +kernel) [2, 3, 13, 59] ?_ (prod_dvd_cov 4602 [2, 3, 13, 59] [1, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
    · exact ⟨pr_59, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_13
    · exact pr_59
private lemma pr_5153 : Nat.Prime 5153 := by
  refine prime_of_lucas 5153 5 (by decide) (by decide +kernel) [2, 7, 23] ?_ (prod_dvd_cov 5152 [2, 7, 23] [5, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_23, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_7
    · exact pr_23
private lemma pr_6113 : Nat.Prime 6113 := by
  refine prime_of_lucas 6113 3 (by decide) (by decide +kernel) [2, 191] ?_ (prod_dvd_cov 6112 [2, 191] [5, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_191, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_191
private lemma pr_6581 : Nat.Prime 6581 := by
  refine prime_of_lucas 6581 14 (by decide) (by decide +kernel) [2, 5, 7, 47] ?_ (prod_dvd_cov 6580 [2, 5, 7, 47] [2, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_47, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_7
    · exact pr_47
private lemma pr_6763 : Nat.Prime 6763 := by
  refine prime_of_lucas 6763 2 (by decide) (by decide +kernel) [2, 3, 7, 23] ?_ (prod_dvd_cov 6762 [2, 3, 7, 23] [1, 1, 2, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_23, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_23
private lemma pr_6827 : Nat.Prime 6827 := by
  refine prime_of_lucas 6827 2 (by decide) (by decide +kernel) [2, 3413] ?_ (prod_dvd_cov 6826 [2, 3413] [1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3413, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_3413
private lemma pr_6841 : Nat.Prime 6841 := by
  refine prime_of_lucas 6841 22 (by decide) (by decide +kernel) [2, 3, 5, 19] ?_ (prod_dvd_cov 6840 [2, 3, 5, 19] [3, 2, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_19, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_19
private lemma pr_7457 : Nat.Prime 7457 := by
  refine prime_of_lucas 7457 3 (by decide) (by decide +kernel) [2, 233] ?_ (prod_dvd_cov 7456 [2, 233] [5, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_233, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_233
private lemma pr_7681 : Nat.Prime 7681 := by
  refine prime_of_lucas 7681 17 (by decide) (by decide +kernel) [2, 3, 5] ?_ (prod_dvd_cov 7680 [2, 3, 5] [9, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
private lemma pr_7883 : Nat.Prime 7883 := by
  refine prime_of_lucas 7883 2 (by decide) (by decide +kernel) [2, 7, 563] ?_ (prod_dvd_cov 7882 [2, 7, 563] [1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_563, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_7
    · exact pr_563
private lemma pr_8929 : Nat.Prime 8929 := by
  refine prime_of_lucas 8929 11 (by decide) (by decide +kernel) [2, 3, 31] ?_ (prod_dvd_cov 8928 [2, 3, 31] [5, 2, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_31, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_31
private lemma pr_11489 : Nat.Prime 11489 := by
  refine prime_of_lucas 11489 3 (by decide) (by decide +kernel) [2, 359] ?_ (prod_dvd_cov 11488 [2, 359] [5, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_359, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_359
private lemma pr_11863 : Nat.Prime 11863 := by
  refine prime_of_lucas 11863 3 (by decide) (by decide +kernel) [2, 3, 659] ?_ (prod_dvd_cov 11862 [2, 3, 659] [1, 2, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_659, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_659
private lemma pr_13681 : Nat.Prime 13681 := by
  refine prime_of_lucas 13681 22 (by decide) (by decide +kernel) [2, 3, 5, 19] ?_ (prod_dvd_cov 13680 [2, 3, 5, 19] [4, 2, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_19, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_19
private lemma pr_15329 : Nat.Prime 15329 := by
  refine prime_of_lucas 15329 3 (by decide) (by decide +kernel) [2, 479] ?_ (prod_dvd_cov 15328 [2, 479] [5, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_479, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_479
private lemma pr_16097 : Nat.Prime 16097 := by
  refine prime_of_lucas 16097 3 (by decide) (by decide +kernel) [2, 503] ?_ (prod_dvd_cov 16096 [2, 503] [5, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_503, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_503
private lemma pr_22433 : Nat.Prime 22433 := by
  refine prime_of_lucas 22433 3 (by decide) (by decide +kernel) [2, 701] ?_ (prod_dvd_cov 22432 [2, 701] [5, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_701, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_701
private lemma pr_23873 : Nat.Prime 23873 := by
  refine prime_of_lucas 23873 3 (by decide) (by decide +kernel) [2, 373] ?_ (prod_dvd_cov 23872 [2, 373] [6, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_373, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_373
private lemma pr_25601 : Nat.Prime 25601 := by
  refine prime_of_lucas 25601 3 (by decide) (by decide +kernel) [2, 5] ?_ (prod_dvd_cov 25600 [2, 5] [10, 2] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_5
private lemma pr_27361 : Nat.Prime 27361 := by
  refine prime_of_lucas 27361 7 (by decide) (by decide +kernel) [2, 3, 5, 19] ?_ (prod_dvd_cov 27360 [2, 3, 5, 19] [5, 2, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_19, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_19
private lemma pr_27617 : Nat.Prime 27617 := by
  refine prime_of_lucas 27617 3 (by decide) (by decide +kernel) [2, 863] ?_ (prod_dvd_cov 27616 [2, 863] [5, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_863, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_863
private lemma pr_30113 : Nat.Prime 30113 := by
  refine prime_of_lucas 30113 3 (by decide) (by decide +kernel) [2, 941] ?_ (prod_dvd_cov 30112 [2, 941] [5, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_941, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_941
private lemma pr_30497 : Nat.Prime 30497 := by
  refine prime_of_lucas 30497 3 (by decide) (by decide +kernel) [2, 953] ?_ (prod_dvd_cov 30496 [2, 953] [5, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_953, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_953
private lemma pr_32609 : Nat.Prime 32609 := by
  refine prime_of_lucas 32609 3 (by decide) (by decide +kernel) [2, 1019] ?_ (prod_dvd_cov 32608 [2, 1019] [5, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_1019, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_1019
private lemma pr_32771 : Nat.Prime 32771 := by
  refine prime_of_lucas 32771 2 (by decide) (by decide +kernel) [2, 5, 29, 113] ?_ (prod_dvd_cov 32770 [2, 5, 29, 113] [1, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_29, by decide, by decide +kernel⟩
    · exact ⟨pr_113, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_29
    · exact pr_113
private lemma pr_33851 : Nat.Prime 33851 := by
  refine prime_of_lucas 33851 2 (by decide) (by decide +kernel) [2, 5, 677] ?_ (prod_dvd_cov 33850 [2, 5, 677] [1, 2, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_677, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_677
private lemma pr_33889 : Nat.Prime 33889 := by
  refine prime_of_lucas 33889 13 (by decide) (by decide +kernel) [2, 3, 353] ?_ (prod_dvd_cov 33888 [2, 3, 353] [5, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_353, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_353
private lemma pr_34913 : Nat.Prime 34913 := by
  refine prime_of_lucas 34913 3 (by decide) (by decide +kernel) [2, 1091] ?_ (prod_dvd_cov 34912 [2, 1091] [5, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_1091, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_1091
private lemma pr_37057 : Nat.Prime 37057 := by
  refine prime_of_lucas 37057 5 (by decide) (by decide +kernel) [2, 3, 193] ?_ (prod_dvd_cov 37056 [2, 3, 193] [6, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_193, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_193
private lemma pr_38113 : Nat.Prime 38113 := by
  refine prime_of_lucas 38113 7 (by decide) (by decide +kernel) [2, 3, 397] ?_ (prod_dvd_cov 38112 [2, 3, 397] [5, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_397, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_397
private lemma pr_38177 : Nat.Prime 38177 := by
  refine prime_of_lucas 38177 3 (by decide) (by decide +kernel) [2, 1193] ?_ (prod_dvd_cov 38176 [2, 1193] [5, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_1193, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_1193
private lemma pr_39233 : Nat.Prime 39233 := by
  refine prime_of_lucas 39233 3 (by decide) (by decide +kernel) [2, 613] ?_ (prod_dvd_cov 39232 [2, 613] [6, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_613, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_613
private lemma pr_40577 : Nat.Prime 40577 := by
  refine prime_of_lucas 40577 3 (by decide) (by decide +kernel) [2, 317] ?_ (prod_dvd_cov 40576 [2, 317] [7, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_317, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_317
private lemma pr_40961 : Nat.Prime 40961 := by
  refine prime_of_lucas 40961 3 (by decide) (by decide +kernel) [2, 5] ?_ (prod_dvd_cov 40960 [2, 5] [13, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_5
private lemma pr_41729 : Nat.Prime 41729 := by
  refine prime_of_lucas 41729 3 (by decide) (by decide +kernel) [2, 163] ?_ (prod_dvd_cov 41728 [2, 163] [8, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_163, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_163
private lemma pr_43627 : Nat.Prime 43627 := by
  refine prime_of_lucas 43627 2 (by decide) (by decide +kernel) [2, 3, 11, 661] ?_ (prod_dvd_cov 43626 [2, 3, 11, 661] [1, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_11, by decide, by decide +kernel⟩
    · exact ⟨pr_661, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_11
    · exact pr_661
private lemma pr_43969 : Nat.Prime 43969 := by
  refine prime_of_lucas 43969 11 (by decide) (by decide +kernel) [2, 3, 229] ?_ (prod_dvd_cov 43968 [2, 3, 229] [6, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_229, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_229
private lemma pr_47297 : Nat.Prime 47297 := by
  refine prime_of_lucas 47297 3 (by decide) (by decide +kernel) [2, 739] ?_ (prod_dvd_cov 47296 [2, 739] [6, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_739, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_739
private lemma pr_58049 : Nat.Prime 58049 := by
  refine prime_of_lucas 58049 3 (by decide) (by decide +kernel) [2, 907] ?_ (prod_dvd_cov 58048 [2, 907] [6, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_907, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_907
private lemma pr_64609 : Nat.Prime 64609 := by
  refine prime_of_lucas 64609 35 (by decide) (by decide +kernel) [2, 3, 673] ?_ (prod_dvd_cov 64608 [2, 3, 673] [5, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_673, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_673
private lemma pr_65537 : Nat.Prime 65537 := by
  refine prime_of_lucas 65537 3 (by decide) (by decide +kernel) [2] ?_ (prod_dvd_cov 65536 [2] [16] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact pr_2
private lemma pr_65809 : Nat.Prime 65809 := by
  refine prime_of_lucas 65809 11 (by decide) (by decide +kernel) [2, 3, 457] ?_ (prod_dvd_cov 65808 [2, 3, 457] [4, 2, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_457, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_457
private lemma pr_72673 : Nat.Prime 72673 := by
  refine prime_of_lucas 72673 5 (by decide) (by decide +kernel) [2, 3, 757] ?_ (prod_dvd_cov 72672 [2, 3, 757] [5, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_757, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_757
private lemma pr_75323 : Nat.Prime 75323 := by
  refine prime_of_lucas 75323 2 (by decide) (by decide +kernel) [2, 13, 2897] ?_ (prod_dvd_cov 75322 [2, 13, 2897] [1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
    · exact ⟨pr_2897, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_13
    · exact pr_2897
private lemma pr_75641 : Nat.Prime 75641 := by
  refine prime_of_lucas 75641 3 (by decide) (by decide +kernel) [2, 5, 31, 61] ?_ (prod_dvd_cov 75640 [2, 5, 31, 61] [3, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_31, by decide, by decide +kernel⟩
    · exact ⟨pr_61, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_31
    · exact pr_61
private lemma pr_79393 : Nat.Prime 79393 := by
  refine prime_of_lucas 79393 5 (by decide) (by decide +kernel) [2, 3, 827] ?_ (prod_dvd_cov 79392 [2, 3, 827] [5, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_827, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_827
private lemma pr_94529 : Nat.Prime 94529 := by
  refine prime_of_lucas 94529 3 (by decide) (by decide +kernel) [2, 7, 211] ?_ (prod_dvd_cov 94528 [2, 7, 211] [6, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_211, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_7
    · exact pr_211
private lemma pr_99233 : Nat.Prime 99233 := by
  refine prime_of_lucas 99233 3 (by decide) (by decide +kernel) [2, 7, 443] ?_ (prod_dvd_cov 99232 [2, 7, 443] [5, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_443, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_7
    · exact pr_443
private lemma pr_118529 : Nat.Prime 118529 := by
  refine prime_of_lucas 118529 3 (by decide) (by decide +kernel) [2, 463] ?_ (prod_dvd_cov 118528 [2, 463] [8, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_463, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_463
private lemma pr_122561 : Nat.Prime 122561 := by
  refine prime_of_lucas 122561 3 (by decide) (by decide +kernel) [2, 5, 383] ?_ (prod_dvd_cov 122560 [2, 5, 383] [6, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_383, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_383
private lemma pr_129313 : Nat.Prime 129313 := by
  refine prime_of_lucas 129313 5 (by decide) (by decide +kernel) [2, 3, 449] ?_ (prod_dvd_cov 129312 [2, 3, 449] [5, 2, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_449, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_449
private lemma pr_131489 : Nat.Prime 131489 := by
  refine prime_of_lucas 131489 3 (by decide) (by decide +kernel) [2, 7, 587] ?_ (prod_dvd_cov 131488 [2, 7, 587] [5, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_587, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_7
    · exact pr_587
private lemma pr_131617 : Nat.Prime 131617 := by
  refine prime_of_lucas 131617 7 (by decide) (by decide +kernel) [2, 3, 457] ?_ (prod_dvd_cov 131616 [2, 3, 457] [5, 2, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_457, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_457
private lemma pr_164449 : Nat.Prime 164449 := by
  refine prime_of_lucas 164449 7 (by decide) (by decide +kernel) [2, 3, 571] ?_ (prod_dvd_cov 164448 [2, 3, 571] [5, 2, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_571, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_571
private lemma pr_166081 : Nat.Prime 166081 := by
  refine prime_of_lucas 166081 19 (by decide) (by decide +kernel) [2, 3, 5, 173] ?_ (prod_dvd_cov 166080 [2, 3, 5, 173] [6, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_173, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_173
private lemma pr_182561 : Nat.Prime 182561 := by
  refine prime_of_lucas 182561 13 (by decide) (by decide +kernel) [2, 5, 7, 163] ?_ (prod_dvd_cov 182560 [2, 5, 7, 163] [5, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_163, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_7
    · exact pr_163
private lemma pr_203617 : Nat.Prime 203617 := by
  refine prime_of_lucas 203617 13 (by decide) (by decide +kernel) [2, 3, 7, 101] ?_ (prod_dvd_cov 203616 [2, 3, 7, 101] [5, 2, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_101, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_101
private lemma pr_211441 : Nat.Prime 211441 := by
  refine prime_of_lucas 211441 14 (by decide) (by decide +kernel) [2, 3, 5, 881] ?_ (prod_dvd_cov 211440 [2, 3, 5, 881] [4, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_881, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_881
private lemma pr_261761 : Nat.Prime 261761 := by
  refine prime_of_lucas 261761 3 (by decide) (by decide +kernel) [2, 5, 409] ?_ (prod_dvd_cov 261760 [2, 5, 409] [7, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_409, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_409
private lemma pr_275393 : Nat.Prime 275393 := by
  refine prime_of_lucas 275393 3 (by decide) (by decide +kernel) [2, 13, 331] ?_ (prod_dvd_cov 275392 [2, 13, 331] [6, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
    · exact ⟨pr_331, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_13
    · exact pr_331
private lemma pr_279121 : Nat.Prime 279121 := by
  refine prime_of_lucas 279121 13 (by decide) (by decide +kernel) [2, 3, 5, 1163] ?_ (prod_dvd_cov 279120 [2, 3, 5, 1163] [4, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_1163, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_1163
private lemma pr_348833 : Nat.Prime 348833 := by
  refine prime_of_lucas 348833 3 (by decide) (by decide +kernel) [2, 11, 991] ?_ (prod_dvd_cov 348832 [2, 11, 991] [5, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_11, by decide, by decide +kernel⟩
    · exact ⟨pr_991, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_11
    · exact pr_991
private lemma pr_383521 : Nat.Prime 383521 := by
  refine prime_of_lucas 383521 11 (by decide) (by decide +kernel) [2, 3, 5, 17, 47] ?_ (prod_dvd_cov 383520 [2, 3, 5, 17, 47] [5, 1, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_17, by decide, by decide +kernel⟩
    · exact ⟨pr_47, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_17
    · exact pr_47
private lemma pr_422881 : Nat.Prime 422881 := by
  refine prime_of_lucas 422881 11 (by decide) (by decide +kernel) [2, 3, 5, 881] ?_ (prod_dvd_cov 422880 [2, 3, 5, 881] [5, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_881, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_881
private lemma pr_451937 : Nat.Prime 451937 := by
  refine prime_of_lucas 451937 3 (by decide) (by decide +kernel) [2, 29, 487] ?_ (prod_dvd_cov 451936 [2, 29, 487] [5, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_29, by decide, by decide +kernel⟩
    · exact ⟨pr_487, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_29
    · exact pr_487
private lemma pr_558241 : Nat.Prime 558241 := by
  refine prime_of_lucas 558241 11 (by decide) (by decide +kernel) [2, 3, 5, 1163] ?_ (prod_dvd_cov 558240 [2, 3, 5, 1163] [5, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_1163, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_1163
private lemma pr_590593 : Nat.Prime 590593 := by
  refine prime_of_lucas 590593 15 (by decide) (by decide +kernel) [2, 3, 769] ?_ (prod_dvd_cov 590592 [2, 3, 769] [8, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_769, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_769
private lemma pr_611393 : Nat.Prime 611393 := by
  refine prime_of_lucas 611393 3 (by decide) (by decide +kernel) [2, 41, 233] ?_ (prod_dvd_cov 611392 [2, 41, 233] [6, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_41, by decide, by decide +kernel⟩
    · exact ⟨pr_233, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_41
    · exact pr_233
private lemma pr_686177 : Nat.Prime 686177 := by
  refine prime_of_lucas 686177 3 (by decide) (by decide +kernel) [2, 41, 523] ?_ (prod_dvd_cov 686176 [2, 41, 523] [5, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_41, by decide, by decide +kernel⟩
    · exact ⟨pr_523, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_41
    · exact pr_523
private lemma pr_720961 : Nat.Prime 720961 := by
  refine prime_of_lucas 720961 29 (by decide) (by decide +kernel) [2, 3, 5, 751] ?_ (prod_dvd_cov 720960 [2, 3, 5, 751] [6, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_751, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_751
private lemma pr_744721 : Nat.Prime 744721 := by
  refine prime_of_lucas 744721 33 (by decide) (by decide +kernel) [2, 3, 5, 29, 107] ?_ (prod_dvd_cov 744720 [2, 3, 5, 29, 107] [4, 1, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_29, by decide, by decide +kernel⟩
    · exact ⟨pr_107, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_29
    · exact pr_107
private lemma pr_782209 : Nat.Prime 782209 := by
  refine prime_of_lucas 782209 17 (by decide) (by decide +kernel) [2, 3, 7, 97] ?_ (prod_dvd_cov 782208 [2, 3, 7, 97] [7, 2, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_97, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_97
private lemma pr_784961 : Nat.Prime 784961 := by
  refine prime_of_lucas 784961 3 (by decide) (by decide +kernel) [2, 5, 11, 223] ?_ (prod_dvd_cov 784960 [2, 5, 11, 223] [6, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_11, by decide, by decide +kernel⟩
    · exact ⟨pr_223, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_11
    · exact pr_223
private lemma pr_1211489 : Nat.Prime 1211489 := by
  refine prime_of_lucas 1211489 3 (by decide) (by decide +kernel) [2, 17, 131] ?_ (prod_dvd_cov 1211488 [2, 17, 131] [5, 2, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_17, by decide, by decide +kernel⟩
    · exact ⟨pr_131, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_17
    · exact pr_131
private lemma pr_1287329 : Nat.Prime 1287329 := by
  refine prime_of_lucas 1287329 3 (by decide) (by decide +kernel) [2, 7, 821] ?_ (prod_dvd_cov 1287328 [2, 7, 821] [5, 2, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_821, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_7
    · exact pr_821
private lemma pr_1452833 : Nat.Prime 1452833 := by
  refine prime_of_lucas 1452833 3 (by decide) (by decide +kernel) [2, 83, 547] ?_ (prod_dvd_cov 1452832 [2, 83, 547] [5, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_83, by decide, by decide +kernel⟩
    · exact ⟨pr_547, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_83
    · exact pr_547
private lemma pr_1489441 : Nat.Prime 1489441 := by
  refine prime_of_lucas 1489441 11 (by decide) (by decide +kernel) [2, 3, 5, 29, 107] ?_ (prod_dvd_cov 1489440 [2, 3, 5, 29, 107] [5, 1, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_29, by decide, by decide +kernel⟩
    · exact ⟨pr_107, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_29
    · exact pr_107
private lemma pr_3853249 : Nat.Prime 3853249 := by
  refine prime_of_lucas 3853249 29 (by decide) (by decide +kernel) [2, 3, 7, 47, 61] ?_ (prod_dvd_cov 3853248 [2, 3, 7, 47, 61] [6, 1, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_47, by decide, by decide +kernel⟩
    · exact ⟨pr_61, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_47
    · exact pr_61
private lemma pr_10589741 : Nat.Prime 10589741 := by
  refine prime_of_lucas 10589741 2 (by decide) (by decide +kernel) [2, 5, 7, 75641] ?_ (prod_dvd_cov 10589740 [2, 5, 7, 75641] [2, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_75641, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_7
    · exact pr_75641
private lemma pr_12486049 : Nat.Prime 12486049 := by
  refine prime_of_lucas 12486049 29 (by decide) (by decide +kernel) [2, 3, 113, 1151] ?_ (prod_dvd_cov 12486048 [2, 3, 113, 1151] [5, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_113, by decide, by decide +kernel⟩
    · exact ⟨pr_1151, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_113
    · exact pr_1151
private lemma pr_22169057 : Nat.Prime 22169057 := by
  refine prime_of_lucas 22169057 3 (by decide) (by decide +kernel) [2, 7, 13, 23, 331] ?_ (prod_dvd_cov 22169056 [2, 7, 13, 23, 331] [5, 1, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
    · exact ⟨pr_23, by decide, by decide +kernel⟩
    · exact ⟨pr_331, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_7
    · exact pr_13
    · exact pr_23
    · exact pr_331
private lemma pr_22225601 : Nat.Prime 22225601 := by
  refine prime_of_lucas 22225601 3 (by decide) (by decide +kernel) [2, 5, 29, 479] ?_ (prod_dvd_cov 22225600 [2, 5, 29, 479] [6, 2, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_29, by decide, by decide +kernel⟩
    · exact ⟨pr_479, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_29
    · exact pr_479
private lemma pr_44280193 : Nat.Prime 44280193 := by
  refine prime_of_lucas 44280193 5 (by decide) (by decide +kernel) [2, 3, 11, 953] ?_ (prod_dvd_cov 44280192 [2, 3, 11, 953] [7, 1, 2, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_11, by decide, by decide +kernel⟩
    · exact ⟨pr_953, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_11
    · exact pr_953
private lemma pr_51995297 : Nat.Prime 51995297 := by
  refine prime_of_lucas 51995297 3 (by decide) (by decide +kernel) [2, 389, 4177] ?_ (prod_dvd_cov 51995296 [2, 389, 4177] [5, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_389, by decide, by decide +kernel⟩
    · exact ⟨pr_4177, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_389
    · exact pr_4177
private lemma pr_59170049 : Nat.Prime 59170049 := by
  refine prime_of_lucas 59170049 3 (by decide) (by decide +kernel) [2, 7, 53, 89] ?_ (prod_dvd_cov 59170048 [2, 7, 53, 89] [8, 2, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_53, by decide, by decide +kernel⟩
    · exact ⟨pr_89, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_7
    · exact pr_53
    · exact pr_89
private lemma pr_2139127681 : Nat.Prime 2139127681 := by
  refine prime_of_lucas 2139127681 14 (by decide) (by decide +kernel) [2, 3, 5, 17, 65537] ?_ (prod_dvd_cov 2139127680 [2, 3, 5, 17, 65537] [7, 1, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_17, by decide, by decide +kernel⟩
    · exact ⟨pr_65537, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_17
    · exact pr_65537
private lemma pr_4278255361 : Nat.Prime 4278255361 := by
  refine prime_of_lucas 4278255361 23 (by decide) (by decide +kernel) [2, 3, 5, 17, 65537] ?_ (prod_dvd_cov 4278255360 [2, 3, 5, 17, 65537] [8, 1, 1, 1, 1] (by decide +kernel) ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_17, by decide, by decide +kernel⟩
    · exact ⟨pr_65537, by decide, by decide +kernel⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_17
    · exact pr_65537

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2_H2_R1.H1 := by
  intro n hn hs hMod hEven
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hz : (257 : ℕ).Prime := pr_257
  have hzmem : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn hzmem (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ n.factorization 257 → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨successor, root, unique, rootDisj, rootSq, noSquare, kRoot, kDisj⟩ := facts hP hK balance
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
  have startD (d p : ℕ) (bad : padicValNat 2 n % (16 * d) = 8 * d)
      (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ 257) (hd : p ∣ 1 + 2 ^ (8 * d)) : p ∈ P := by
    have hmod : padicValNat 2 n % (2 * (8 * d)) = 8 * d := by
      simpa only [← Nat.mul_assoc] using bad
    have hpow := one_add_pow_dvd_of_odd_mul (z := 2) hmod
    apply root p hp hp2 (by simpa only [Finset.mem_singleton] using hpz)
    rw [add_comm (2 ^ padicValNat 2 n) 1]
    exact hd.trans hpow
  have startD_raw (d p : ℕ) (bad : padicValNat 2 n % (16 * d) = 8 * d)
      (hd : p ∣ 1 + 2 ^ (8 * d)) : p ∣ 2 ^ padicValNat 2 n + 1 := by
    have hmod : padicValNat 2 n % (2 * (8 * d)) = 8 * d := by
      simpa only [← Nat.mul_assoc] using bad
    rw [add_comm (2 ^ padicValNat 2 n) 1]
    exact hd.trans (one_add_pow_dvd_of_odd_mul (z := 2) hmod)
  have startK (m p : ℕ) (bad : n.factorization 257 % (2 * m) = m)
      (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ 257) (hd : p ∣ 1 + 257 ^ m) : p ∈ P := by
    have hpow := one_add_pow_dvd_of_odd_mul (z := 257) bad
    apply kRoot p hp hp2 (by simpa only [Finset.mem_singleton] using hpz)
    exact hd.trans hpow
  have startK_raw (m p : ℕ) (bad : n.factorization 257 % (2 * m) = m)
      (hd : p ∣ 1 + 257 ^ m) : p ∣ 1 + 257 ^ n.factorization 257 :=
    hd.trans (one_add_pow_dvd_of_odd_mul (z := 257) bad)
  have follow (q p : ℕ) (hp : p ∈ P) (hq : q.Prime) (hq2 : q ≠ 2)
      (hqz : q ≠ 257) (hd : q ∣ p + 1) : q ∈ P :=
    successor q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) p hp hd
  have stopSq (q p : ℕ) (hp : p ∈ P) (hq : q.Prime) (hq2 : q ≠ 2)
      (hqz : q ≠ 257) (hd : q * q ∣ p + 1) : False :=
    noSquare q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) p hp hd
  have stopColl (q p1 p2 : ℕ) (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (hne : p1 ≠ p2)
      (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ 257) (hd1 : q ∣ p1 + 1) (hd2 : q ∣ p2 + 1) : False :=
    hne (unique q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) p1 hp1 p2 hp2 hd1 hd2)
  have stopRootHitD (d q p : ℕ) (bad : padicValNat 2 n % (16 * d) = 8 * d)
      (hp : p ∈ P) (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ 257)
      (hd1 : q ∣ 1 + 2 ^ (8 * d)) (hd2 : q ∣ p + 1) : False :=
    rootDisj q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) (startD_raw d q bad hd1) p hp hd2
  have stopRootHitK (m q p : ℕ) (bad : n.factorization 257 % (2 * m) = m)
      (hp : p ∈ P) (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ 257)
      (hd1 : q ∣ 1 + 257 ^ m) (hd2 : q ∣ p + 1) : False :=
    kDisj q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) (startK_raw m q bad hd1) p hp hd2
  have stopRootSqD (d q : ℕ) (bad : padicValNat 2 n % (16 * d) = 8 * d)
      (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ 257) (hd : q * q ∣ 1 + 2 ^ (8 * d)) : False :=
    rootSq q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) (startD_raw d (q * q) bad hd)
  constructor
  · -- Prove 1024 ∣ n.factorization 257 by ruling out 2-adic valuations 1..9
    have hnot : ∀ m ∈ ([2, 4, 8, 16, 32, 64, 128, 256, 512] : List ℕ),
        n.factorization 257 % (2 * m) ≠ m := by
      intro m hm bad
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h_5 := startK 2 5 bad pr_5 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
        have h_1321 := startK 2 1321 bad pr_1321 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
        have h_661 := follow 661 1321 h_1321 pr_661 (by decide) (by decide) (by decide)
        have h_331 := follow 331 661 h_661 pr_331 (by decide) (by decide) (by decide)
        have h_83 := follow 83 331 h_331 pr_83 (by decide) (by decide) (by decide)
        exact stopColl 3 5 83 h_5 h_83 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
      · have h_17 := startK 4 17 bad pr_17 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
        exact stopSq 3 17 h_17 pr_3 (by decide) (by decide) (by decide)
      · have h_1601 := startK 8 1601 bad pr_1601 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
        exact stopSq 3 1601 h_1601 pr_3 (by decide) (by decide) (by decide)
      · have h_97 := startK 16 97 bad pr_97 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
        exact stopSq 7 97 h_97 pr_7 (by decide) (by decide) (by decide)
      · have h_65537 := startK 32 65537 bad pr_65537 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
        exact stopSq 3 65537 h_65537 pr_3 (by decide) (by decide) (by decide)
      · have h_769 := startK 64 769 bad pr_769 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
        have h_5 := follow 5 769 h_769 pr_5 (by decide) (by decide) (by decide)
        have h_11 := follow 11 769 h_769 pr_11 (by decide) (by decide) (by decide)
        exact stopColl 3 5 11 h_5 h_11 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
      · have h_7681 := startK 128 7681 bad pr_7681 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
        have h_23 := follow 23 7681 h_7681 pr_23 (by decide) (by decide) (by decide)
        have h_167 := follow 167 7681 h_7681 pr_167 (by decide) (by decide) (by decide)
        exact stopColl 3 23 167 h_23 h_167 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
      · have h_25601 := startK 256 25601 bad pr_25601 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
        have h_17 := follow 17 25601 h_25601 pr_17 (by decide) (by decide) (by decide)
        exact stopSq 3 17 h_17 pr_3 (by decide) (by decide) (by decide)
      · have h_40961 := startK 512 40961 bad pr_40961 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
        have h_6827 := follow 6827 40961 h_40961 pr_6827 (by decide) (by decide) (by decide)
        exact stopColl 3 40961 6827 h_40961 h_6827 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    have h2 : 2 ∣ n.factorization 257 := even_iff_two_dvd.mp hEven
    have h4 : 4 ∣ n.factorization 257 := by
      have := hnot 2 (by simp); omega
    have h8 : 8 ∣ n.factorization 257 := by
      have := hnot 4 (by simp); omega
    have h16 : 16 ∣ n.factorization 257 := by
      have := hnot 8 (by simp); omega
    have h32 : 32 ∣ n.factorization 257 := by
      have := hnot 16 (by simp); omega
    have h64 : 64 ∣ n.factorization 257 := by
      have := hnot 32 (by simp); omega
    have h128 : 128 ∣ n.factorization 257 := by
      have := hnot 64 (by simp); omega
    have h256 : 256 ∣ n.factorization 257 := by
      have := hnot 128 (by simp); omega
    have h512 : 512 ∣ n.factorization 257 := by
      have := hnot 256 (by simp); omega
    have := hnot 512 (by simp)
    omega
  · intro d hd bad
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h_4278255361 := startD 5 4278255361 bad pr_4278255361 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_2139127681 := follow 2139127681 4278255361 h_4278255361 pr_2139127681 (by decide) (by decide) (by decide)
      have h_10589741 := follow 10589741 2139127681 h_2139127681 pr_10589741 (by decide) (by decide) (by decide)
      exact stopSq 3 10589741 h_10589741 pr_3 (by decide) (by decide) (by decide)
    · have h_5153 := startD 7 5153 bad pr_5153 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_859 := follow 859 5153 h_5153 pr_859 (by decide) (by decide) (by decide)
      have h_5 := follow 5 859 h_859 pr_5 (by decide) (by decide) (by decide)
      exact stopColl 3 5153 5 h_5153 h_5 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_383521 := startD 17 383521 bad pr_383521 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_113 := follow 113 383521 h_383521 pr_113 (by decide) (by decide) (by decide)
      have h_1697 := follow 1697 383521 h_383521 pr_1697 (by decide) (by decide) (by decide)
      exact stopColl 3 113 1697 h_113 h_1697 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_27361 := startD 19 27361 bad pr_27361 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_13681 := follow 13681 27361 h_27361 pr_13681 (by decide) (by decide) (by decide)
      have h_6841 := follow 6841 13681 h_13681 pr_6841 (by decide) (by decide) (by decide)
      have h_11 := follow 11 6841 h_6841 pr_11 (by decide) (by decide) (by decide)
      have h_311 := follow 311 6841 h_6841 pr_311 (by decide) (by decide) (by decide)
      exact stopColl 3 11 311 h_11 h_311 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_8929 := startD 31 8929 bad pr_8929 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_19 := follow 19 8929 h_8929 pr_19 (by decide) (by decide) (by decide)
      exact stopColl 5 8929 19 h_8929 h_19 (by decide) pr_5 (by decide) (by decide) (by decide) (by decide)
    · have h_4129 := startD 43 4129 bad pr_4129 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_5 := follow 5 4129 h_4129 pr_5 (by decide) (by decide) (by decide)
      have h_59 := follow 59 4129 h_4129 pr_59 (by decide) (by decide) (by decide)
      exact stopColl 3 5 59 h_5 h_59 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_3853249 := startD 47 3853249 bad pr_3853249 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      exact stopSq 5 3853249 h_3853249 pr_5 (by decide) (by decide) (by decide)
    · have h_4289 := startD 67 4289 bad pr_4289 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_5 := follow 5 4289 h_4289 pr_5 (by decide) (by decide) (by decide)
      exact stopColl 3 4289 5 h_4289 h_5 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_59170049 := startD 89 59170049 bad pr_59170049 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      exact stopSq 3 59170049 h_59170049 pr_3 (by decide) (by decide) (by decide)
    · have h_782209 := startD 97 782209 bad pr_782209 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_5 := follow 5 782209 h_782209 pr_5 (by decide) (by decide) (by decide)
      have h_11 := follow 11 782209 h_782209 pr_11 (by decide) (by decide) (by decide)
      exact stopColl 3 5 11 h_5 h_11 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_203617 := startD 101 203617 bad pr_203617 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_1669 := follow 1669 203617 h_203617 pr_1669 (by decide) (by decide) (by decide)
      have h_5 := follow 5 1669 h_1669 pr_5 (by decide) (by decide) (by decide)
      have h_167 := follow 167 1669 h_1669 pr_167 (by decide) (by decide) (by decide)
      exact stopColl 3 5 167 h_5 h_167 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_1489441 := startD 107 1489441 bad pr_1489441 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_744721 := follow 744721 1489441 h_1489441 pr_744721 (by decide) (by decide) (by decide)
      have h_11 := follow 11 744721 h_744721 pr_11 (by decide) (by decide) (by decide)
      have h_33851 := follow 33851 744721 h_744721 pr_33851 (by decide) (by decide) (by decide)
      exact stopColl 3 11 33851 h_11 h_33851 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_1211489 := startD 131 1211489 bad pr_1211489 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      exact stopSq 3 1211489 h_1211489 pr_3 (by decide) (by decide) (by decide)
    · have h_41729 := startD 163 41729 bad pr_41729 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_182561 := startD 163 182561 bad pr_182561 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      exact stopColl 3 41729 182561 h_41729 h_182561 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_166081 := startD 173 166081 bad pr_166081 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_11863 := follow 11863 166081 h_166081 pr_11863 (by decide) (by decide) (by decide)
      have h_1483 := follow 1483 11863 h_11863 pr_1483 (by decide) (by decide) (by decide)
      exact stopColl 7 166081 1483 h_166081 h_1483 (by decide) pr_7 (by decide) (by decide) (by decide) (by decide)
    · have h_6113 := startD 191 6113 bad pr_6113 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_1019 := follow 1019 6113 h_6113 pr_1019 (by decide) (by decide) (by decide)
      exact stopColl 3 6113 1019 h_6113 h_1019 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_37057 := startD 193 37057 bad pr_37057 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_2647 := follow 2647 37057 h_37057 pr_2647 (by decide) (by decide) (by decide)
      have h_331 := follow 331 2647 h_2647 pr_331 (by decide) (by decide) (by decide)
      have h_83 := follow 83 331 h_331 pr_83 (by decide) (by decide) (by decide)
      exact stopColl 7 37057 83 h_37057 h_83 (by decide) pr_7 (by decide) (by decide) (by decide) (by decide)
    · have h_94529 := startD 211 94529 bad pr_94529 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_5 := follow 5 94529 h_94529 pr_5 (by decide) (by decide) (by decide)
      exact stopColl 3 94529 5 h_94529 h_5 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_784961 := startD 223 784961 bad pr_784961 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      exact stopSq 3 784961 h_784961 pr_3 (by decide) (by decide) (by decide)
    · have h_43969 := startD 229 43969 bad pr_43969 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_5 := follow 5 43969 h_43969 pr_5 (by decide) (by decide) (by decide)
      have h_4397 := follow 4397 43969 h_43969 pr_4397 (by decide) (by decide) (by decide)
      exact stopColl 3 5 4397 h_5 h_4397 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_7457 := startD 233 7457 bad pr_7457 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_611393 := startD 233 611393 bad pr_611393 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      exact stopColl 3 7457 611393 h_7457 h_611393 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_40577 := startD 317 40577 bad pr_40577 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_6763 := follow 6763 40577 h_40577 pr_6763 (by decide) (by decide) (by decide)
      have h_89 := follow 89 6763 h_6763 pr_89 (by decide) (by decide) (by decide)
      exact stopSq 3 89 h_89 pr_3 (by decide) (by decide) (by decide)
    · have h_275393 := startD 331 275393 bad pr_275393 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_22169057 := startD 331 22169057 bad pr_22169057 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      exact stopColl 3 275393 22169057 h_275393 h_22169057 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_33889 := startD 353 33889 bad pr_33889 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_5 := follow 5 33889 h_33889 pr_5 (by decide) (by decide) (by decide)
      have h_3389 := follow 3389 33889 h_33889 pr_3389 (by decide) (by decide) (by decide)
      exact stopColl 3 5 3389 h_5 h_3389 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_11489 := startD 359 11489 bad pr_11489 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_5 := follow 5 11489 h_11489 pr_5 (by decide) (by decide) (by decide)
      exact stopColl 3 11489 5 h_11489 h_5 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_23873 := startD 373 23873 bad pr_23873 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_23 := follow 23 23873 h_23873 pr_23 (by decide) (by decide) (by decide)
      exact stopColl 3 23873 23 h_23873 h_23 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_122561 := startD 383 122561 bad pr_122561 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      exact stopSq 3 122561 h_122561 pr_3 (by decide) (by decide) (by decide)
    · have h_51995297 := startD 389 51995297 bad pr_51995297 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_41 := follow 41 51995297 h_51995297 pr_41 (by decide) (by decide) (by decide)
      exact stopColl 3 51995297 41 h_51995297 h_41 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_38113 := startD 397 38113 bad pr_38113 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_17 := follow 17 38113 h_38113 pr_17 (by decide) (by decide) (by decide)
      exact stopSq 3 17 h_17 pr_3 (by decide) (by decide) (by decide)
    · have h_261761 := startD 409 261761 bad pr_261761 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_43627 := follow 43627 261761 h_261761 pr_43627 (by decide) (by decide) (by decide)
      have h_839 := follow 839 43627 h_43627 pr_839 (by decide) (by decide) (by decide)
      exact stopColl 3 261761 839 h_261761 h_839 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_99233 := startD 443 99233 bad pr_99233 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      exact stopSq 3 99233 h_99233 pr_3 (by decide) (by decide) (by decide)
    · have h_129313 := startD 449 129313 bad pr_129313 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_41 := follow 41 129313 h_129313 pr_41 (by decide) (by decide) (by decide)
      have h_83 := follow 83 129313 h_129313 pr_83 (by decide) (by decide) (by decide)
      exact stopColl 3 41 83 h_41 h_83 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_131617 := startD 457 131617 bad pr_131617 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_65809 := follow 65809 131617 h_131617 pr_65809 (by decide) (by decide) (by decide)
      have h_5 := follow 5 65809 h_65809 pr_5 (by decide) (by decide) (by decide)
      have h_6581 := follow 6581 65809 h_65809 pr_6581 (by decide) (by decide) (by decide)
      exact stopColl 3 5 6581 h_5 h_6581 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_118529 := startD 463 118529 bad pr_118529 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      exact stopSq 3 118529 h_118529 pr_3 (by decide) (by decide) (by decide)
    · have h_15329 := startD 479 15329 bad pr_15329 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_22225601 := startD 479 22225601 bad pr_22225601 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      exact stopColl 3 15329 22225601 h_15329 h_22225601 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_451937 := startD 487 451937 bad pr_451937 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_75323 := follow 75323 451937 h_451937 pr_75323 (by decide) (by decide) (by decide)
      exact stopColl 3 451937 75323 h_451937 h_75323 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_16097 := startD 503 16097 bad pr_16097 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_2683 := follow 2683 16097 h_16097 pr_2683 (by decide) (by decide) (by decide)
      have h_11 := follow 11 2683 h_2683 pr_11 (by decide) (by decide) (by decide)
      exact stopColl 3 16097 11 h_16097 h_11 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_686177 := startD 523 686177 bad pr_686177 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      exact stopSq 3 686177 h_686177 pr_3 (by decide) (by decide) (by decide)
    · have h_1452833 := startD 547 1452833 bad pr_1452833 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      exact stopSq 3 1452833 h_1452833 pr_3 (by decide) (by decide) (by decide)
    · have h_164449 := startD 571 164449 bad pr_164449 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      exact stopSq 5 164449 h_164449 pr_5 (by decide) (by decide) (by decide)
    · have h_131489 := startD 587 131489 bad pr_131489 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      exact stopSq 3 131489 h_131489 pr_3 (by decide) (by decide) (by decide)
    · have h_39233 := startD 613 39233 bad pr_39233 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_503 := follow 503 39233 h_39233 pr_503 (by decide) (by decide) (by decide)
      exact stopSq 3 503 h_503 pr_3 (by decide) (by decide) (by decide)
    · have h_64609 := startD 673 64609 bad pr_64609 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_13 := follow 13 64609 h_64609 pr_13 (by decide) (by decide) (by decide)
      exact stopColl 7 64609 13 h_64609 h_13 (by decide) pr_7 (by decide) (by decide) (by decide) (by decide)
    · have h_22433 := startD 701 22433 bad pr_22433 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_3739 := follow 3739 22433 h_22433 pr_3739 (by decide) (by decide) (by decide)
      have h_5 := follow 5 3739 h_3739 pr_5 (by decide) (by decide) (by decide)
      exact stopColl 3 22433 5 h_22433 h_5 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_47297 := startD 739 47297 bad pr_47297 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_7883 := follow 7883 47297 h_47297 pr_7883 (by decide) (by decide) (by decide)
      exact stopSq 3 7883 h_7883 pr_3 (by decide) (by decide) (by decide)
    · have h_720961 := startD 751 720961 bad pr_720961 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_11 := follow 11 720961 h_720961 pr_11 (by decide) (by decide) (by decide)
      have h_32771 := follow 32771 720961 h_720961 pr_32771 (by decide) (by decide) (by decide)
      exact stopColl 3 11 32771 h_11 h_32771 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_72673 := startD 757 72673 bad pr_72673 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_179 := follow 179 72673 h_72673 pr_179 (by decide) (by decide) (by decide)
      exact stopSq 3 179 h_179 pr_3 (by decide) (by decide) (by decide)
    · have h_590593 := startD 769 590593 bad pr_590593 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_23 := follow 23 590593 h_590593 pr_23 (by decide) (by decide) (by decide)
      have h_347 := follow 347 590593 h_590593 pr_347 (by decide) (by decide) (by decide)
      exact stopColl 3 23 347 h_23 h_347 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_1287329 := startD 821 1287329 bad pr_1287329 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_5 := follow 5 1287329 h_1287329 pr_5 (by decide) (by decide) (by decide)
      exact stopColl 3 1287329 5 h_1287329 h_5 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_79393 := startD 827 79393 bad pr_79393 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_53 := follow 53 79393 h_79393 pr_53 (by decide) (by decide) (by decide)
      exact stopSq 3 53 h_53 pr_3 (by decide) (by decide) (by decide)
    · have h_27617 := startD 863 27617 bad pr_27617 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_4603 := follow 4603 27617 h_27617 pr_4603 (by decide) (by decide) (by decide)
      have h_1151 := follow 1151 4603 h_4603 pr_1151 (by decide) (by decide) (by decide)
      exact stopSq 3 1151 h_1151 pr_3 (by decide) (by decide) (by decide)
    · have h_422881 := startD 881 422881 bad pr_422881 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_211441 := follow 211441 422881 h_422881 pr_211441 (by decide) (by decide) (by decide)
      have h_11 := follow 11 211441 h_211441 pr_11 (by decide) (by decide) (by decide)
      have h_1373 := follow 1373 211441 h_211441 pr_1373 (by decide) (by decide) (by decide)
      exact stopColl 3 11 1373 h_11 h_1373 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_58049 := startD 907 58049 bad pr_58049 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      exact stopSq 3 58049 h_58049 pr_3 (by decide) (by decide) (by decide)
    · have h_30113 := startD 941 30113 bad pr_30113 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      exact stopSq 3 30113 h_30113 pr_3 (by decide) (by decide) (by decide)
    · have h_30497 := startD 953 30497 bad pr_30497 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_44280193 := startD 953 44280193 bad pr_44280193 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_13 := follow 13 30497 h_30497 pr_13 (by decide) (by decide) (by decide)
      exact stopColl 7 44280193 13 h_44280193 h_13 (by decide) pr_7 (by decide) (by decide) (by decide) (by decide)
    · have h_348833 := startD 991 348833 bad pr_348833 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_47 := follow 47 348833 h_348833 pr_47 (by decide) (by decide) (by decide)
      exact stopColl 3 348833 47 h_348833 h_47 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_32609 := startD 1019 32609 bad pr_32609 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_5 := follow 5 32609 h_32609 pr_5 (by decide) (by decide) (by decide)
      exact stopColl 3 32609 5 h_32609 h_5 (by decide) pr_3 (by decide) (by decide) (by decide) (by decide)
    · have h_34913 := startD 1091 34913 bad pr_34913 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      exact stopSq 23 34913 h_34913 pr_23 (by decide) (by decide) (by decide)
    · have h_12486049 := startD 1151 12486049 bad pr_12486049 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      exact stopSq 5 12486049 h_12486049 pr_5 (by decide) (by decide) (by decide)
    · have h_558241 := startD 1163 558241 bad pr_558241 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      have h_279121 := follow 279121 558241 h_558241 pr_279121 (by decide) (by decide) (by decide)
      have h_67 := follow 67 279121 h_279121 pr_67 (by decide) (by decide) (by decide)
      have h_17 := follow 17 67 h_67 pr_17 (by decide) (by decide) (by decide)
      exact stopSq 3 17 h_17 pr_3 (by decide) (by decide) (by decide)
    · have h_38177 := startD 1193 38177 bad pr_38177 (by decide) (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
      exact stopSq 3 38177 h_38177 pr_3 (by decide) (by decide) (by decide)
