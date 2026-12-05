import OMAStatements.S_oeis_a182398
import Mathlib

open OMA.S_oeis_a182398

private lemma sum_range_mul_eq_zero {M : ℕ} (f : ℕ → ZMod 13)
    (hper : ∀ k, f (k + 13) = f k) (hsum : ∑ r ∈ Finset.range 13, f r = 0) :
    ∑ k ∈ Finset.range (13 * M), f k = 0 := by
  have hshift : ∀ q r, f (13 * q + r) = f r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 13 * (q + 1) + r = (13 * q + r) + 13 by ring, hper, ih]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
    simpa [hshift M] using hsum

private lemma sum_pow6_zmod13 : ∑ r ∈ Finset.range 13, ((r : ZMod 13) ^ 6) = 0 := by decide

private lemma zero_ne_one_zmod13 : (0 : ZMod 13) ≠ 1 := by decide

private lemma sum_Icc_zmod13_zero :
    ∑ k ∈ Finset.Icc (1 : ℕ) 3263442, ((k : ZMod 13) ^ 3263442) = 0 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h326 : ((3263442 : ℕ) : ZMod 13) = 0 := by
    rw [show (3263442 : ℕ) = 13 * 251034 by norm_num, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hpow6 : ∀ r : ZMod 13, r ^ 3263442 = r ^ 6 := fun r => by
    by_cases hr : r = 0
    · subst hr; rw [zero_pow (by norm_num), zero_pow (by norm_num)]
    · have h12 : r ^ 12 = 1 := ZMod.pow_card_sub_one_eq_one hr
      rw [show (3263442 : ℕ) = 12 * 271953 + 6 by norm_num, pow_add, pow_mul, h12, one_pow, one_mul]
  have hsplit : ∑ k ∈ Finset.range 3263443, ((k : ZMod 13) ^ 3263442) =
      ∑ k ∈ Finset.range 3263442, ((k : ZMod 13) ^ 3263442) := by
    rw [Finset.sum_range_succ, h326, zero_pow (by norm_num), add_zero]
  have hIcc_set : Finset.Ico (1 : ℕ) 3263443 = Finset.Icc (1 : ℕ) 3263442 := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hIcc : ∑ k ∈ Finset.Icc (1 : ℕ) 3263442, ((k : ZMod 13) ^ 3263442) =
      ∑ k ∈ Finset.range 3263442, ((k : ZMod 13) ^ 3263442) := by
    have h0 : ((0 : ℕ) : ZMod 13) ^ 3263442 = 0 := by
      rw [Nat.cast_zero, zero_pow (by norm_num)]
    have hbot := Finset.sum_eq_sum_Ico_succ_bot (by norm_num : 0 < 3263443)
      (fun k : ℕ => ((k : ZMod 13) ^ 3263442))
    rw [h0, zero_add, hIcc_set, Nat.Ico_zero_eq_range] at hbot
    exact hbot.symm.trans hsplit
  rw [hIcc, show (3263442 : ℕ) = 13 * 251034 by norm_num]
  refine sum_range_mul_eq_zero (fun k => (k : ZMod 13) ^ (13 * 251034)) (fun k => by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]) ?_
  have heq : ∑ r ∈ Finset.range 13, ((r : ZMod 13) ^ (13 * 251034)) =
      ∑ r ∈ Finset.range 13, ((r : ZMod 13) ^ 6) :=
    Finset.sum_congr rfl fun r _ => by
      rw [show (13 * 251034 : ℕ) = 3263442 by norm_num]
      exact hpow6 (r : ZMod 13)
  rw [heq]
  exact sum_pow6_zmod13

private lemma a_eq_sum_zmod13 (N : ℕ) (hN : ((2 * N : ℕ) : ZMod 13) = 0) :
    ((a N : ℕ) : ZMod 13) = ∑ k ∈ Finset.Icc (1 : ℕ) (2 * N), ((k : ZMod 13) ^ (2 * N)) := by
  dsimp only [a]
  have hmod : ∀ x : ℕ, ((x % (2 * N) : ℕ) : ZMod 13) = (x : ZMod 13) := fun x => by
    have hd := Nat.div_add_mod x (2 * N)
    have heq := congrArg (Nat.cast (R := ZMod 13)) hd
    rw [Nat.cast_add, Nat.cast_mul, hN, zero_mul, zero_add] at heq
    exact heq
  rw [hmod, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ => Nat.cast_pow k (2 * N)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a182398.main) := by
  intro hmain
  have h5 : a (s 5 / 2) = 1 := hmain 5 (by norm_num)
  have hs5 : 2 * (s 5 / 2) = 3263442 := by
    have h1 : s 1 = 2 := by norm_num [s]
    have h2 : s 2 = 6 := by norm_num [s, h1]
    have h3 : s 3 = 42 := by norm_num [s, h2]
    have h4 : s 4 = 1806 := by norm_num [s, h3]
    have h5s : s 5 = 3263442 := by norm_num [s, h4]
    rw [h5s]
  have h326 : ((3263442 : ℕ) : ZMod 13) = 0 := by
    rw [show (3263442 : ℕ) = 13 * 251034 by norm_num, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have ha := a_eq_sum_zmod13 (s 5 / 2) (by rw [hs5]; exact h326)
  rw [h5, Nat.cast_one, hs5, sum_Icc_zmod13_zero] at ha
  exact zero_ne_one_zmod13 ha.symm
