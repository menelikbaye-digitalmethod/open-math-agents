import OMAStatements.S_oeis_a290844
import Mathlib

/-!
# Reduction of the Erdős–Moser equation to even exponents

The modular part of this reduction is the classical odd-exponent obstruction.  Put
`S(n,k) = ∑ i=1..n i^k`.  Negation permutes the residue classes modulo `n`, so for odd `k`
the residue-class sum satisfies `2S = 0` in `ZMod n`.  On the other hand the Erdős–Moser
equation gives `S = (n+1)^k = 1` in `ZMod n`.  Hence `2 = 0` in `ZMod n`, so `n ∣ 2`.
The remaining cases `n = 1,2` are elementary.

`H1` is exactly the remaining, genuinely difficult even-exponent case.
-/

namespace OMA.R_oeis_a290844_R1

open Finset

/-- The remaining even-exponent case with an even upper limit. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 2 ≤ k → Even k → Even n →
    ∑ i ∈ Finset.Icc 1 n, i ^ k = (n + 1) ^ k → False

/-- The remaining even-exponent case with an odd upper limit. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 2 ≤ k → Even k → Odd n →
    ∑ i ∈ Finset.Icc 1 n, i ^ k = (n + 1) ^ k → False

lemma two_mul_sum_univ_pow_eq_zero (n k : ℕ) [NeZero n] (hk : Odd k) :
    2 * (∑ x : ZMod n, x ^ k) = 0 := by
  classical
  let f : ZMod n → ZMod n := fun x => x ^ k
  have hperm : (∑ x : ZMod n, f x) = ∑ x : ZMod n, f (-x) := by
    refine Fintype.sum_equiv (Equiv.neg (ZMod n)) f (fun x => f (-x)) ?_
    intro x
    simp [f]
  have hnegpow : (∑ x : ZMod n, f (-x)) = -∑ x : ZMod n, f x := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    dsimp [f]
    rw [hk.neg_pow]
  have hself : (∑ x : ZMod n, f x) = -∑ x : ZMod n, f x := hperm.trans hnegpow
  rw [two_mul]
  exact eq_neg_iff_add_eq_zero.mp hself

lemma sum_Icc_mod_eq_univ (n k : ℕ) [NeZero n] (hk : 0 < k) :
    ((∑ i ∈ Finset.Icc 1 n, i ^ k : ℕ) : ZMod n) = ∑ x : ZMod n, x ^ k := by
  let z : ℕ → ZMod n := fun i => (i : ZMod n) ^ k
  have hz0 : z 0 = 0 := by dsimp [z]; simp [zero_pow hk.ne']
  have hzn : z n = 0 := by
    dsimp [z]
    rw [ZMod.natCast_self, zero_pow hk.ne']
  have hshift :
      (∑ i ∈ Finset.range n, z (i + 1)) = ∑ i ∈ Finset.range n, z i := by
    have h1 := Finset.sum_range_succ' z n
    have h2 := Finset.sum_range_succ z n
    rw [hz0, add_zero] at h1
    rw [hzn, add_zero] at h2
    rw [← h1, ← h2]
  have hIcc : (∑ i ∈ Finset.Icc 1 n, z i) = ∑ i ∈ Finset.range n, z (i + 1) := by
    rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) by rfl]
    have h := Finset.sum_Ico_eq_sum_range z 1 (n + 1)
    simpa [Nat.add_comm] using h
  have hcast : ((∑ i ∈ Finset.Icc 1 n, i ^ k : ℕ) : ZMod n) =
      ∑ i ∈ Finset.Icc 1 n, z i := by
    dsimp [z]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp
  calc
    ((∑ i ∈ Finset.Icc 1 n, i ^ k : ℕ) : ZMod n)
        = ∑ i ∈ Finset.Icc 1 n, z i := hcast
    _ = ∑ i ∈ Finset.range n, z (i + 1) := hIcc
    _ = ∑ i ∈ Finset.range n, z i := hshift
    _ = ∑ x : ZMod n, x ^ k := by
      dsimp [z]
      classical
      refine Finset.sum_nbij (fun i : ℕ => (i : ZMod n)) ?_ ?_ ?_ ?_
      · intro i hi
        simp
      · intro i hi j hj hxy
        have hi' := Finset.mem_range.mp hi
        have hj' := Finset.mem_range.mp hj
        rw [ZMod.natCast_eq_natCast_iff'] at hxy
        rwa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hxy
      · intro x _
        refine ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ?_⟩
        exact ZMod.natCast_zmod_val x
      · intro i hi
        rfl

lemma pow_two_add_one_lt_pow_three (k : ℕ) (hk : 2 ≤ k) : 2 ^ k + 1 < 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc
      2 ^ (k + 1) + 1 = 2 * 2 ^ k + 1 := by rw [pow_succ']
      _ < 3 * 3 ^ k := by
        have h2 : 2 * 2 ^ k + 1 < 3 * 2 ^ k + 3 := by nlinarith [pow_pos (by norm_num : 0 < 2) k]
        have h3 : 3 * 2 ^ k + 3 ≤ 3 * (2 ^ k + 1) := by
          have h3eq : 3 * 2 ^ k + 3 = 3 * (2 ^ k + 1) := by ring
          exact le_of_eq h3eq
        have h4 : 3 * (2 ^ k + 1) ≤ 3 * 3 ^ k := Nat.mul_le_mul_left 3 ih.le
        exact h2.trans_le (h3.trans h4)
      _ = 3 ^ (k + 1) := by rw [← pow_succ']

lemma odd_case_impossible (n k : ℕ) (hn : 1 ≤ n) (hk1 : k ≠ 1) (hkodd : Odd k)
    (heq : ∑ i ∈ Finset.Icc 1 n, i ^ k = (n + 1) ^ k) : False := by
  have hkpos : 0 < k := hkodd.pos
  have hnpos : 0 < n := hn
  letI : NeZero n := ⟨hnpos.ne'⟩
  have hmod_sum := sum_Icc_mod_eq_univ n k hkpos
  have htwo := two_mul_sum_univ_pow_eq_zero n k hkodd
  rw [← hmod_sum] at htwo
  have hmod_eq : ((∑ i ∈ Finset.Icc 1 n, i ^ k : ℕ) : ZMod n) = 1 := by
    rw [heq]
    have hbase : ((n + 1 : ℕ) : ZMod n) = 1 := by
      rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    rw [Nat.cast_pow, hbase, one_pow]
  rw [hmod_eq] at htwo
  have h20 : (2 : ZMod n) = 0 := by
    simpa using htwo
  have hndvd : n ∣ 2 := by
    exact (ZMod.natCast_eq_zero_iff 2 n).mp h20
  have hnle : n ≤ 2 := Nat.le_of_dvd (by norm_num) hndvd
  interval_cases n
  · have hkge : 2 ≤ k := by omega
    have hlt : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by norm_num)
    have h1 : (∑ i ∈ Finset.Icc 1 1, i ^ k) = 1 := by simp
    have hk_eq : (1 : ℕ) = 2 ^ k := by
      calc
        (1 : ℕ) = ∑ i ∈ Finset.Icc 1 1, i ^ k := h1.symm
        _ = (1 + 1) ^ k := heq
        _ = 2 ^ k := by norm_num
    omega
  · have hkge : 2 ≤ k := by omega
    have hlt := pow_two_add_one_lt_pow_three k hkge
    have h2 : (∑ i ∈ Finset.Icc 1 2, i ^ k) = 1 + 2 ^ k := by
      rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 1 + 1)]
      simp
    have hk_eq : 1 + 2 ^ k = 3 ^ k := by
      calc
        1 + 2 ^ k = ∑ i ∈ Finset.Icc 1 2, i ^ k := h2.symm
        _ = (2 + 1) ^ k := heq
        _ = 3 ^ k := by norm_num
    omega


lemma two_mul_sum_Icc_id (n : ℕ) :
    2 * (∑ i ∈ Finset.Icc 1 n, i) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    rw [mul_add, ih]
    ring

/-- Reduce the Erdős–Moser conjecture to its even-exponent case. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290844.main := by
  intro hEvenEven hEvenOdd n k hn hk heq
  by_cases hk1 : k = 1
  · subst k
    have hsum2 : 2 * (∑ i ∈ Finset.Icc 1 n, i) = n * (n + 1) :=
      two_mul_sum_Icc_id n
    have heq1 : (∑ i ∈ Finset.Icc 1 n, i) = n + 1 := by
      simpa using heq
    have hdouble : n * (n + 1) = 2 * (n + 1) := by
      have hmul := congrArg (fun x => 2 * x) heq1
      rwa [hsum2] at hmul
    have hcancel : n = 2 := by
      have hpos : 0 < n + 1 := by omega
      exact Nat.mul_right_cancel hpos hdouble
    exact ⟨hcancel, rfl⟩
  · by_cases hkeven : Even k
    · have hk2 : 2 ≤ k := by
        rcases hkeven with ⟨r, hr⟩
        omega
      rcases Nat.even_or_odd n with hnEven | hnOdd
      · exact False.elim (hEvenEven n k hn hk2 hkeven hnEven heq)
      · exact False.elim (hEvenOdd n k hn hk2 hkeven hnOdd heq)
    · have hkodd : Odd k := Nat.not_even_iff_odd.mp hkeven
      exact False.elim (odd_case_impossible n k hn hk1 hkodd heq)

end OMA.R_oeis_a290844_R1
