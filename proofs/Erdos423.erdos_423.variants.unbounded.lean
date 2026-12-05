import FormalConjectures.ErdosProblems.«423»

open Erdos423 Finset Filter

theorem OMA.solution : type_of% @Erdos423.erdos_423.variants.unbounded := fun a ha => by
  refine ha.unbounded_of_infinite_compl ?_
  classical
  by_contra hfin
  obtain ⟨M, hM⟩ := not_forall.1 (mt ha.infinite_compl_of_unbounded hfin)
  have hnd := erdos_423.variants.nondecreasing a ha
  have hbdd (n : ℕ) : a (n + 1) - (n + 1) ≤ M := by
    by_contra! h; apply hM; rw [eventually_atTop]
    exact ⟨n + 1, fun k hk => by have := hnd (n + 1) k (by omega) hk; omega⟩
  obtain ⟨c, N₀, hlin₀⟩ := converges_of_monotone_of_bounded (f := fun n => a (n + 1) - (n + 1))
    (fun _ _ h => hnd _ _ (by omega) (by omega)) hbdd
  let N := N₀ + 3
  have hlin {n} (hn : N ≤ n) : a n = n + c := by
    have := hlin₀ (n - 1) (by omega); rw [show n - 1 + 1 = n by omega] at this
    have := ha.le_apply n (by omega); omega
  let S := ∑ l ∈ Ico 1 N, a l; let z := N + c - 1
  let m := 8 * S + (2 * z + 1) ^ 2 + (N + c) + 10
  let t := 2 ^ m; let P := 2 ^ (2 * m + 1)
  have hmt : 8 * S + (2 * z + 1) ^ 2 + (N + c) + 10 < t := Nat.lt_two_pow_self
  have hP : P = 2 * t ^ 2 := by dsimp [P, t]; rw [pow_succ, two_mul, pow_add, pow_two, mul_comm]
  have hPt : t ≤ P := by nlinarith [Nat.one_le_two_pow (n := m)]
  have hrep := (ha.2.2 (P - c) (by omega)).1
  rw [hlin (by omega), Nat.sub_add_cancel (by omega)] at hrep
  obtain ⟨i, j, hi, hij, -, heq⟩ := hrep
  rw [← Ico_succ_right_eq_Icc] at heq; change P = ∑ l ∈ Ico i (j + 1), a l at heq
  have hj : N ≤ j := by
    by_contra! h
    have := sum_le_sum_of_subset (f := a) (show Ico i (j + 1) ⊆ Ico 1 N from fun l hl => by simp at hl ⊢; omega)
    dsimp [S] at hmt this; omega
  have hsum {k r} (hk : N ≤ k) (hkr : k ≤ r) :
      2 * (∑ l ∈ Ico k r, (a l : ℤ)) = ((r : ℤ) + c - 1) * (r + c) - ((k : ℤ) + c - 1) * (k + c) := by
    induction r, hkr using Nat.le_induction with
    | base => simp
    | succ r hkr ih => rw [sum_Ico_succ_top hkr, hlin (hk.trans hkr)]; push_cast; linarith
  by_cases hNi : N ≤ i
  · have hfacN : (j + 1 - i) * (i + j + 2 * c) = 2 ^ (2 * m + 2) := by
      have hf := hsum hNi (by omega : i ≤ j + 1)
      have : (2 : ℤ) * P = 2 ^ (2 * m + 2) := by dsimp [P]; push_cast; rw [pow_succ', pow_succ']; ring
      rw [show ∑ l ∈ Ico i (j + 1), (a l : ℤ) = P from by exact_mod_cast heq.symm] at hf
      zify [show i ≤ j + 1 by omega]; push_cast at hf ⊢
      linarith [show ((j : ℤ) + 1 + c - 1) * (j + 1 + c) - (i + c - 1) * (i + c) = (j + 1 - i) * (i + j + 2 * c) by ring]
    have ev {d} (hd : 1 < d) (h : d ∣ 2 ^ (2 * m + 2)) : 2 ∣ d := by
      obtain ⟨_ | k, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
      · simp at hd
      · exact ⟨2 ^ k, pow_succ' ..⟩
    have := ev (by omega) ⟨_, hfacN.symm⟩; have := ev (by omega) ⟨_, hfacN.symm.trans (mul_comm _ _)⟩; omega
  · let A := ∑ l ∈ Ico i N, a l
    have hA : A ≤ S := sum_le_sum_of_subset fun l hl => by simp at hl ⊢; omega
    have hsp : A + ∑ l ∈ Ico N (j + 1), a l = P := by
      dsimp [A]; rw [sum_Ico_consecutive _ (by omega) (by omega)]; exact heq.symm
    have hfN : 2 * ∑ l ∈ Ico N (j + 1), a l + z * (z + 1) = (j + c) * (j + c + 1) := by
      have hf := hsum le_rfl (by omega : N ≤ j + 1)
      dsimp [z]; zify [show 1 ≤ N + c by omega]; push_cast at hf ⊢
      linarith [show ((j : ℤ) + 1 + c - 1) * (j + 1 + c) = (j + c) * (j + c + 1) by ring]
    have hsq : (4 * t) ^ 2 + (2 * z + 1) ^ 2 = (2 * (j + c) + 1) ^ 2 + 8 * A := by nlinarith
    rcases lt_or_gt_of_ne (show 4 * t ≠ 2 * (j + c) + 1 by omega) with hlt | hgt
    · have := Nat.pow_le_pow_left (by omega : 4 * t + 1 ≤ 2 * (j + c) + 1) 2; nlinarith
    · have := Nat.pow_le_pow_left (by omega : 2 * (j + c) + 1 ≤ 4 * t - 1) 2
      nlinarith [congrArg (· * (4 * t - 1)) (show 4 * t - 1 + 1 = 4 * t by omega)]
