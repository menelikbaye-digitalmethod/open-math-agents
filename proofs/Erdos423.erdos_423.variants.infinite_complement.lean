import FormalConjectures.ErdosProblems.«423»

open Erdos423 Finset Filter

theorem OMA.solution : type_of% @Erdos423.erdos_423.variants.infinite_complement := by
  intro a ha
  classical
  by_contra hfin
  obtain ⟨M, hM⟩ := not_forall.mp (mt ha.infinite_compl_of_unbounded hfin)
  have hbdd (n : ℕ) : a (n + 1) - (n + 1) ≤ M := by
    by_contra! h; apply hM; rw [eventually_atTop]
    exact ⟨n + 1, fun k hk => by have := erdos_423.variants.nondecreasing a ha (n + 1) k (by omega) hk; omega⟩
  obtain ⟨c, N₀, hlin₀⟩ := converges_of_monotone_of_bounded (f := fun n => a (n + 1) - (n + 1))
    (fun _ _ h => erdos_423.variants.nondecreasing a ha _ _ (by omega) (by omega)) hbdd
  let N := N₀ + 3
  have hlin (n : ℕ) (hn : N ≤ n) : a n = n + c := by
    have := hlin₀ (n - 1) (by omega); rw [show n - 1 + 1 = n by omega] at this
    have := ha.le_apply n (by omega); omega
  let S := ∑ l ∈ Ico 1 N, a l; let z := N + c - 1
  let m := 8 * S + (2 * z + 1) ^ 2 + (N + c) + 10
  let t := 2 ^ m; let P := 2 ^ (2 * m + 1)
  have hmt : m < t := Nat.lt_two_pow_self
  have hP : P = 2 * t ^ 2 := by dsimp [P, t]; rw [pow_succ, two_mul, pow_add, pow_two, mul_comm]
  have hPt : t ≤ P := by nlinarith [Nat.one_le_two_pow (n := m)]
  have hrep := (ha.2.2 (P - c) (by dsimp [m] at hmt; omega)).1
  rw [hlin _ (by dsimp [m] at hmt; omega), Nat.sub_add_cancel (by dsimp [m] at hmt; omega)] at hrep
  obtain ⟨i, j, hi, hij, -, heq⟩ := hrep
  rw [← Ico_succ_right_eq_Icc] at heq
  change P = ∑ l ∈ Ico i (j + 1), a l at heq
  have hj : N ≤ j := by
    by_contra! h
    have := sum_le_sum_of_subset (f := a) (show Ico i (j + 1) ⊆ Ico 1 N from fun l hl => by simp at hl ⊢; omega)
    dsimp [m, S] at hmt this; omega
  have htwice : ∀ i' j', 1 ≤ i' → i' ≤ j' → 2 * (∑ l ∈ Ico i' j', (l + c)) + (i' + c - 1) * (i' + c) = (j' + c - 1) * (j' + c) := by
    intro i' j' hi' hij'
    induction j', hij' using Nat.le_induction with
    | base => simp
    | succ j' hij' ih =>
      rw [sum_Ico_succ_top hij', show j' + 1 + c - 1 = j' + c by omega]
      nlinarith [congrArg (· * (j' + c)) (show j' + c - 1 + 1 = j' + c by omega)]
  have hsum (k : ℕ) (hk : N ≤ k) (hkj : k ≤ j + 1) :
      2 * (∑ l ∈ Ico k (j + 1), a l) + (k + c - 1) * (k + c) = (j + c) * (j + c + 1) := by
    rw [sum_congr rfl fun l hl => hlin l (hk.trans (mem_Ico.mp hl).1)]
    simpa only [show j + 1 + c = j + c + 1 by omega, Nat.add_sub_cancel] using htwice k (j + 1) (by omega) hkj
  by_cases hNi : N ≤ i
  · have hf := hsum i hNi (by omega); rw [← heq] at hf
    have hfac : (j + 1 - i) * (i + j + 2 * c) = 2 ^ (2 * m + 2) := by
      have : 2 * P = 2 ^ (2 * m + 2) := by simp [P, pow_succ, mul_comm]
      nlinarith [congrArg (· * (i + j + 2 * c)) (show j + 1 - i + i = j + 1 by omega),
        congrArg (· * (i + c)) (show i + c - 1 + 1 = i + c by omega)]
    have ev : ∀ {d}, 1 < d → d ∣ 2 ^ (2 * m + 2) → Even d := fun hd hm => by
      obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm
      cases k with
      | zero => simp at hd
      | succ k => exact ⟨2 ^ k, by rw [pow_succ]; omega⟩
    obtain ⟨p, hp⟩ := ev (d := j + 1 - i) (by omega) ⟨_, hfac.symm⟩
    obtain ⟨q, hq⟩ := ev (d := i + j + 2 * c) (by omega) ⟨_, hfac.symm.trans (mul_comm _ _)⟩
    omega
  · let A := ∑ l ∈ Ico i N, a l
    have hA : A ≤ S := sum_le_sum_of_subset fun l hl => by simp at hl ⊢; omega
    have hsp : A + ∑ l ∈ Ico N (j + 1), a l = P := by
      dsimp [A]; rw [sum_Ico_consecutive _ (by omega) (by omega)]; exact heq.symm
    have hf := hsum N le_rfl (by omega)
    change 2 * (∑ l ∈ Ico N (j + 1), a l) + z * (N + c) = (j + c) * (j + c + 1) at hf
    rw [show N + c = z + 1 by dsimp [z]; omega] at hf
    have hsq : (4 * t) ^ 2 + (2 * z + 1) ^ 2 = (2 * (j + c) + 1) ^ 2 + 8 * A := by nlinarith
    dsimp [m] at hmt
    rcases lt_or_gt_of_ne (show 4 * t ≠ 2 * (j + c) + 1 by omega) with hlt | hgt
    · have : (4 * t + 1) ^ 2 ≤ (2 * (j + c) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2; nlinarith
    · have : (2 * (j + c) + 1) ^ 2 ≤ (4 * t - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith [congrArg (· * (4 * t - 1)) (show 4 * t - 1 + 1 = 4 * t by omega)]
