import OMAStatements.S_mo_444762
import Mathlib.Order.Interval.Finset.Nat

namespace MO444762

open OMA.S_mo_444762

private def B (k : ℕ) : Finset ℕ := Finset.Ico (Nat.fib (k + 1)) (Nat.fib (k + 2))

private def f (n : ℕ) : ℕ := permutation n - auxiliary n

private def D (k : ℕ) : Finset ℕ := (B k).image f

private lemma fib_eq_add {m : ℕ} (hm : 2 ≤ m) :
    Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := by
  have h : Nat.fib ((m - 2) + 2) = Nat.fib (m - 2) + Nat.fib ((m - 2) + 1) := Nat.fib_add_two
  have h1 : (m - 2) + 2 = m := by omega
  have h2 : (m - 2) + 1 = m - 1 := by omega
  rwa [h1, h2] at h

private lemma le_fib_succ : ∀ k : ℕ, k ≤ Nat.fib (k + 1)
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    have ih : k + 1 ≤ Nat.fib (k + 2) := le_fib_succ (k + 1)
    have hpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
    have hadd : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    change k + 2 ≤ Nat.fib (k + 3)
    omega

private lemma idx_zero : idx 0 = 0 := by
  simp [idx]

private lemma idx_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ idx n :=
  Nat.le_findGreatest (m := 1) hn (by simpa using hn)

private lemma fib_idx_succ_le {n : ℕ} (hn : 1 ≤ n) : Nat.fib (idx n + 1) ≤ n :=
  Nat.findGreatest_spec (P := fun k => Nat.fib (k + 1) ≤ n) (m := 1) hn (by simpa using hn)

private lemma lt_fib_idx_add_two (n : ℕ) : n < Nat.fib (idx n + 2) := by
  by_contra h
  have h' : Nat.fib (idx n + 2) ≤ n := Nat.le_of_not_lt h
  have hle : idx n + 1 ≤ n := le_trans (le_fib_succ (idx n + 1)) h'
  have hge : idx n + 1 ≤ idx n := Nat.le_findGreatest (m := idx n + 1) hle h'
  omega

private lemma mem_B_idx {n : ℕ} (hn : 1 ≤ n) : n ∈ B (idx n) :=
  Finset.mem_Ico.mpr ⟨fib_idx_succ_le hn, lt_fib_idx_add_two n⟩

private lemma idx_eq_of_bounds {k n : ℕ} (hk : 1 ≤ k)
    (h1 : Nat.fib (k + 1) ≤ n) (h2 : n < Nat.fib (k + 2)) : idx n = k := by
  have hk_le_n : k ≤ n := le_trans (le_fib_succ k) h1
  have hge : k ≤ idx n := Nat.le_findGreatest (m := k) hk_le_n h1
  have hn : 1 ≤ n := by
    have hp : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
    omega
  have hle : idx n ≤ k := by
    by_contra hlt
    have hm : k + 2 ≤ idx n + 1 := by omega
    have hfm : Nat.fib (k + 2) ≤ Nat.fib (idx n + 1) := Nat.fib_mono hm
    have hfn : Nat.fib (idx n + 1) ≤ n := fib_idx_succ_le hn
    omega
  omega

private lemma idx_eq_of_mem_B {k n : ℕ} (hk : 1 ≤ k) (hn : n ∈ B k) : idx n = k := by
  rw [B, Finset.mem_Ico] at hn
  exact idx_eq_of_bounds hk hn.1 hn.2

private lemma auxiliary_zero : auxiliary 0 = 0 := by
  rw [auxiliary]; simp

private lemma permutation_zero : permutation 0 = 0 := by
  rw [permutation]; simp

private lemma idx_1 : idx 1 = 1 := idx_eq_of_bounds (by omega) (by decide) (by decide)
private lemma idx_2 : idx 2 = 2 := idx_eq_of_bounds (by omega) (by decide) (by decide)
private lemma idx_3 : idx 3 = 3 := idx_eq_of_bounds (by omega) (by decide) (by decide)
private lemma idx_4 : idx 4 = 3 := idx_eq_of_bounds (by omega) (by decide) (by decide)
private lemma idx_8 : idx 8 = 5 := idx_eq_of_bounds (by omega) (by decide) (by decide)
private lemma idx_9 : idx 9 = 5 := idx_eq_of_bounds (by omega) (by decide) (by decide)

private lemma fib_vals :
    Nat.fib 0 = 0 ∧ Nat.fib 1 = 1 ∧ Nat.fib 2 = 1 ∧ Nat.fib 3 = 2 ∧
    Nat.fib 4 = 3 ∧ Nat.fib 5 = 5 ∧ Nat.fib 6 = 8 ∧ Nat.fib 7 = 13 := by
  decide

private lemma aux_1 : auxiliary 1 = 0 := by
  rw [auxiliary]
  simp [idx_1, fib_vals.1, fib_vals.2.1]

private lemma aux_2 : auxiliary 2 = 1 := by
  rw [auxiliary]
  simp [idx_2, fib_vals.2.1, fib_vals.2.2.1, auxiliary_zero]

private lemma aux_3 : auxiliary 3 = 1 := by
  rw [auxiliary]
  simp [idx_3, fib_vals.2.2.1, fib_vals.2.2.2.1]

private lemma aux_4 : auxiliary 4 = 0 := by
  rw [auxiliary]
  simp [idx_4, fib_vals.2.2.1, fib_vals.2.2.2.1]

private lemma aux_8 : auxiliary 8 = 3 := by
  rw [auxiliary]
  simp [idx_8, fib_vals.2.2.2.2.1, fib_vals.2.2.2.2.2.1]

private lemma aux_9 : auxiliary 9 = 3 := by
  rw [auxiliary]
  simp [idx_9, fib_vals.2.2.2.2.1, fib_vals.2.2.2.2.2.1]

private lemma perm_1 : permutation 1 = 1 := by
  rw [permutation]
  simp [idx_1, fib_vals.2.2.1]

private lemma perm_2 : permutation 2 = 2 := by
  rw [permutation]
  simp [idx_2, fib_vals.2.2.2.1]

private lemma perm_3 : permutation 3 = 3 := by
  rw [permutation]
  simp [idx_3, fib_vals.2.2.2.2.1]

private lemma perm_4 : permutation 4 = 4 := by
  rw [permutation]
  simp [idx_4, fib_vals.2.2.2.2.1, idx_1, perm_1, aux_1]

private lemma perm_8 : permutation 8 = 8 := by
  rw [permutation]
  simp [idx_8, fib_vals.2.2.2.2.2.2.1]

private lemma perm_9 : permutation 9 = 9 := by
  rw [permutation]
  simp [idx_9, fib_vals.2.2.2.2.2.2.1, idx_1, perm_1]

private lemma f_1 : f 1 = 1 := by simp [f, perm_1, aux_1]
private lemma f_2 : f 2 = 1 := by simp [f, perm_2, aux_2]
private lemma f_3 : f 3 = 2 := by simp [f, perm_3, aux_3]
private lemma f_4 : f 4 = 4 := by simp [f, perm_4, aux_4]

private lemma image_add_Ico (a b c : ℕ) :
    (Finset.Ico a b).image (· + c) = Finset.Ico (a + c) (b + c) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - c, ⟨by omega, by omega⟩, by omega⟩

private lemma Ico_union_Ico {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    Finset.Ico a b ∪ Finset.Ico b c = Finset.Ico a c := by
  ext x
  simp only [Finset.mem_union, Finset.mem_Ico]
  omega

private lemma image_add_image_add (S : Finset ℕ) (a b : ℕ) :
    (S.image (· + a)).image (· + b) = S.image (· + (a + b)) := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by omega⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y + a, ⟨y, hy, rfl⟩, by omega⟩

private lemma step_case1 {k s : ℕ} (hk : 4 ≤ k) (hs : s < Nat.fib (k - 2)) :
    auxiliary (s + Nat.fib (k + 1)) = Nat.fib (k - 1) ∧
    permutation (s + Nat.fib (k + 1)) = permutation s + Nat.fib (k + 1) ∧
    auxiliary (s + Nat.fib (k + 1)) ≤ permutation (s + Nat.fib (k + 1)) ∧
    f (s + Nat.fib (k + 1)) = permutation s + Nat.fib k := by
  have hf2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have hf1 : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := fib_eq_add (by omega)
  have hf0 : Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := fib_eq_add (by omega)
  have hfm1 : Nat.fib (k - 1) = Nat.fib (k - 3) + Nat.fib (k - 2) := fib_eq_add (by omega)
  have hp3 : 0 < Nat.fib (k - 3) := Nat.fib_pos.mpr (by omega)
  have hpos1 : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
  have hidx : idx (s + Nat.fib (k + 1)) = k :=
    idx_eq_of_bounds (by omega) (by omega) (by omega)
  have hne : s + Nat.fib (k + 1) ≠ 0 := by omega
  have haux : auxiliary (s + Nat.fib (k + 1)) = Nat.fib (k - 1) := by
    rw [auxiliary]
    simp only [hne, ↓reduceDIte, hidx]
    have hp_eq : s + Nat.fib (k + 1) - Nat.fib k = s + Nat.fib (k - 1) := by omega
    rw [hp_eq]
    have hlt1 : s + Nat.fib (k - 1) < 2 * Nat.fib (k - 1) := by omega
    have hlt2 : s + Nat.fib (k - 1) < Nat.fib k := by omega
    simp [hlt1, hlt2]
  have hperm : permutation (s + Nat.fib (k + 1)) = permutation s + Nat.fib (k + 1) := by
    rw [permutation]
    simp only [hne, ↓reduceDIte, hidx, Nat.add_sub_cancel]
    by_cases hs0 : s = 0
    · subst hs0
      simp [permutation_zero]
    · have hs_pos : 1 ≤ s := by omega
      have hfs : Nat.fib (idx s + 1) ≤ s := fib_idx_succ_le hs_pos
      have ht : idx s + 3 < k := by
        by_contra hge
        have hm : k - 2 ≤ idx s + 1 := by omega
        have hfm : Nat.fib (k - 2) ≤ Nat.fib (idx s + 1) := Nat.fib_mono hm
        omega
      have ht2 : k ≠ idx s + 2 := by omega
      have ht3 : k ≠ idx s + 3 := by omega
      simp only [hs0, ↓reduceIte, if_pos ht, if_neg ht2, if_neg ht3, Nat.zero_add]
      omega
  refine ⟨haux, hperm, ?_, ?_⟩
  · omega
  · simp only [f, haux, hperm]; omega

private lemma step_case2 {k s : ℕ} (hk : 4 ≤ k)
    (hs1 : Nat.fib (k - 2) ≤ s) (hs2 : s < Nat.fib (k - 1))
    (haux_le : auxiliary s ≤ permutation s) (hperm_lt : permutation s < Nat.fib (k - 1)) :
    auxiliary (s + Nat.fib (k + 1)) = Nat.fib k - auxiliary s ∧
    permutation (s + Nat.fib (k + 1)) = f s + (Nat.fib (k - 2) + Nat.fib (k + 1)) ∧
    auxiliary (s + Nat.fib (k + 1)) ≤ permutation (s + Nat.fib (k + 1)) ∧
    f (s + Nat.fib (k + 1)) = permutation s + Nat.fib k := by
  have hf2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have hf1 : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := fib_eq_add (by omega)
  have hf0 : Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := fib_eq_add (by omega)
  have hp2 : 0 < Nat.fib (k - 2) := Nat.fib_pos.mpr (by omega)
  have hpos1 : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
  have hidx : idx (s + Nat.fib (k + 1)) = k :=
    idx_eq_of_bounds (by omega) (by omega) (by omega)
  have hne : s + Nat.fib (k + 1) ≠ 0 := by omega
  have hidxs : idx s = k - 3 := by
    apply idx_eq_of_bounds (by omega)
    · have : (k - 3) + 1 = k - 2 := by omega
      rwa [this]
    · have : (k - 3) + 2 = k - 1 := by omega
      rwa [this]
  have hs0 : s ≠ 0 := by omega
  have haux : auxiliary (s + Nat.fib (k + 1)) = Nat.fib k - auxiliary s := by
    rw [auxiliary]
    simp only [hne, ↓reduceDIte, hidx]
    have hp_eq : s + Nat.fib (k + 1) - Nat.fib k = s + Nat.fib (k - 1) := by omega
    rw [hp_eq]
    have hlt1 : s + Nat.fib (k - 1) < 2 * Nat.fib (k - 1) := by omega
    have hnlt2 : ¬ (s + Nat.fib (k - 1) < Nat.fib k) := by omega
    have hsub : s + Nat.fib (k - 1) - Nat.fib (k - 1) = s := Nat.add_sub_cancel s _
    simp [hlt1, hnlt2, hsub]
  have hperm : permutation (s + Nat.fib (k + 1)) = f s + (Nat.fib (k - 2) + Nat.fib (k + 1)) := by
    rw [permutation]
    simp only [hne, ↓reduceDIte, hidx, Nat.add_sub_cancel, hs0, ↓reduceIte, hidxs]
    have hk2 : k ≠ (k - 3) + 2 := by omega
    have hk3 : k = (k - 3) + 3 := by omega
    have hlt3 : ¬ ((k - 3) + 3 < k) := by omega
    have hft : (k - 3) + 1 = k - 2 := by omega
    simp only [if_neg hk2, if_pos hk3, if_neg hlt3, hft, Nat.zero_add, Nat.add_zero, f]
    omega
  refine ⟨haux, hperm, ?_, ?_⟩
  · omega
  · simp only [f] at hperm ⊢
    rw [haux, hperm]
    omega

private lemma step_case3 {k s : ℕ} (hk : 4 ≤ k)
    (hs1 : Nat.fib (k - 1) ≤ s) (hs2 : s < Nat.fib k) :
    auxiliary (s + Nat.fib (k + 1)) = 0 ∧
    permutation (s + Nat.fib (k + 1)) = f s + Nat.fib (k + 1) ∧
    auxiliary (s + Nat.fib (k + 1)) ≤ permutation (s + Nat.fib (k + 1)) ∧
    f (s + Nat.fib (k + 1)) = f s + Nat.fib (k + 1) := by
  have hf2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have hf1 : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := fib_eq_add (by omega)
  have hp1 : 0 < Nat.fib (k - 1) := Nat.fib_pos.mpr (by omega)
  have hpos1 : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
  have hidx : idx (s + Nat.fib (k + 1)) = k :=
    idx_eq_of_bounds (by omega) (by omega) (by omega)
  have hne : s + Nat.fib (k + 1) ≠ 0 := by omega
  have hidxs : idx s = k - 2 := by
    apply idx_eq_of_bounds (by omega)
    · have : (k - 2) + 1 = k - 1 := by omega
      rwa [this]
    · have : (k - 2) + 2 = k := by omega
      rwa [this]
  have hs0 : s ≠ 0 := by omega
  have haux : auxiliary (s + Nat.fib (k + 1)) = 0 := by
    rw [auxiliary]
    simp only [hne, ↓reduceDIte, hidx]
    have hp_eq : s + Nat.fib (k + 1) - Nat.fib k = s + Nat.fib (k - 1) := by omega
    rw [hp_eq]
    have hnlt : ¬ (s + Nat.fib (k - 1) < 2 * Nat.fib (k - 1)) := by omega
    simp [hnlt]
  have hperm : permutation (s + Nat.fib (k + 1)) = f s + Nat.fib (k + 1) := by
    rw [permutation]
    simp only [hne, ↓reduceDIte, hidx, Nat.add_sub_cancel, hs0, ↓reduceIte, hidxs]
    have hk2 : k = (k - 2) + 2 := by omega
    have hk3 : k ≠ (k - 2) + 3 := by omega
    have hlt3 : ¬ ((k - 2) + 3 < k) := by omega
    simp only [if_pos hk2, if_neg hk3, if_neg hlt3, Nat.add_zero, f]
    omega
  refine ⟨haux, hperm, ?_, ?_⟩
  · omega
  · simp only [f, haux, hperm]; omega

private lemma image_perm_Ico_zero : ∀ m : ℕ, 1 ≤ m →
    (∀ j, 1 ≤ j → j < m → (B j).image permutation = B j) →
    (Finset.Ico 0 (Nat.fib (m + 1))).image permutation = Finset.Ico 0 (Nat.fib (m + 1))
  | 0, hm, _ => by omega
  | 1, _, _ => by
    have h1 : Finset.Ico 0 (Nat.fib 2) = {0} := by decide
    rw [h1, Finset.image_singleton, permutation_zero]
  | m + 2, _, hB => by
    have hsplit : Finset.Ico 0 (Nat.fib (m + 3)) =
        Finset.Ico 0 (Nat.fib (m + 2)) ∪ B (m + 1) := by
      rw [B]
      exact (Ico_union_Ico (Nat.zero_le _) (Nat.fib_mono (by omega))).symm
    rw [hsplit, Finset.image_union]
    have ih := image_perm_Ico_zero (m + 1) (by omega) (fun j hj1 hj2 => hB j hj1 (by omega))
    rw [ih, hB (m + 1) (by omega) (by omega)]

private def P (k : ℕ) : Prop :=
  (∀ n ∈ B k, auxiliary n ≤ permutation n) ∧
  ((B k).image permutation = B k) ∧
  (3 ≤ k → D k = Finset.Ico (Nat.fib k) (Nat.fib (k + 1)) ∪
      (D (k - 2)).image (· + Nat.fib (k + 1))) ∧
  (2 ≤ k → D k ∪ (D (k - 1)).image (· + Nat.fib k) =
      Finset.Ico (Nat.fib k) (Nat.fib (k + 2)))

private lemma B_1 : B 1 = {1} := by decide
private lemma B_2 : B 2 = {2} := by decide
private lemma B_3 : B 3 = {3, 4} := by decide

private lemma D_1 : D 1 = {1} := by
  simp [D, B_1, f_1]

private lemma D_2 : D 2 = {1} := by
  simp [D, B_2, f_2]

private lemma D_3 : D 3 = {2, 4} := by
  simp [D, B_3, f_3, f_4]

private lemma main_ind : ∀ k : ℕ, 1 ≤ k → P k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    match k with
    | 0 => omega
    | 1 =>
      refine ⟨?_, ?_, fun h => by omega, fun h => by omega⟩
      · intro n hn
        rw [B_1, Finset.mem_singleton] at hn
        subst hn; simp [aux_1, perm_1]
      · rw [B_1, Finset.image_singleton, perm_1]
    | 2 =>
      refine ⟨?_, ?_, fun h => by omega, ?_⟩
      · intro n hn
        rw [B_2, Finset.mem_singleton] at hn
        subst hn; simp [aux_2, perm_2]
      · rw [B_2, Finset.image_singleton, perm_2]
      · intro _
        rw [D_2, D_1, fib_vals.2.2.1, fib_vals.2.2.2.2.1]
        decide
    | 3 =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro n hn
        rw [B_3] at hn
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl <;> simp [aux_3, perm_3, aux_4, perm_4]
      · rw [B_3]
        simp [perm_3, perm_4]
      · intro _
        rw [D_3, D_1, fib_vals.2.2.2.1, fib_vals.2.2.2.2.1]
        decide
      · intro _
        rw [D_3, D_2, fib_vals.2.2.2.1, fib_vals.2.2.2.2.2.1]
        decide
    | k + 4 =>
      set m := k + 4
      have hm4 : 4 ≤ m := by omega
      have hf2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
      have hf1 : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := fib_eq_add (by omega)
      have hf0 : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := fib_eq_add (by omega)
      have hle_2_1 : Nat.fib (m - 2) ≤ Nat.fib (m - 1) := Nat.fib_mono (by omega)
      have hle_1_0 : Nat.fib (m - 1) ≤ Nat.fib m := Nat.fib_mono (by omega)
      have hBm3 : B (m - 3) = Finset.Ico (Nat.fib (m - 2)) (Nat.fib (m - 1)) := by
        rw [B]
        have h1 : (m - 3) + 1 = m - 2 := by omega
        have h2 : (m - 3) + 2 = m - 1 := by omega
        rw [h1, h2]
      have hBm2 : B (m - 2) = Finset.Ico (Nat.fib (m - 1)) (Nat.fib m) := by
        rw [B]
        have h1 : (m - 2) + 1 = m - 1 := by omega
        have h2 : (m - 2) + 2 = m := by omega
        rw [h1, h2]
      let T1 := Finset.Ico 0 (Nat.fib (m - 2))
      let T2 := B (m - 3)
      let T3 := B (m - 2)
      let S1 := T1.image (· + Nat.fib (m + 1))
      let S2 := T2.image (· + Nat.fib (m + 1))
      let S3 := T3.image (· + Nat.fib (m + 1))
      have hT_union : T1 ∪ T2 ∪ T3 = Finset.Ico 0 (Nat.fib m) := by
        dsimp [T1, T2, T3]
        rw [hBm3, hBm2, Ico_union_Ico (Nat.zero_le _) hle_2_1,
          Ico_union_Ico (Nat.zero_le _) hle_1_0]
      have hB_split : B m = S1 ∪ S2 ∪ S3 := by
        dsimp [S1, S2, S3]
        rw [← Finset.image_union, ← Finset.image_union, hT_union, image_add_Ico, B]
        simp [hf2]
      have hIH_m3 : P (m - 3) := ih (m - 3) (by omega) (by omega)
      have hIH_m2 : P (m - 2) := ih (m - 2) (by omega) (by omega)
      have hIH_m1 : P (m - 1) := ih (m - 1) (by omega) (by omega)
      have hT1_perm : T1.image permutation = T1 := by
        have h := image_perm_Ico_zero (m - 3) (by omega)
          (fun j hj1 hj2 => (ih j (by omega) hj1).2.1)
        have hm31 : (m - 3) + 1 = m - 2 := by omega
        rwa [hm31] at h
      have hcase2_of_mem : ∀ s ∈ T2,
          auxiliary (s + Nat.fib (m + 1)) = Nat.fib m - auxiliary s ∧
          permutation (s + Nat.fib (m + 1)) = f s + (Nat.fib (m - 2) + Nat.fib (m + 1)) ∧
          auxiliary (s + Nat.fib (m + 1)) ≤ permutation (s + Nat.fib (m + 1)) ∧
          f (s + Nat.fib (m + 1)) = permutation s + Nat.fib m := by
        intro s hs
        have hs_ico : Nat.fib (m - 2) ≤ s ∧ s < Nat.fib (m - 1) := by
          have := hs
          dsimp [T2] at this
          rwa [hBm3, Finset.mem_Ico] at this
        have hperm_mem : permutation s ∈ B (m - 3) := by
          rw [← hIH_m3.2.1]
          exact Finset.mem_image_of_mem permutation hs
        have hperm_lt : permutation s < Nat.fib (m - 1) := by
          rw [hBm3, Finset.mem_Ico] at hperm_mem
          exact hperm_mem.2
        exact step_case2 hm4 hs_ico.1 hs_ico.2 (hIH_m3.1 s hs) hperm_lt
      have hPart1 : ∀ n ∈ B m, auxiliary n ≤ permutation n := by
        intro n hn
        rw [hB_split] at hn
        simp only [Finset.mem_union] at hn
        rcases hn with (hn | hn) | hn
        · rcases Finset.mem_image.mp hn with ⟨s, hs, rfl⟩
          exact (step_case1 hm4 (Finset.mem_Ico.mp hs).2).2.2.1
        · rcases Finset.mem_image.mp hn with ⟨s, hs, rfl⟩
          exact (hcase2_of_mem s hs).2.2.1
        · rcases Finset.mem_image.mp hn with ⟨s, hs, rfl⟩
          have hs_ico : Nat.fib (m - 1) ≤ s ∧ s < Nat.fib m := by
            dsimp [T3] at hs
            rwa [hBm2, Finset.mem_Ico] at hs
          exact (step_case3 hm4 hs_ico.1 hs_ico.2).2.2.1
      have hS1_perm : S1.image permutation =
          Finset.Ico (Nat.fib (m + 1)) (Nat.fib (m - 2) + Nat.fib (m + 1)) := by
        dsimp [S1]
        rw [Finset.image_image]
        have hcongr : T1.image (permutation ∘ (· + Nat.fib (m + 1))) =
            T1.image ((· + Nat.fib (m + 1)) ∘ permutation) := by
          apply Finset.image_congr
          intro s hs
          exact (step_case1 hm4 (Finset.mem_Ico.mp hs).2).2.1
        rw [hcongr, ← Finset.image_image, hT1_perm, image_add_Ico, Nat.zero_add]
      have hS2_perm : S2.image permutation =
          ((D (m - 3)).image (· + Nat.fib (m - 2))).image (· + Nat.fib (m + 1)) := by
        dsimp [S2]
        rw [Finset.image_image]
        have hcongr : T2.image (permutation ∘ (· + Nat.fib (m + 1))) =
            T2.image ((· + (Nat.fib (m - 2) + Nat.fib (m + 1))) ∘ f) := by
          apply Finset.image_congr
          intro s hs
          exact (hcase2_of_mem s hs).2.1
        rw [hcongr, ← Finset.image_image, ← image_add_image_add]
        rfl
      have hS3_perm : S3.image permutation = (D (m - 2)).image (· + Nat.fib (m + 1)) := by
        dsimp [S3]
        rw [Finset.image_image]
        have hcongr : T3.image (permutation ∘ (· + Nat.fib (m + 1))) =
            T3.image ((· + Nat.fib (m + 1)) ∘ f) := by
          apply Finset.image_congr
          intro s hs
          have hs_ico : Nat.fib (m - 1) ≤ s ∧ s < Nat.fib m := by
            have hs' : s ∈ B (m - 2) := hs
            rwa [hBm2, Finset.mem_Ico] at hs'
          exact (step_case3 hm4 hs_ico.1 hs_ico.2).2.1
        rw [hcongr, ← Finset.image_image]
        rfl
      have hD_pair : D (m - 2) ∪ (D (m - 3)).image (· + Nat.fib (m - 2)) =
          Finset.Ico (Nat.fib (m - 2)) (Nat.fib m) := by
        have h := hIH_m2.2.2.2 (by omega)
        have h1 : (m - 2) - 1 = m - 3 := by omega
        have h2 : (m - 2) + 2 = m := by omega
        rwa [h1, h2] at h
      have hPart2 : (B m).image permutation = B m := by
        calc
          (B m).image permutation = (S1 ∪ S2 ∪ S3).image permutation := by rw [hB_split]
          _ = Finset.Ico (Nat.fib (m + 1)) (Nat.fib (m - 2) + Nat.fib (m + 1)) ∪
              (D (m - 2) ∪ (D (m - 3)).image (· + Nat.fib (m - 2))).image
                (· + Nat.fib (m + 1)) := by
            rw [Finset.image_union, Finset.image_union, hS1_perm, hS2_perm, hS3_perm,
              Finset.union_assoc, ← Finset.image_union, Finset.union_comm ((D (m - 3)).image _)]
          _ = B m := by
            rw [hD_pair, image_add_Ico, Ico_union_Ico (by omega) (by omega), B, hf2]
      have hS1_f : S1.image f = Finset.Ico (Nat.fib m) (Nat.fib (m - 2) + Nat.fib m) := by
        dsimp [S1]
        rw [Finset.image_image]
        have hcongr : T1.image (f ∘ (· + Nat.fib (m + 1))) =
            T1.image ((· + Nat.fib m) ∘ permutation) := by
          apply Finset.image_congr
          intro s hs
          exact (step_case1 hm4 (Finset.mem_Ico.mp hs).2).2.2.2
        rw [hcongr, ← Finset.image_image, hT1_perm, image_add_Ico, Nat.zero_add]
      have hS2_f : S2.image f = Finset.Ico (Nat.fib (m - 2) + Nat.fib m) (Nat.fib (m + 1)) := by
        dsimp [S2]
        rw [Finset.image_image]
        have hcongr : T2.image (f ∘ (· + Nat.fib (m + 1))) =
            T2.image ((· + Nat.fib m) ∘ permutation) := by
          apply Finset.image_congr
          intro s hs
          exact (hcase2_of_mem s hs).2.2.2
        rw [hcongr, ← Finset.image_image]
        dsimp [T2]
        rw [hIH_m3.2.1, hBm3, image_add_Ico, hf1]
      have hS3_f : S3.image f = (D (m - 2)).image (· + Nat.fib (m + 1)) := by
        dsimp [S3]
        rw [Finset.image_image]
        have hcongr : T3.image (f ∘ (· + Nat.fib (m + 1))) =
            T3.image ((· + Nat.fib (m + 1)) ∘ f) := by
          apply Finset.image_congr
          intro s hs
          have hs_ico : Nat.fib (m - 1) ≤ s ∧ s < Nat.fib m := by
            have hs' : s ∈ B (m - 2) := hs
            rwa [hBm2, Finset.mem_Ico] at hs'
          exact (step_case3 hm4 hs_ico.1 hs_ico.2).2.2.2
        rw [hcongr, ← Finset.image_image]
        rfl
      have hPart3_eq : D m = Finset.Ico (Nat.fib m) (Nat.fib (m + 1)) ∪
          (D (m - 2)).image (· + Nat.fib (m + 1)) := by
        rw [D, hB_split, Finset.image_union, Finset.image_union,
          hS1_f, hS2_f, hS3_f, Ico_union_Ico (by omega) (by omega)]
      have hPart4_eq : D m ∪ (D (m - 1)).image (· + Nat.fib m) =
          Finset.Ico (Nat.fib m) (Nat.fib (m + 2)) := by
        have hDm1 : D (m - 1) = Finset.Ico (Nat.fib (m - 1)) (Nat.fib m) ∪
            (D (m - 3)).image (· + Nat.fib m) := by
          have h := hIH_m1.2.2.1 (by omega)
          have h1 : (m - 1) + 1 = m := by omega
          have h2 : (m - 1) - 2 = m - 3 := by omega
          rwa [h1, h2] at h
        have hshift : (D (m - 1)).image (· + Nat.fib m) =
            Finset.Ico (Nat.fib (m + 1)) (Nat.fib (m - 2) + Nat.fib (m + 1)) ∪
            ((D (m - 3)).image (· + Nat.fib (m - 2))).image (· + Nat.fib (m + 1)) := by
          rw [hDm1, Finset.image_union, image_add_Ico, image_add_image_add, image_add_image_add]
          have heq : Nat.fib m + Nat.fib m = Nat.fib (m - 2) + Nat.fib (m + 1) := by omega
          rw [← hf1, heq]
        rw [hPart3_eq, hshift]
        have hrearr :
            (Finset.Ico (Nat.fib m) (Nat.fib (m + 1)) ∪
              (D (m - 2)).image (· + Nat.fib (m + 1))) ∪
            (Finset.Ico (Nat.fib (m + 1)) (Nat.fib (m - 2) + Nat.fib (m + 1)) ∪
              ((D (m - 3)).image (· + Nat.fib (m - 2))).image (· + Nat.fib (m + 1))) =
            (Finset.Ico (Nat.fib m) (Nat.fib (m + 1)) ∪
              Finset.Ico (Nat.fib (m + 1)) (Nat.fib (m - 2) + Nat.fib (m + 1))) ∪
            ((D (m - 2)).image (· + Nat.fib (m + 1)) ∪
              ((D (m - 3)).image (· + Nat.fib (m - 2))).image (· + Nat.fib (m + 1))) := by
          ac_rfl
        rw [hrearr, ← Finset.image_union, hD_pair, image_add_Ico,
          Ico_union_Ico (Nat.fib_mono (by omega)) (by omega),
          Ico_union_Ico (by omega) (by omega), hf2]
      exact ⟨hPart1, hPart2, fun _ => hPart3_eq, fun _ => hPart4_eq⟩

private lemma aux_le_perm (n : ℕ) : auxiliary n ≤ permutation n := by
  by_cases hn : n = 0
  · subst hn; simp [auxiliary_zero, permutation_zero]
  · exact (main_ind (idx n) (idx_pos (by omega))).1 n (mem_B_idx (by omega))

private lemma perm_bijective : Function.Bijective permutation := by
  constructor
  · intro x y hxy
    by_cases hx : x = 0
    · subst hx
      rw [permutation_zero] at hxy
      by_contra hy
      have hmem : permutation y ∈ B (idx y) := by
        rw [← (main_ind (idx y) (idx_pos (by omega))).2.1]
        exact Finset.mem_image_of_mem permutation (mem_B_idx (by omega))
      rw [← hxy, B, Finset.mem_Ico] at hmem
      have hpos : 0 < Nat.fib (idx y + 1) := Nat.fib_pos.mpr (by omega)
      omega
    · by_cases hy : y = 0
      · subst hy
        rw [permutation_zero] at hxy
        have hmem : permutation x ∈ B (idx x) := by
          rw [← (main_ind (idx x) (idx_pos (by omega))).2.1]
          exact Finset.mem_image_of_mem permutation (mem_B_idx (by omega))
        rw [hxy, B, Finset.mem_Ico] at hmem
        have hpos : 0 < Nat.fib (idx x + 1) := Nat.fib_pos.mpr (by omega)
        omega
      · have hx1 : 1 ≤ x := by omega
        have hy1 : 1 ≤ y := by omega
        have hpx : permutation x ∈ B (idx x) := by
          rw [← (main_ind (idx x) (idx_pos hx1)).2.1]
          exact Finset.mem_image_of_mem permutation (mem_B_idx hx1)
        have hpy : permutation y ∈ B (idx y) := by
          rw [← (main_ind (idx y) (idx_pos hy1)).2.1]
          exact Finset.mem_image_of_mem permutation (mem_B_idx hy1)
        have hidx_eq : idx x = idx y := by
          have h1 := idx_eq_of_mem_B (idx_pos hx1) hpx
          have h2 := idx_eq_of_mem_B (idx_pos hy1) hpy
          rw [hxy] at h1
          omega
        have hinj : Set.InjOn permutation (B (idx x)) := by
          apply Finset.injOn_of_card_image_eq
          rw [(main_ind (idx x) (idx_pos hx1)).2.1]
        have hy_mem : y ∈ B (idx x) := by
          rw [hidx_eq]
          exact mem_B_idx hy1
        exact hinj (mem_B_idx hx1) hy_mem hxy
  · intro y
    by_cases hy : y = 0
    · exact ⟨0, by rw [hy, permutation_zero]⟩
    · have hmem : y ∈ (B (idx y)).image permutation := by
        rw [(main_ind (idx y) (idx_pos (by omega))).2.1]
        exact mem_B_idx (by omega)
      rcases Finset.mem_image.mp hmem with ⟨x, _, hxy⟩
      exact ⟨x, hxy⟩

private def swap89 (n : ℕ) : ℕ :=
  if n = 8 then 9 else if n = 9 then 8 else n

private lemma swap89_involutive : Function.Involutive swap89 := by
  intro n
  unfold swap89
  split_ifs <;> omega

private lemma swap89_eq_zero_iff (n : ℕ) : swap89 n = 0 ↔ n = 0 := by
  by_cases h8 : n = 8
  · subst h8; decide
  · by_cases h9 : n = 9
    · subst h9; decide
    · simp [swap89, h8, h9]

private lemma idx_swap89 (n : ℕ) : idx (swap89 n) = idx n := by
  unfold swap89
  split_ifs with h8 h9
  · subst h8; rw [idx_9, idx_8]
  · subst h9; rw [idx_8, idx_9]
  · rfl

private lemma aux_swap89 (n : ℕ) : auxiliary (swap89 n) = auxiliary n := by
  unfold swap89
  split_ifs with h8 h9
  · subst h8; rw [aux_9, aux_8]
  · subst h9; rw [aux_8, aux_9]
  · rfl

private def sigma (n : ℕ) : ℕ :=
  if n = 0 then 0 else
  let k := idx n
  let r := Nat.fib (k + 1)
  r + swap89 (n - r)

private lemma swap89_lt_fib {k s : ℕ} (hs : s < Nat.fib k) : swap89 s < Nat.fib k := by
  unfold swap89
  split_ifs with h8 h9
  · subst h8
    have hk7 : 7 ≤ k := by
      by_contra hlt
      have hm : Nat.fib k ≤ Nat.fib 6 := Nat.fib_mono (by omega)
      rw [fib_vals.2.2.2.2.2.2.1] at hm
      omega
    have hm : Nat.fib 7 ≤ Nat.fib k := Nat.fib_mono hk7
    rw [fib_vals.2.2.2.2.2.2.2] at hm
    omega
  · subst h9; omega
  · exact hs

private lemma sigma_props {n : ℕ} (hn : n ≠ 0) :
    sigma n ≠ 0 ∧
    idx (sigma n) = idx n ∧
    sigma n - Nat.fib (idx n + 1) = swap89 (n - Nat.fib (idx n + 1)) := by
  have hn1 : 1 ≤ n := by omega
  have hk1 : 1 ≤ idx n := idx_pos hn1
  have hr_le : Nat.fib (idx n + 1) ≤ n := fib_idx_succ_le hn1
  have hlt : n < Nat.fib (idx n + 2) := lt_fib_idx_add_two n
  have hf2 : Nat.fib (idx n + 2) = Nat.fib (idx n) + Nat.fib (idx n + 1) := Nat.fib_add_two
  have hs_lt : n - Nat.fib (idx n + 1) < Nat.fib (idx n) := by omega
  have hsw_lt : swap89 (n - Nat.fib (idx n + 1)) < Nat.fib (idx n) := swap89_lt_fib hs_lt
  have hsig : sigma n = Nat.fib (idx n + 1) + swap89 (n - Nat.fib (idx n + 1)) := by
    simp [sigma, hn]
  have hpos : 0 < Nat.fib (idx n + 1) := Nat.fib_pos.mpr (by omega)
  have hne : sigma n ≠ 0 := by omega
  have hidx : idx (sigma n) = idx n := by
    rw [hsig]
    exact idx_eq_of_bounds hk1 (by omega) (by omega)
  have hsub : sigma n - Nat.fib (idx n + 1) = swap89 (n - Nat.fib (idx n + 1)) := by
    rw [hsig]
    omega
  exact ⟨hne, hidx, hsub⟩

private lemma sigma_involutive : Function.Involutive sigma := by
  intro n
  by_cases hn : n = 0
  · subst hn; simp [sigma]
  · obtain ⟨hne, hidx, hsub⟩ := sigma_props hn
    have hr_le : Nat.fib (idx n + 1) ≤ n := fib_idx_succ_le (by omega)
    have h1 : sigma (sigma n) =
        Nat.fib (idx (sigma n) + 1) + swap89 (sigma n - Nat.fib (idx (sigma n) + 1)) := by
      conv_lhs => rw [sigma]
      simp only [hne, ↓reduceIte]
    rw [h1, hidx, hsub, swap89_involutive]
    omega

private lemma second_admissible :
    ∃ c : ℕ → ℕ, Function.Bijective c ∧ c ≠ permutation ∧
      ∃ d : ℕ → ℕ, Function.Bijective d ∧ ∀ n : ℕ, (d n : ℤ) = transform c n := by
  refine ⟨fun n => permutation (swap89 n), perm_bijective.comp swap89_involutive.bijective, ?_,
    fun n => permutation (sigma n), perm_bijective.comp sigma_involutive.bijective, ?_⟩
  · intro heq
    have h8 := congrFun heq 8
    have hsw : swap89 8 = 9 := by decide
    rw [hsw, perm_9, perm_8] at h8
    omega
  · intro n
    by_cases hn : n = 0
    · subst hn
      simp [sigma, permutation_zero, transform]
    · obtain ⟨hne, hidx, hsub⟩ := sigma_props hn
      dsimp only
      conv_lhs => rw [permutation]
      conv_rhs => rw [transform]
      simp only [hne, hn, ↓reduceDIte, ↓reduceIte, hidx, hsub]
      set k := idx n
      set r := Nat.fib (k + 1)
      set s := n - r
      have hsw0 : (swap89 s = 0) ↔ (s = 0) := swap89_eq_zero_iff s
      have hsw_idx : idx (swap89 s) = idx s := idx_swap89 s
      have hsw_aux : auxiliary (swap89 s) = auxiliary s := aux_swap89 s
      have hle : auxiliary (swap89 s) ≤ permutation (swap89 s) := aux_le_perm (swap89 s)
      rw [hsw_aux] at hle
      rw [hsw_idx, hsw_aux]
      have hcast_v : ((permutation (swap89 s) - auxiliary s : ℕ) : ℤ) =
          (permutation (swap89 s) : ℤ) - (auxiliary s : ℤ) := Nat.cast_sub hle
      by_cases hs0 : s = 0
      · have hsws0 : swap89 s = 0 := hsw0.mpr hs0
        rw [hsws0, hs0]
        simp
      · have hsws0 : swap89 s ≠ 0 := fun h => hs0 (hsw0.mp h)
        simp only [hs0, hsws0, ↓reduceIte]
        split_ifs <;> push_cast [hcast_v] <;> omega

end MO444762

theorem OMA.solution : type_of% @OMA.S_mo_444762.main :=
  ⟨MO444762.perm_bijective, MO444762.second_admissible⟩
