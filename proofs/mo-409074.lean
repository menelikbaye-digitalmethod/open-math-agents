import OMAStatements.S_mo_409074
import Mathlib

open OMA.S_mo_409074

namespace M1_409074

lemma sum_le_ofDigits (L : List ℕ) : L.sum ≤ Nat.ofDigits 10 L := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Nat.ofDigits_cons]; omega

lemma ofDigits_eq_zero (L : List ℕ) (h : L.sum = 0) : Nat.ofDigits 10 L = 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.sum_cons] at h
    simp [Nat.ofDigits_cons, ih (by omega)]; omega

lemma ofDigits_mod3 (L : List ℕ) : Nat.ofDigits 10 L % 3 = L.sum % 3 := by
  have := Nat.ofDigits_modEq 10 3 L
  rw [show (10 : ℕ) % 3 = 1 by norm_num, Nat.ofDigits_one] at this
  exact this

lemma digitsUpTo_succ (n : ℕ) : digitsUpTo (n + 1) = digitsUpTo n ++ Nat.digits 10 (n + 1) := by
  simp [digitsUpTo, List.range'_concat, Nat.add_comm]

lemma sum_mod (n : ℕ) : (digitsUpTo n).sum % 3 = if n % 3 = 1 then 1 else 0 := by
  induction n with
  | zero => simp [digitsUpTo]
  | succ n ih =>
    have h := Nat.modEq_three_digits_sum (n + 1)
    unfold Nat.ModEq at h
    rw [digitsUpTo_succ, List.sum_append]
    split_ifs at ih ⊢ <;> omega

lemma sum_ge (n : ℕ) : n ≤ (digitsUpTo n).sum := by
  induction n with
  | zero => simp [digitsUpTo]
  | succ n ih =>
    rw [digitsUpTo_succ, List.sum_append]
    have : 1 ≤ (Nat.digits 10 (n + 1)).sum := by
      by_contra h0
      have := ofDigits_eq_zero _ (by omega : (Nat.digits 10 (n + 1)).sum = 0)
      rw [Nat.ofDigits_digits] at this
      omega
    omega

lemma partA : ∀ n : ℕ, n % 3 ≠ 1 → ∀ m ∈ S n, ¬ m.Prime := by
  rintro n hn m ⟨L, hL, rfl⟩ hp
  have hs : L.sum = (digitsUpTo n).sum := hL.sum_eq
  have h3 : 3 ∣ Nat.ofDigits 10 L := by
    have := sum_mod n
    rw [if_neg hn] at this
    have := ofDigits_mod3 L
    omega
  have hm3 : Nat.ofDigits 10 L = 3 := ((hp.eq_one_or_self_of_dvd 3 h3).resolve_left (by norm_num)).symm
  have hle := sum_le_ofDigits L
  have hge := sum_ge n
  have hn3 : n ≤ 3 := by omega
  have hc : n = 0 ∨ n = 2 ∨ n = 3 := by omega
  rcases hc with rfl | rfl | rfl
  · rw [show digitsUpTo 0 = [] by decide, List.perm_nil] at hL
    subst hL; simp at hm3
  · rw [show digitsUpTo 2 = [1, 2] by decide, ← List.mem_permutations] at hL
    simp [List.permutations, List.permutationsAux, List.permutationsAux.rec] at hL
    rcases hL with rfl | rfl <;> simp [Nat.ofDigits] at hm3
  · rw [show digitsUpTo 3 = [1, 2, 3] by decide] at hs
    simp at hs; omega

lemma S4 : S 4 = ↑(((digitsUpTo 4).permutations.map (Nat.ofDigits 10)).toFinset) := by
  ext m
  simp only [S, Finset.mem_coe, List.mem_toFinset, List.mem_map, List.mem_permutations]
  constructor
  · rintro ⟨L, hL, rfl⟩; exact ⟨L, hL, rfl⟩
  · rintro ⟨L, hL, rfl⟩; exact ⟨L, hL, rfl⟩

lemma partB : {m | m ∈ S 4 ∧ m.Prime}.ncard = 4 := by
  rw [S4]
  have : {m | m ∈ (↑(((digitsUpTo 4).permutations.map (Nat.ofDigits 10)).toFinset) : Set ℕ) ∧ m.Prime}
      = ↑((((digitsUpTo 4).permutations.map (Nat.ofDigits 10)).toFinset).filter Nat.Prime) := by
    ext m; simp
  rw [this, Set.ncard_coe_finset, show digitsUpTo 4 = [1, 2, 3, 4] by decide]
  simp only [List.permutations, List.permutationsAux, List.permutationsAux.rec]
  norm_num [Finset.filter_insert, Finset.filter_singleton, Nat.ofDigits_cons, Nat.ofDigits_nil]

end M1_409074

theorem OMA.solution : type_of% @OMA.S_mo_409074.main :=
  ⟨M1_409074.partA, M1_409074.partB⟩
