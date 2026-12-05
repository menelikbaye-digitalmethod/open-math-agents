import OMAStatements.S_mo_510424
import Mathlib

namespace OMA.W216

open Finset

theorem le_choose_of (n j : ℕ) (h1 : 1 ≤ j) (h2 : j + 1 ≤ n) : n ≤ n.choose j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.choose_succ_succ']
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp
    · have := ih j h (by omega)
      have := Nat.choose_pos (n := n) (k := j + 1) (by omega)
      omega

theorem big (N k : ℕ) (hN : 5 ≤ N) (h1 : 2 ≤ k) (h2 : k + 2 ≤ N) : N + 1 < N.choose k := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.choose_succ_succ']
  have := le_choose_of n j (by omega) (by omega)
  have := le_choose_of n (j + 1) (by omega) (by omega)
  omega

theorem pow_big (n : ℕ) (hn : 5 ≤ n) : 4 * n + 4 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

theorem even_eq_odd (N : ℕ) (hN : N ≠ 0) :
    (∑ i ∈ range (N + 1), if i % 2 = 0 then N.choose i else 0) =
      ∑ i ∈ range (N + 1), if i % 2 = 1 then N.choose i else 0 := by
  have h := Int.alternating_sum_range_choose_of_ne hN
  have h2 : (∑ m ∈ range (N + 1), ((-1) ^ m * N.choose m : ℤ)) =
      ((∑ i ∈ range (N + 1), if i % 2 = 0 then N.choose i else 0 : ℕ) : ℤ) -
      ((∑ i ∈ range (N + 1), if i % 2 = 1 then N.choose i else 0 : ℕ) : ℤ) := by
    push_cast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' i
    · have : (2 * q) % 2 = 0 := by omega
      simp [this, pow_mul]
    · have : (2 * q + 1) % 2 = 1 := by omega
      simp [this, pow_succ, pow_mul]
  omega

theorem even_add_odd (N : ℕ) :
    (∑ i ∈ range (N + 1), if i % 2 = 0 then N.choose i else 0) +
      (∑ i ∈ range (N + 1), if i % 2 = 1 then N.choose i else 0) = 2 ^ N := by
  rw [← sum_add_distrib, ← Nat.sum_range_choose]
  refine sum_congr rfl fun i _ => ?_
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]

theorem sumA (M : ℕ) :
    4 * (∑ i ∈ range (2 * M + 5 + 1),
      if i % 2 = 0 ∧ 2 ≤ i ∧ i + 3 ≤ 2 * M + 5 then (2 * M + 5).choose i else 0) >
      2 ^ (2 * M + 5) := by
  set N := 2 * M + 5 with hNdef
  have hE := even_eq_odd N (by omega)
  have hS := even_add_odd N
  have hp := pow_big N (by omega)
  have hle : (∑ i ∈ range (N + 1), if i % 2 = 0 then N.choose i else 0) ≤
      ∑ i ∈ range (N + 1), ((if i % 2 = 0 ∧ 2 ≤ i ∧ i + 3 ≤ N then N.choose i else 0) +
        (if i = 0 then 1 else 0) + (if i = N - 1 then N else 0)) := by
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    by_cases hc : i % 2 = 0 ∧ 2 ≤ i ∧ i + 3 ≤ N
    · simp only [hc, if_true, and_self]; split_ifs <;> omega
    · by_cases he : i % 2 = 0
      · rw [if_pos he, if_neg hc]
        have : i = 0 ∨ i = N - 1 := by omega
        rcases this with h | h
        · subst h; simp
        · have hN1 : N - 1 = 2 * M + 4 := by omega
          rw [if_pos h, h, hN1, hNdef, Nat.choose_succ_self_right]
          omega
      · rw [if_neg he]; exact Nat.zero_le _
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq'] at hle
  simp only [mem_range] at hle
  rw [if_pos (by omega), if_pos (by omega)] at hle
  omega

theorem sumB (M : ℕ) :
    4 * (∑ i ∈ range (2 * M + 5 + 1),
      if i % 2 = 0 ∧ 2 ≤ i ∧ i + 3 ≤ 2 * M + 5 then (2 * M + 5).choose (i + 1) else 0) >
      2 ^ (2 * M + 5) := by
  set N := 2 * M + 5 with hNdef
  have hE := even_eq_odd N (by omega)
  have hS := even_add_odd N
  have hp := pow_big N (by omega)
  have hle : (∑ i ∈ range N, if (i + 1) % 2 = 1 then N.choose (i + 1) else 0) ≤
      ∑ i ∈ range N, ((if i % 2 = 0 ∧ 2 ≤ i ∧ i + 3 ≤ N then N.choose (i + 1) else 0) +
        (if i = 0 then N else 0) + (if i = N - 1 then 1 else 0)) := by
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    by_cases hc : i % 2 = 0 ∧ 2 ≤ i ∧ i + 3 ≤ N
    · simp only [hc, if_true, and_self]; split_ifs <;> omega
    · by_cases he : (i + 1) % 2 = 1
      · rw [if_pos he, if_neg hc]
        have : i = 0 ∨ i = N - 1 := by omega
        rcases this with h | h
        · subst h; simp
        · have hN1 : i + 1 = N := by omega
          rw [if_pos h, hN1, Nat.choose_self]
          omega
      · rw [if_neg he]; exact Nat.zero_le _
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq'] at hle
  simp only [mem_range] at hle
  rw [if_pos (by omega), if_pos (by omega)] at hle
  have hO : (∑ i ∈ range (N + 1), if i % 2 = 1 then N.choose i else 0) =
      ∑ i ∈ range N, if (i + 1) % 2 = 1 then N.choose (i + 1) else 0 := by
    rw [sum_range_succ']; simp
  have hB : (∑ i ∈ range (N + 1),
      if i % 2 = 0 ∧ 2 ≤ i ∧ i + 3 ≤ N then N.choose (i + 1) else 0) =
      ∑ i ∈ range N, if i % 2 = 0 ∧ 2 ≤ i ∧ i + 3 ≤ N then N.choose (i + 1) else 0 := by
    rw [sum_range_succ]; simp
  rw [hB]
  omega

end OMA.W216

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_510424.main := by
  refine ⟨1 / 4, 2, by norm_num, by norm_num, ?_⟩
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨a + 1, ?_, by omega⟩
  set M := a + 1
  set N := 2 * M + 5 with hNdef
  refine ⟨by omega, N, N + 1, by omega, by omega, ?_⟩
  let f : Fin (N + 1) → Fin (N + 1) := fun k =>
    ⟨if k.val % 2 = 0 then k.val + 1 else k.val - 1, by
      have := k.isLt; split_ifs <;> omega⟩
  have hf : Function.Involutive f := by
    intro k; apply Fin.ext; simp only [f]; split_ifs <;> omega
  let P : ℕ → Prop := fun i => i % 2 = 0 ∧ 2 ≤ i ∧ i + 3 ≤ N
  let K : Finset (Fin (N + 1)) := univ.filter (fun k => P k.val)
  refine ⟨hf.toPerm f, K, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro k hk hk2
    rw [Finset.mem_image] at hk2
    obtain ⟨b, hb, hbk⟩ := hk2
    simp only [K, P, mem_filter, mem_univ, true_and] at hk hb
    have := congrArg Fin.val hbk
    simp only [Function.Involutive.coe_toPerm, f] at this
    split_ifs at this <;> omega
  · have hval : ∀ k ∈ K, ((hf.toPerm f) k).val = k.val + 1 := by
      intro k hk
      simp only [K, P, mem_filter, mem_univ, true_and] at hk
      simp only [Function.Involutive.coe_toPerm, f]
      rw [if_pos hk.1]
    have hA : (∑ k ∈ K, N.choose k.val) =
        ∑ i ∈ range (N + 1), if P i then N.choose i else 0 := by
      rw [Finset.sum_filter]
      exact Fin.sum_univ_eq_sum_range (fun i => if P i then N.choose i else 0) (N + 1)
    have hB : (∑ k ∈ K.image (hf.toPerm f), N.choose k.val) =
        ∑ i ∈ range (N + 1), if P i then N.choose (i + 1) else 0 := by
      rw [Finset.sum_image (fun x _ y _ h => (hf.toPerm f).injective h)]
      rw [Finset.sum_congr rfl (fun k hk => by rw [hval k hk])]
      rw [Finset.sum_filter]
      exact Fin.sum_univ_eq_sum_range (fun i => if P i then N.choose (i + 1) else 0) (N + 1)
    have h1 := OMA.W216.sumA M
    have h2 := OMA.W216.sumB M
    rw [← hA] at h1
    rw [← hB] at h2
    have hpos : (0 : ℝ) < 2 ^ N := by positivity
    refine lt_min ?_ ?_
    · unfold OMA.S_mo_510424.mass
      rw [lt_div_iff₀ hpos]
      have : (4 : ℝ) * ((∑ k ∈ K, N.choose k.val : ℕ) : ℝ) > ((2 ^ N : ℕ) : ℝ) := by
        exact_mod_cast h1
      push_cast at this
      linarith
    · unfold OMA.S_mo_510424.mass
      rw [lt_div_iff₀ hpos]
      have : (4 : ℝ) * ((∑ k ∈ K.image (hf.toPerm f), N.choose k.val : ℕ) : ℝ) >
          ((2 ^ N : ℕ) : ℝ) := by
        exact_mod_cast h2
      push_cast at this
      linarith
  · intro k hk
    have hk' := hk
    simp only [K, P, mem_filter, mem_univ, true_and] at hk'
    have hv : ((hf.toPerm f) k).val = k.val + 1 := by
      simp only [Function.Involutive.coe_toPerm, f]
      rw [if_pos hk'.1]
    refine ⟨OMA.W216.big N k.val (by omega) hk'.2.1 (by omega), ?_, ?_, -1, -1,
      by norm_num, by norm_num, by norm_num, ?_⟩
    · rw [hv]; exact OMA.W216.big N (k.val + 1) (by omega) (by omega) (by omega)
    · rw [hv]; push_cast; norm_num
    · have h1 : (0 : ℝ) ≤ (OMA.S_mo_510424.remainder N k.val M (N + 1) : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤
          (OMA.S_mo_510424.remainder N ((hf.toPerm f) k).val M (N + 1) : ℝ) := Nat.cast_nonneg _
      push_cast
      linarith
