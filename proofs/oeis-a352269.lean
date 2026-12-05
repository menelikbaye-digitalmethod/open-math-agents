import OMAStatements.S_oeis_a352269
import Mathlib

namespace A352269Aux

lemma sum_consec (a j : ℕ) : ∑ i ∈ Finset.range (2 * j + 1), (a + i) = (2 * j + 1) * (a + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ring

lemma exists_iff (n j : ℕ) :
    (∃ a ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range (2 * j + 1), (a + i) = n) ↔
      ((2 * j + 1) ∣ n ∧ (j + 1) * (2 * j + 1) ≤ n) := by
  constructor
  · rintro ⟨a, ha, h⟩
    rw [Finset.mem_Icc] at ha
    rw [sum_consec] at h
    refine ⟨⟨a + j, h.symm⟩, ?_⟩
    rw [← h, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  · rintro ⟨⟨c, hc⟩, hle⟩
    subst hc
    have hcj : j + 1 ≤ c := by
      rw [mul_comm] at hle
      exact Nat.le_of_mul_le_mul_left hle (by omega)
    refine ⟨c - j, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      refine ⟨by omega, ?_⟩
      calc c - j ≤ c := Nat.sub_le _ _
        _ = 1 * c := (one_mul c).symm
        _ ≤ (2 * j + 1) * c := Nat.mul_le_mul_right _ (by omega)
    · rw [sum_consec, show c - j + j = c by omega]

open OMA.S_oeis_a352269 in
lemma mem_row (n j : ℕ) : j + 1 ≤ A351846 n ↔ (j + 1) * (2 * j + 1) ≤ n := by
  unfold A351846
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h1 : (j + 1) * 4 ≤ Nat.sqrt (8 * n + 1) + 1 ↔ 4 * j + 3 ≤ Nat.sqrt (8 * n + 1) := by omega
  rw [h1, Nat.le_sqrt]
  constructor <;> intro h <;> nlinarith

open OMA.S_oeis_a352269 in
lemma le_tri (n j : ℕ) : 2 * j + 1 ≤ A003056 n ↔ (j + 1) * (2 * j + 1) ≤ n := by
  unfold A003056
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have hs : 1 ≤ Nat.sqrt (8 * n + 1) := by
    rw [Nat.le_sqrt]; omega
  have h1 : (2 * j + 1) * 2 ≤ Nat.sqrt (8 * n + 1) - 1 ↔ 4 * j + 3 ≤ Nat.sqrt (8 * n + 1) := by
    omega
  rw [h1, Nat.le_sqrt]
  constructor <;> intro h <;> nlinarith

end A352269Aux

open OMA.S_oeis_a352269 A352269Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a352269.main := by
  intro n hn
  have hL : ∑ k ∈ Finset.Icc 1 (A351846 n), T n k =
      ∑ k ∈ (Finset.Icc 1 (A351846 n)).filter (fun k => (2 * k - 1) ∣ n), (2 * k - 1) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hrow := (mem_row n j).mp hk.2
    unfold T
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    by_cases hd : (2 * j + 1) ∣ n
    · rw [if_pos ((exists_iff n j).mpr ⟨hd, hrow⟩), if_pos hd]
    · rw [if_neg (fun h => hd ((exists_iff n j).mp h).1), if_neg hd]
  rw [hL]
  unfold A341309
  apply Finset.sum_nbij' (fun k => 2 * k - 1) (fun d => (d + 1) / 2)
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hk2⟩, hd⟩ := hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at hd ⊢
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hd, by omega⟩, ⟨j, by ring⟩, (le_tri n j).mpr ((mem_row n j).mp hk2)⟩
  · intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, -⟩, ⟨j, rfl⟩, hle⟩ := hd
    rw [Finset.mem_filter, Finset.mem_Icc, show (2 * j + 1 + 1) / 2 = j + 1 by omega]
    refine ⟨⟨by omega, (mem_row n j).mpr ((le_tri n j).mp hle)⟩, ?_⟩
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    exact hdn
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    show (2 * k - 1 + 1) / 2 = k
    omega
  · intro d hd
    rw [Finset.mem_filter] at hd
    obtain ⟨-, ⟨j, rfl⟩, -⟩ := hd
    show 2 * ((2 * j + 1 + 1) / 2) - 1 = 2 * j + 1
    omega
  · intro k hk
    rfl
