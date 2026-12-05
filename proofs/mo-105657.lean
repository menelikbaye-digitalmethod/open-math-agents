import OMAStatements.S_mo_105657
import Mathlib

open Finset
open OMA.S_mo_105657

private theorem bell_zero (n : ℕ) : rBell 0 n = n.bell := by
  unfold rBell
  rw [Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have hk' : k < n := by have := mem_range.mp hk; omega
    simp [show n - k ≠ 0 by omega]
  · simp

private theorem bell_one (n : ℕ) : rBell 1 n = (n + 1).bell := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
  push_cast
  simp only [rBell, Nat.cast_one, one_pow, mul_one]
  calc
    _ = ∑ k ∈ range (n + 1), (n.choose (n - k) : ℤ) * (n - (n - k)).bell := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n := by have := mem_range.mp hk; omega
      rw [Nat.sub_sub_self hk', Nat.choose_symm hk']
    _ = _ := by
      simpa using (Finset.sum_range_reflect
        (fun k => (n.choose k : ℤ) * (n - k).bell) (n + 1))

private theorem second_of_first
    (h : ∀ r n : ℕ, rBell r n =
      ∑ k ∈ range (n + 1), (n.choose k : ℤ) * (-1 : ℤ) ^ (n - k) * rBell (r + 1) k) :
    ∀ n : ℕ, (n.bell : ℤ) =
      ∑ k ∈ range (n + 1), (n.choose k : ℤ) * (-1 : ℤ) ^ (n - k) * ((k + 1).bell : ℤ) := by
  intro n
  simpa only [bell_zero, zero_add, bell_one] using h 0 n

private theorem inner (n j : ℕ) (hj : j ≤ n) (r : ℤ) :
    (∑ k ∈ Ico j (n + 1), (n.choose k : ℤ) * (k.choose j : ℤ) *
      (-1 : ℤ) ^ (n - k) * (r + 1) ^ (k - j)) = (n.choose j : ℤ) * r ^ (n - j) := by
  have aux (d : ℕ) : (∑ k ∈ range (d + 1), (d.choose k : ℤ) *
      (-1 : ℤ) ^ (d - k) * (r + 1) ^ k) = r ^ d := by
    have hh := add_pow (r + 1) (-1 : ℤ) d
    have he : (r + 1 + -1 : ℤ) = r := by ring
    rw [he] at hh
    rw [hh]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [Finset.sum_Ico_eq_sum_range]
  rw [← aux (n - j), Finset.mul_sum]
  have hlen : n + 1 - j = (n - j) + 1 := by omega
  rw [hlen]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n - j := by have := mem_range.mp hk; omega
  have hchoose := Nat.choose_mul (n := n) (k := j + k) (s := j) (by omega)
  simp only [Nat.add_sub_cancel_left] at hchoose
  have hc : (n.choose (j + k) : ℤ) * ((j + k).choose j : ℤ) =
      (n.choose j : ℤ) * ((n - j).choose k : ℤ) := by exact_mod_cast hchoose
  have hsub : n - (j + k) = n - j - k := by omega
  simp only [Nat.add_sub_cancel_left, hsub]
  rw [hc]
  ring

private theorem first (r n : ℕ) : rBell r n =
    ∑ k ∈ range (n + 1), (n.choose k : ℤ) * (-1 : ℤ) ^ (n - k) * rBell (r + 1) k := by
  unfold rBell
  simp only [Nat.cast_add, Nat.cast_one, mul_sum]
  calc
    _ = ∑ j ∈ Ico 0 (n + 1), ∑ k ∈ Ico j (n + 1),
        ((n.choose k : ℤ) * (k.choose j : ℤ) * (-1 : ℤ) ^ (n - k) *
          ((r : ℤ) + 1) ^ (k - j)) * (j.bell : ℤ) := by
      rw [Nat.Ico_zero_eq_range]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ n := by have := mem_range.mp hj; omega
      rw [← inner n j hj' (r : ℤ), Finset.sum_mul]
    _ = ∑ k ∈ Ico 0 (n + 1), ∑ j ∈ Ico 0 (k + 1),
        ((n.choose k : ℤ) * (k.choose j : ℤ) * (-1 : ℤ) ^ (n - k) *
          ((r : ℤ) + 1) ^ (k - j)) * (j.bell : ℤ) :=
      Finset.sum_Ico_Ico_comm 0 (n + 1) _
    _ = _ := by
      simp only [Nat.Ico_zero_eq_range]
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro j hj
      ring

theorem OMA.solution : type_of% @OMA.S_mo_105657.main := by
  exact ⟨first, second_of_first first⟩