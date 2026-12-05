import OMAStatements.S_mo_445534
import Mathlib

def OMA.vv (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, j => if j % m = 0 then OMA.vv m f (j / m) + 1 else 0

def OMA.pp (m j : ℕ) : ℕ := OMA.vv m 6 j

def OMA.nn (m j : ℕ) : ℕ := j / m ^ (OMA.pp m j) / m

def OMA.rr (m j : ℕ) : ℕ := j / m ^ (OMA.pp m j) % m

theorem OMA.gen (m k : ℕ) (c T : ℕ → ℕ) (N : ℕ)
    (h0 : c 0 = T 0)
    (h : ∀ p n r : ℕ, 1 ≤ r → r < m →
      c (m ^ p * (m * n + r)) = ∑ j ∈ Finset.range (p + k + 1), c (m ^ j * n))
    (cert : ∀ j, j < N → j ≠ 0 →
      (j = m ^ (OMA.pp m j) * (m * OMA.nn m j + OMA.rr m j) ∧ 1 ≤ OMA.rr m j ∧
        OMA.rr m j < m ∧
        (∀ i, i < OMA.pp m j + k + 1 → m ^ i * OMA.nn m j < j) ∧
        T j = ∑ i ∈ Finset.range (OMA.pp m j + k + 1), T (m ^ i * OMA.nn m j))) :
    ∀ j, j < N → c j = T j := by
  intro j
  refine Nat.strong_induction_on j ?_
  intro j ih hj
  by_cases hz : j = 0
  · subst hz; exact h0
  · obtain ⟨e, r1, r2, lt, tv⟩ := cert j hj hz
    calc c j = c (m ^ (OMA.pp m j) * (m * OMA.nn m j + OMA.rr m j)) := congrArg c e
      _ = ∑ i ∈ Finset.range (OMA.pp m j + k + 1), c (m ^ i * OMA.nn m j) := h _ _ _ r1 r2
      _ = ∑ i ∈ Finset.range (OMA.pp m j + k + 1), T (m ^ i * OMA.nn m j) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' := lt i (Finset.mem_range.mp hi)
          exact ih _ hi' (lt_trans hi' hj)
      _ = T j := tv.symm

theorem OMA.fin (m k : ℕ) (c : ℕ → ℕ) (L : List ℕ) (hm : 0 < m)
    (h0 : c 0 = 1)
    (h : ∀ p n r : ℕ, 1 ≤ r → r < m →
      c (m ^ p * (m * n + r)) = ∑ j ∈ Finset.range (p + k + 1), c (m ^ j * n))
    (hL0 : L.getD 0 0 = 1)
    (cert : ∀ j, j < m ^ 4 → j ≠ 0 →
      (j = m ^ (OMA.pp m j) * (m * OMA.nn m j + OMA.rr m j) ∧ 1 ≤ OMA.rr m j ∧
        OMA.rr m j < m ∧
        (∀ i, i < OMA.pp m j + k + 1 → m ^ i * OMA.nn m j < j) ∧
        L.getD j 0 = ∑ i ∈ Finset.range (OMA.pp m j + k + 1), L.getD (m ^ i * OMA.nn m j) 0))
    (hfin : ∀ n, n < 5 → (n + 1) * (∑ j ∈ Finset.range (m ^ n), L.getD j 0) =
        ∑ j ∈ Finset.range (n + 1),
          Nat.choose (n + 1) (j + 1) * Nat.choose (n + 1 + k * (j + 1)) j * (m - 1) ^ j) :
    ∀ n ∈ Finset.range 5,
      ((∑ j ∈ Finset.range (m ^ n), c j : ℕ) : ℚ) =
        (1 / ((n : ℚ) + 1)) *
          ∑ j ∈ Finset.range (n + 1),
            ((Nat.choose (n + 1) (j + 1) * Nat.choose (n + 1 + k * (j + 1)) j * (m - 1) ^ j : ℕ) : ℚ) := by
  intro n hn
  have hn5 : n < 5 := Finset.mem_range.mp hn
  have key := OMA.gen m k c (fun j => L.getD j 0) (m ^ 4) (by rw [h0]; exact hL0.symm) h cert
  have hle : m ^ n ≤ m ^ 4 := Nat.pow_le_pow_right hm (by omega)
  have hs : ∑ j ∈ Finset.range (m ^ n), c j = ∑ j ∈ Finset.range (m ^ n), L.getD j 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    exact key j (lt_of_lt_of_le (Finset.mem_range.mp hj) hle)
  have hN := hfin n hn5
  rw [← hs] at hN
  rw [← Nat.cast_sum, ← hN]
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_445534.main := by
  intro m hm k hk c h0 h
  rw [Finset.mem_Icc] at hm
  rw [Finset.mem_range] at hk
  obtain rfl | rfl | rfl : m = 2 ∨ m = 3 ∨ m = 4 := by omega
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact OMA.fin 2 0 c
        [1, 1, 2, 1, 3, 2, 3, 1, 4, 3, 5, 2, 6, 3, 4, 1]
        (by norm_num) h0 h rfl (by decide +kernel) (by decide +kernel)
    · exact OMA.fin 2 1 c
        [1, 2, 3, 5, 4, 7, 9, 14, 5, 9, 12, 19, 14, 23, 28, 42]
        (by norm_num) h0 h rfl (by decide +kernel) (by decide +kernel)
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact OMA.fin 3 0 c
        [1, 1, 1, 2, 1, 1, 2, 1, 1, 3, 2, 2, 3, 1, 1, 3, 1, 1, 3, 2, 2, 3, 1, 1, 3, 1, 1,
        4, 3, 3, 5, 2, 2, 5, 2, 2, 6, 3, 3, 4, 1, 1, 4, 1, 1, 6, 3, 3, 4, 1, 1, 4, 1, 1,
        4, 3, 3, 5, 2, 2, 5, 2, 2, 6, 3, 3, 4, 1, 1, 4, 1, 1, 6, 3, 3, 4, 1, 1, 4, 1, 1]
        (by norm_num) h0 h rfl (by decide +kernel) (by decide +kernel)
    · exact OMA.fin 3 1 c
        [1, 2, 2, 3, 5, 5, 3, 5, 5, 4, 7, 7, 9, 14, 14, 9, 14, 14, 4, 7, 7, 9, 14, 14, 9,
        14, 14, 5, 9, 9, 12, 19, 19, 12, 19, 19, 14, 23, 23, 28, 42, 42, 28, 42, 42, 14,
        23, 23, 28, 42, 42, 28, 42, 42, 5, 9, 9, 12, 19, 19, 12, 19, 19, 14, 23, 23, 28,
        42, 42, 28, 42, 42, 14, 23, 23, 28, 42, 42, 28, 42, 42]
        (by norm_num) h0 h rfl (by decide +kernel) (by decide +kernel)
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact OMA.fin 4 0 c
        [1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 3, 2, 2, 2, 3, 1, 1, 1, 3, 1, 1,
        1, 3, 1, 1, 1, 3, 2, 2, 2, 3, 1, 1, 1, 3, 1, 1, 1, 3, 1, 1, 1, 3, 2, 2, 2, 3, 1,
        1, 1, 3, 1, 1, 1, 3, 1, 1, 1, 4, 3, 3, 3, 5, 2, 2, 2, 5, 2, 2, 2, 5, 2, 2, 2, 6,
        3, 3, 3, 4, 1, 1, 1, 4, 1, 1, 1, 4, 1, 1, 1, 6, 3, 3, 3, 4, 1, 1, 1, 4, 1, 1, 1,
        4, 1, 1, 1, 6, 3, 3, 3, 4, 1, 1, 1, 4, 1, 1, 1, 4, 1, 1, 1, 4, 3, 3, 3, 5, 2, 2,
        2, 5, 2, 2, 2, 5, 2, 2, 2, 6, 3, 3, 3, 4, 1, 1, 1, 4, 1, 1, 1, 4, 1, 1, 1, 6, 3,
        3, 3, 4, 1, 1, 1, 4, 1, 1, 1, 4, 1, 1, 1, 6, 3, 3, 3, 4, 1, 1, 1, 4, 1, 1, 1, 4,
        1, 1, 1, 4, 3, 3, 3, 5, 2, 2, 2, 5, 2, 2, 2, 5, 2, 2, 2, 6, 3, 3, 3, 4, 1, 1, 1,
        4, 1, 1, 1, 4, 1, 1, 1, 6, 3, 3, 3, 4, 1, 1, 1, 4, 1, 1, 1, 4, 1, 1, 1, 6, 3, 3,
        3, 4, 1, 1, 1, 4, 1, 1, 1, 4, 1, 1, 1]
        (by norm_num) h0 h rfl (by decide +kernel) (by decide +kernel)
    · exact OMA.fin 4 1 c
        [1, 2, 2, 2, 3, 5, 5, 5, 3, 5, 5, 5, 3, 5, 5, 5, 4, 7, 7, 7, 9, 14, 14, 14, 9, 14,
        14, 14, 9, 14, 14, 14, 4, 7, 7, 7, 9, 14, 14, 14, 9, 14, 14, 14, 9, 14, 14, 14, 4,
        7, 7, 7, 9, 14, 14, 14, 9, 14, 14, 14, 9, 14, 14, 14, 5, 9, 9, 9, 12, 19, 19, 19,
        12, 19, 19, 19, 12, 19, 19, 19, 14, 23, 23, 23, 28, 42, 42, 42, 28, 42, 42, 42,
        28, 42, 42, 42, 14, 23, 23, 23, 28, 42, 42, 42, 28, 42, 42, 42, 28, 42, 42, 42,
        14, 23, 23, 23, 28, 42, 42, 42, 28, 42, 42, 42, 28, 42, 42, 42, 5, 9, 9, 9, 12,
        19, 19, 19, 12, 19, 19, 19, 12, 19, 19, 19, 14, 23, 23, 23, 28, 42, 42, 42, 28,
        42, 42, 42, 28, 42, 42, 42, 14, 23, 23, 23, 28, 42, 42, 42, 28, 42, 42, 42, 28,
        42, 42, 42, 14, 23, 23, 23, 28, 42, 42, 42, 28, 42, 42, 42, 28, 42, 42, 42, 5, 9,
        9, 9, 12, 19, 19, 19, 12, 19, 19, 19, 12, 19, 19, 19, 14, 23, 23, 23, 28, 42, 42,
        42, 28, 42, 42, 42, 28, 42, 42, 42, 14, 23, 23, 23, 28, 42, 42, 42, 28, 42, 42,
        42, 28, 42, 42, 42, 14, 23, 23, 23, 28, 42, 42, 42, 28, 42, 42, 42, 28, 42, 42,
        42]
        (by norm_num) h0 h rfl (by decide +kernel) (by decide +kernel)
