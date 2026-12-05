import OMAStatements.S_mo_86224
import Mathlib

open OMA.S_mo_86224

def mo86224_C (n : ℕ) : ℕ :=
  [0, 0, 1, 2, 5, 7, 11, 15, 20, 25, 31, 38, 45, 53, 62, 71, 81, 91, 103, 114, 127, 140, 154,
    168, 183, 198, 215, 232, 249, 267, 286, 305, 325, 346, 367, 389, 412, 435, 459, 484, 509].getD n 0

def mo86224_F (n c : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (2 * n + 1),
    if ((a - n) + (n - a)) * ((a - n) + (n - a)) ≤ c then
      2 * min (Nat.sqrt (c - ((a - n) + (n - a)) * ((a - n) + (n - a)))) n + 1 else 0

theorem mo86224_Cnat : ∀ n < 41, mo86224_C n * 3141593 ≤ n ^ 2 * 1000000 ∧
    n ^ 2 * 1000000 < (mo86224_C n + 1) * 3141592 := by decide

theorem mo86224_final : ∀ n < 41, 1 ≤ n →
    (mo86224_F n (mo86224_C n) = n ^ 2 ↔ n ∈ [1, 3, 9, 11, 35]) := by decide +kernel

theorem mo86224_abs (a n : ℕ) : ((a : ℤ) - n) ^ 2 = (((a - n) + (n - a) : ℕ) : ℤ) ^ 2 := by
  rcases le_total a n with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]

theorem mo86224_row (n e : ℕ) :
    ((Finset.range (2 * n + 1)).filter (fun b : ℕ => ((b : ℤ) - n) ^ 2 ≤ e)).card =
      2 * min (Nat.sqrt e) n + 1 := by
  set m := min (Nat.sqrt e) n with hm
  have h : (Finset.range (2 * n + 1)).filter (fun b : ℕ => ((b : ℤ) - n) ^ 2 ≤ e) =
      Finset.Icc (n - m) (n + m) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    rw [mo86224_abs]
    have key : (((b - n) + (n - b) : ℕ) : ℤ) ^ 2 ≤ e ↔ (b - n) + (n - b) ≤ Nat.sqrt e := by
      rw [Nat.le_sqrt']
      constructor <;> intro hh
      · exact_mod_cast hh
      · exact_mod_cast hh
    rw [key]
    have hm1 : m ≤ n := min_le_right _ _
    constructor
    · rintro ⟨h1, h2⟩
      have : (b - n) + (n - b) ≤ m := le_min h2 (by omega)
      omega
    · rintro ⟨h1, h2⟩
      have h3 : m ≤ Nat.sqrt e := min_le_left _ _
      constructor <;> omega
  rw [h, Nat.card_Icc]
  have : m ≤ n := min_le_right _ _
  omega

theorem mo86224_cnt (n c : ℕ) :
    ((Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter
      (fun p : ℕ × ℕ => (((p.1 : ℤ) - n) ^ 2 + ((p.2 : ℤ) - n) ^ 2 : ℤ) ≤ c)).card =
      mo86224_F n c := by
  rw [Finset.card_filter, Finset.sum_product]
  unfold mo86224_F
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.card_filter]
  dsimp only
  set k := (a - n) + (n - a) with hk
  simp only [mo86224_abs a n, ← hk]
  split_ifs with hkc
  · rw [← mo86224_row n (c - k * k)]
    congr 1
    apply Finset.filter_congr
    intro b _
    push_cast [Nat.cast_sub hkc]
    constructor <;> intro hh <;> nlinarith
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b _ hb
    apply hkc
    have : ((k : ℤ)) ^ 2 ≤ c := by nlinarith [sq_nonneg ((b : ℤ) - n)]
    have : ((k * k : ℕ) : ℤ) ≤ c := by push_cast; nlinarith
    exact_mod_cast this

theorem OMA.solution : type_of% @OMA.S_mo_86224.main := by
  intro n h1 h2
  have hb := mo86224_Cnat n (by omega)
  have hpts : pts n = mo86224_F n (mo86224_C n) := by
    rw [← mo86224_cnt]
    unfold pts
    congr 1
    apply Finset.filter_congr
    intro p _
    set D : ℤ := ((p.1 : ℤ) - n) ^ 2 + ((p.2 : ℤ) - n) ^ 2 with hD
    have hlo := Real.pi_gt_d6
    have hhi := Real.pi_lt_d6
    have hb1 : ((mo86224_C n : ℕ) : ℝ) * 3141593 ≤ (n : ℝ) ^ 2 * 1000000 := by exact_mod_cast hb.1
    have hb2 : (n : ℝ) ^ 2 * 1000000 < ((mo86224_C n : ℕ) + 1 : ℝ) * 3141592 := by exact_mod_cast hb.2
    have hC0 : (0 : ℝ) ≤ (mo86224_C n : ℕ) := Nat.cast_nonneg _
    constructor
    · intro hh
      by_contra hc
      push Not at hc
      have hc' : ((mo86224_C n : ℕ) : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast hc
      have : Real.pi * ((mo86224_C n : ℕ) + 1 : ℝ) ≤ Real.pi * (D : ℝ) :=
        mul_le_mul_of_nonneg_left hc' Real.pi_pos.le
      nlinarith
    · intro hh
      have hh' : (D : ℝ) ≤ ((mo86224_C n : ℕ) : ℝ) := by exact_mod_cast hh
      have : Real.pi * (D : ℝ) ≤ Real.pi * ((mo86224_C n : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hh' Real.pi_pos.le
      nlinarith
  rw [hpts]
  exact mo86224_final n (by omega) h1
