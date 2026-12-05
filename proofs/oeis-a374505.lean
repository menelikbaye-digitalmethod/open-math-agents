import OMAStatements.S_oeis_a374505
import Mathlib

/-! Disproof: 30 axis-parallel unit squares fit in a circle of diameter 7 (coordinates below, in
half-units, found by a computer search and checked exactly), while every row arrangement of the
statement holds at most 29 = A374505(7). This is the remark of Andrew Howroyd in the entry. -/

namespace OMA.R8A374505

open OMA.S_oeis_a374505

theorem row_le {x M : ℕ} {y : ℝ}
    (hfit : x ≠ 0 → (x : ℝ) ^ 2 + y ^ 2 ≤ 49 ∧ (x : ℝ) ^ 2 + (y + 2) ^ 2 ≤ 49)
    (hM : ∀ z : ℝ, (M : ℝ) + 1 ≤ z → z ^ 2 + y ^ 2 ≤ 49 → z ^ 2 + (y + 2) ^ 2 ≤ 49 → False) :
    x ≤ M := by
  by_contra hc
  push_neg at hc
  have hx : x ≠ 0 := by omega
  obtain ⟨h1, h2⟩ := hfit hx
  have hc' : (M : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hc
  exact hM x hc' h1 h2

theorem fit_at (t : ℝ) (c : Fin (2 * 7 + 1) → ℕ) (h : RowsFit 7 t c) (i : Fin (2 * 7 + 1)) :
    c i ≠ 0 → ((c i : ℕ) : ℝ) ^ 2 + (t + 2 * ((i.val : ℝ) - 7)) ^ 2 ≤ 49 ∧
      ((c i : ℕ) : ℝ) ^ 2 + (t + 2 * ((i.val : ℝ) - 7) + 2) ^ 2 ≤ 49 := by
  intro hi
  have := h i hi
  norm_num at this
  norm_num
  exact this

theorem bound (t : ℝ) (c : Fin (2 * 7 + 1) → ℕ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : RowsFit 7 t c) : ∑ i, c i ≤ 29 := by
  obtain ⟨ht0, ht1⟩ := ht
  have F := fit_at t c h
  have b0 : c 0 ≤ 0 := row_le (F 0) (fun z hz h1 h2 => by norm_num at h1 h2; nlinarith)
  have b1 : c 1 ≤ 0 := row_le (F 1) (fun z hz h1 h2 => by norm_num at h1 h2; nlinarith)
  have b2 : c 2 ≤ 0 := row_le (F 2) (fun z hz h1 h2 => by norm_num at h1 h2; nlinarith)
  have b3 : c 3 ≤ 0 := row_le (F 3) (fun z hz h1 h2 => by norm_num at h1 h2; nlinarith)
  have b4 : c 4 ≤ 4 := row_le (F 4) (fun z hz h1 h2 => by norm_num at h1 h2 hz; nlinarith)
  have b5 : c 5 ≤ 6 := row_le (F 5) (fun z hz h1 h2 => by norm_num at h1 h2 hz; nlinarith)
  have b6 : c 6 ≤ 6 := row_le (F 6) (fun z hz h1 h2 => by norm_num at h1 h2 hz; nlinarith)
  have b7 : c 7 ≤ 6 := row_le (F 7) (fun z hz h1 h2 => by norm_num at h1 h2 hz; nlinarith)
  have b8 : c 8 ≤ 5 := row_le (F 8) (fun z hz h1 h2 => by norm_num at h1 h2 hz; nlinarith)
  have b9 : c 9 ≤ 3 := row_le (F 9) (fun z hz h1 h2 => by norm_num at h1 h2 hz; nlinarith)
  have b10 : c 10 ≤ 0 := row_le (F 10) (fun z hz h1 h2 => by norm_num at h1 h2; nlinarith)
  have b11 : c 11 ≤ 0 := row_le (F 11) (fun z hz h1 h2 => by norm_num at h1 h2; nlinarith)
  have b12 : c 12 ≤ 0 := row_le (F 12) (fun z hz h1 h2 => by norm_num at h1 h2; nlinarith)
  have b13 : c 13 ≤ 0 := row_le (F 13) (fun z hz h1 h2 => by norm_num at h1 h2; nlinarith)
  have b14 : c 14 ≤ 0 := row_le (F 14) (fun z hz h1 h2 => by norm_num at h1 h2; nlinarith)
  have joint : c 5 ≤ 5 ∨ c 9 ≤ 2 := by
    by_contra hj
    push_neg at hj
    have h5 := F 5 (by omega)
    have h9 := F 9 (by omega)
    norm_num at h5 h9
    have e5 : (6 : ℝ) ≤ (c 5 : ℝ) := by exact_mod_cast hj.1
    have e9 : (3 : ℝ) ≤ (c 9 : ℝ) := by exact_mod_cast hj.2
    have q5 : (t - 4) ^ 2 ≤ 13 := by nlinarith [h5.1]
    have q9 : (t + 6) ^ 2 ≤ 40 := by nlinarith [h9.2]
    by_cases hs : t ≤ 7 / 20
    · nlinarith
    · nlinarith
  rcases joint with j | j
  · have hb : ∀ i : Fin (2 * 7 + 1), c i ≤ (![0, 0, 0, 0, 4, 5, 6, 6, 5, 3, 0, 0, 0, 0, 0] : Fin 15 → ℕ) i := by
      intro i
      fin_cases i
      all_goals first
        | exact b0
        | exact b1
        | exact b2
        | exact b3
        | exact b4
        | exact j
        | exact b6
        | exact b7
        | exact b8
        | exact b9
        | exact b10
        | exact b11
        | exact b12
        | exact b13
        | exact b14
    calc ∑ i, c i ≤ ∑ i : Fin (2 * 7 + 1), (![0, 0, 0, 0, 4, 5, 6, 6, 5, 3, 0, 0, 0, 0, 0] : Fin 15 → ℕ) i :=
          Finset.sum_le_sum (fun i _ => hb i)
      _ = 29 := by decide
  · have hb : ∀ i : Fin (2 * 7 + 1), c i ≤ (![0, 0, 0, 0, 4, 6, 6, 6, 5, 2, 0, 0, 0, 0, 0] : Fin 15 → ℕ) i := by
      intro i
      fin_cases i
      all_goals first
        | exact b0
        | exact b1
        | exact b2
        | exact b3
        | exact b4
        | exact b5
        | exact b6
        | exact b7
        | exact b8
        | exact j
        | exact b10
        | exact b11
        | exact b12
        | exact b13
        | exact b14
    calc ∑ i, c i ≤ ∑ i : Fin (2 * 7 + 1), (![0, 0, 0, 0, 4, 6, 6, 6, 5, 2, 0, 0, 0, 0, 0] : Fin 15 → ℕ) i :=
          Finset.sum_le_sum (fun i _ => hb i)
      _ = 29 := by decide

/-- Centers of the 30 squares, in units of 1/1000 half-unit. -/
def U : Fin 30 → ℤ := ![4844, -3873, 5267, 2843, -5242, -1172, 4380, -3176, 839, -5856, 188, 2250, -1181, -3212, 2839, 244, -1169, 833, 832, 5733, -3257, 1082, -1762, -5358, 2371, -1173, 3211, -3226, -1846, 3170]

def V : Fin 30 → ℤ := ![-2830, 3919, 1298, -4837, -2144, -3536, 3423, -4606, -5619, -139, 3122, 5188, 1004, -596, -2830, 5823, -5608, -3192, -1051, -808, 1408, 977, 5422, 1890, 3184, -1320, 1178, -2602, 3416, -826]

set_option maxRecDepth 100000 in
theorem hdisk : ∀ i : Fin 30, (|U i| + 1000) ^ 2 + (|V i| + 1000) ^ 2 ≤ 49 * 1000 ^ 2 := by
  decide

set_option maxRecDepth 100000 in
theorem hsep : ∀ i j : Fin 30, i ≠ j → 2000 ≤ |U i - U j| ∨ 2000 ≤ |V i - V j| := by
  decide

noncomputable def pts : Fin 30 → ℝ × ℝ := fun i => ((U i : ℝ) / 1000, (V i : ℝ) / 1000)

theorem pack : Packing 7 30 pts := by
  constructor
  · intro i
    have h := hdisk i
    have hR : (|(U i : ℝ)| + 1000) ^ 2 + (|(V i : ℝ)| + 1000) ^ 2 ≤ 49 * 1000 ^ 2 := by
      exact_mod_cast h
    simp only [pts, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
    have e : (|(U i : ℝ)| / 1000 + 1) ^ 2 + (|(V i : ℝ)| / 1000 + 1) ^ 2 =
        ((|(U i : ℝ)| + 1000) ^ 2 + (|(V i : ℝ)| + 1000) ^ 2) / 1000 ^ 2 := by ring
    rw [e, div_le_iff₀ (by norm_num)]
    norm_num
    linarith
  · intro i j hij
    have h := hsep i j hij
    simp only [pts]
    rcases h with h | h
    · left
      have hR : (2000 : ℝ) ≤ |(U i : ℝ) - (U j : ℝ)| := by exact_mod_cast h
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000), le_div_iff₀ (by norm_num)]
      linarith
    · right
      have hR : (2000 : ℝ) ≤ |(V i : ℝ) - (V j : ℝ)| := by exact_mod_cast h
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000), le_div_iff₀ (by norm_num)]
      linarith

end OMA.R8A374505

open OMA.R8A374505 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a374505.main) := by
  intro h
  obtain ⟨t, c, ht, hfit, hk⟩ := h 7 30 pts pack
  have := bound t c ht hfit
  omega
