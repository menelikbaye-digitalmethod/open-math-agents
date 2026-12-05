import OMAStatements.S_oeis_a132827
import Mathlib

/-!
Disproof at `i = 4`, `j = 0`, i.e. index `n = 14`.

* Closed form: `a 14 = A 4 1 = (G 4 + 1)·F₂ + (4 - G 4)·F₃ = 4·1 + 1·2 = 6`, since `G 4 = 3`.
* Dispersion: `f n = ⌊n φ + n + 1⌋` takes the values `f 1 = 3`, `f 2 = 6` and `f n ≥ 8` for
  `n ≥ 3`. So the positive integers not of the form `f n` begin `1, 2, 4, 5, 7`, and
  `T 4 0 = start 4 = 7`.

Hence `6 ≠ 7`. Rows `i = 0, …, 3` agree; from row 4 on, the closed form's first column
`1, 2, 4, 5, 6, …` departs from the dispersion's `1, 2, 4, 5, 7, …`.
-/

namespace OMA.P132827

open OMA.S_oeis_a132827 Classical

lemma a14 : a 14 = 6 := by
  have hs : Nat.sqrt (8 * 14 + 1) = 10 := by
    rw [show 8 * 14 + 1 = 10 * 10 + 13 by norm_num]
    exact Nat.sqrt_add_eq 10 (by norm_num)
  simp only [a, hs]
  decide

lemma sqrt5_lo : (2.236 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma sqrt5_hi : Real.sqrt 5 < (2.237 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma f1 : f 1 = 3 := by
  unfold f
  have h1 := sqrt5_lo
  have h2 := sqrt5_hi
  rw [Nat.floor_eq_iff (by positivity)]
  push_cast
  constructor <;> linarith

lemma f2 : f 2 = 6 := by
  unfold f
  have h1 := sqrt5_lo
  have h2 := sqrt5_hi
  rw [Nat.floor_eq_iff (by positivity)]
  push_cast
  constructor <;> linarith

lemma f_ge (n : ℕ) (hn : 3 ≤ n) : 8 ≤ f n := by
  unfold f
  apply Nat.le_floor
  have h1 := sqrt5_lo
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  nlinarith

lemma f_cases (n : ℕ) (hn : 0 < n) : f n = 3 ∨ f n = 6 ∨ 8 ≤ f n := by
  rcases n with _ | _ | _ | n
  · omega
  · exact Or.inl f1
  · exact Or.inr (Or.inl f2)
  · exact Or.inr (Or.inr (f_ge _ (by omega)))

/-- The predicate defining `start`. -/
abbrev P (m : ℕ) : Prop := 0 < m ∧ ¬ ∃ n, 0 < n ∧ f n = m

lemma P_iff (m : ℕ) (hm : m < 8) : P m ↔ 0 < m ∧ m ≠ 3 ∧ m ≠ 6 := by
  constructor
  · rintro ⟨h0, hne⟩
    refine ⟨h0, fun h3 => hne ⟨1, by norm_num, by rw [f1, h3]⟩,
      fun h6 => hne ⟨2, by norm_num, by rw [f2, h6]⟩⟩
  · rintro ⟨h0, h3, h6⟩
    refine ⟨h0, ?_⟩
    rintro ⟨n, hn, hfn⟩
    rcases f_cases n hn with h | h | h <;> omega

lemma count7 : Nat.count P 7 = 4 := by
  rw [Nat.count_eq_card_filter_range]
  have : (Finset.range 7).filter P = {1, 2, 4, 5} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hP⟩
      rw [P_iff m (by omega)] at hP
      omega
    · intro hm
      refine ⟨by omega, (P_iff m (by omega)).mpr (by omega)⟩
  rw [this]
  rfl

lemma start4 : start 4 = 7 := by
  have h7 : P 7 := (P_iff 7 (by norm_num)).mpr (by norm_num)
  have := Nat.nth_count h7
  rw [count7] at this
  exact this

end OMA.P132827

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a132827.main) := by
  intro h
  have h40 := h 4 0
  norm_num at h40
  rw [OMA.P132827.a14] at h40
  simp only [OMA.S_oeis_a132827.T, Function.iterate_zero, id_eq] at h40
  rw [OMA.P132827.start4] at h40
  omega
