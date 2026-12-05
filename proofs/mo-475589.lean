import OMAStatements.S_mo_475589
import Mathlib

open OMA.S_mo_475589

lemma fract_shift (y t : ℝ) (h1 : 1 ≤ Int.fract y + t) (h2 : Int.fract y + t < 2) :
    Int.fract (y + t) = Int.fract y + t - 1 := by
  rw [Int.fract_eq_iff]
  refine ⟨by linarith, by linarith, ⌊y⌋ + 1, ?_⟩
  have := Int.self_sub_fract y
  push_cast
  linarith

lemma window (n : ℕ) : ∃ j ≤ 2, Int.fract (((n + j : ℕ) : ℝ) * (√2 - 1)) < 1 / 2 := by
  have h1 : (1.41 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : √2 < (1.42 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have f0 := Int.fract_nonneg ((n : ℝ) * (√2 - 1))
  have f1 := Int.fract_lt_one ((n : ℝ) * (√2 - 1))
  by_cases ha : Int.fract ((n : ℝ) * (√2 - 1)) < 1 / 2
  · exact ⟨0, by norm_num, by simpa using ha⟩
  rw [not_lt] at ha
  by_cases hb : 1 ≤ Int.fract ((n : ℝ) * (√2 - 1)) + (√2 - 1)
  · refine ⟨1, by norm_num, ?_⟩
    have e : (((n + 1 : ℕ) : ℝ) * (√2 - 1)) = (n : ℝ) * (√2 - 1) + (√2 - 1) := by
      push_cast; ring
    rw [e, fract_shift _ _ hb (by linarith)]
    linarith
  · rw [not_le] at hb
    refine ⟨2, le_rfl, ?_⟩
    have e : (((n + 2 : ℕ) : ℝ) * (√2 - 1)) = (n : ℝ) * (√2 - 1) + 2 * (√2 - 1) := by
      push_cast; ring
    rw [e, fract_shift _ _ (by linarith) (by linarith)]
    linarith

/-- Counterexample (as noted in a comment on the question): x = sqrt 2 - 1 and
R = {r : fract (r x) < 1/2}. Every three consecutive integers contain an element of R, so R has
lower density at least 1/6, but all points e^{2 pi i x r}, r in R, lie in the closed upper half
circle, so they are not dense. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475589.main) := by
  intro h
  have hirr : Irrational (√2 - 1) := by
    simpa using irrational_sqrt_two.sub_natCast 1
  let R : Set ℕ := {n | Int.fract ((n : ℝ) * (√2 - 1)) < 1 / 2}
  have hden : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      c * n ≤ ((R ∩ Set.Icc 1 n).ncard : ℝ) := by
    refine ⟨1 / 6, by norm_num, 3, fun n hn => ?_⟩
    choose j hj hR using window
    let pick : ℕ → ℕ := fun i => 3 * i + 1 + j (3 * i + 1)
    have hsub : (((Finset.range (n / 3)).image pick : Finset ℕ) : Set ℕ) ⊆ R ∩ Set.Icc 1 n := by
      intro y hy
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      have := hj (3 * i + 1)
      refine ⟨?_, ?_, ?_⟩
      · exact hR (3 * i + 1)
      · show 1 ≤ 3 * i + 1 + j (3 * i + 1); omega
      · show 3 * i + 1 + j (3 * i + 1) ≤ n; omega
    have hinj : Set.InjOn pick (Finset.range (n / 3) : Set ℕ) := by
      intro a _ b _ hab
      have ha := hj (3 * a + 1)
      have hb := hj (3 * b + 1)
      simp only [pick] at hab
      omega
    have hcard : ((Finset.range (n / 3)).image pick).card = n / 3 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hle : n / 3 ≤ (R ∩ Set.Icc 1 n).ncard := by
      rw [← hcard, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub ((Set.finite_Icc 1 n).subset Set.inter_subset_right)
    have h6 : n ≤ 6 * (n / 3) := by omega
    have e1 : (n : ℝ) ≤ 6 * ((n / 3 : ℕ) : ℝ) := by exact_mod_cast h6
    have e2 : ((n / 3 : ℕ) : ℝ) ≤ ((R ∩ Set.Icc 1 n).ncard : ℝ) := by exact_mod_cast hle
    linarith
  have hd := h R hden (√2 - 1) hirr
  have hopen : IsOpen {w : Circle | (w : ℂ).im < 0} :=
    isOpen_lt (Complex.continuous_im.comp continuous_subtype_val) continuous_const
  have hne : ({w : Circle | (w : ℂ).im < 0}).Nonempty := by
    refine ⟨Circle.exp (-(Real.pi / 2)), ?_⟩
    simp [Circle.coe_exp]
  obtain ⟨w, hwU, r, hr, rfl⟩ := hd.inter_open_nonempty _ hopen hne
  simp only [Set.mem_setOf_eq, Circle.coe_exp] at hwU
  rw [Complex.exp_ofReal_mul_I_im] at hwU
  have hr' : Int.fract ((r : ℝ) * (√2 - 1)) < 1 / 2 := hr
  have e : 2 * Real.pi * (√2 - 1) * r =
      2 * Real.pi * Int.fract ((r : ℝ) * (√2 - 1)) + (⌊(r : ℝ) * (√2 - 1)⌋ : ℝ) * (2 * Real.pi) := by
    have := Int.floor_add_fract ((r : ℝ) * (√2 - 1))
    linear_combination (-(2 * Real.pi)) * this
  rw [e, Real.sin_add_int_mul_two_pi] at hwU
  have f0 := Int.fract_nonneg ((r : ℝ) * (√2 - 1))
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi * Int.fract ((r : ℝ) * (√2 - 1)))
    (by positivity) (by nlinarith [Real.pi_pos])
  linarith
