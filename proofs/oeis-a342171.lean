import OMAStatements.S_oeis_a342171

/-!
A quantitative formalization of the known A342171 observation by
Jon E. Schoenfield (2021), using Jordan's sine inequality.
Statement credit: @ivillar, PR46480.
-/

namespace A342171Model

noncomputable def sec (x : ℝ) : ℝ := 1 / Real.cos x
noncomputable def csc (x : ℝ) : ℝ := 1 / Real.sin x

theorem short_side {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (ht' : t ≤ Real.pi / 2) (h : r * Real.sin t < 2) :
    t / Real.pi < 1 / r := by
  have hc := Real.mul_le_sin ht ht'
  have hh : r * (2 / Real.pi * t) < 2 :=
    (mul_le_mul_of_nonneg_left hc hr.le).trans_lt h
  apply (lt_div_iff₀ hr).mpr
  have he : r * (2 / Real.pi * t) = 2 * (t / Real.pi * r) := by ring
  linarith

theorem positive_phase (r : ℝ) (hs : 0 < Real.sin (2 * r)) :
    ∃ m : ℤ, 0 < 2 * r - (m : ℝ) * (2 * Real.pi) ∧
      2 * r - (m : ℝ) * (2 * Real.pi) < Real.pi := by
  let m : ℤ := ⌊(2 * r) / (2 * Real.pi)⌋
  let t := 2 * r - (m : ℝ) * (2 * Real.pi)
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have ht : 0 ≤ t := Int.sub_floor_div_mul_nonneg (2 * r) hp
  have ht' : t < 2 * Real.pi := Int.sub_floor_div_mul_lt (2 * r) hp
  have he : Real.sin t = Real.sin (2 * r) := Real.sin_sub_int_mul_two_pi (2 * r) m
  have hst : 0 < Real.sin t := he.symm ▸ hs
  have hpos : 0 < t := by
    by_contra! hnp
    have hz : t = 0 := by linarith
    rw [hz, Real.sin_zero] at hst
    exact (lt_irrefl 0) hst
  have hpi : t < Real.pi := by
    by_contra! hnp
    have hneg := Real.sin_nonneg_of_nonneg_of_le_pi
      (x := t - Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hneg
    linarith
  exact ⟨m, hpos, hpi⟩

theorem location (r : ℝ) (hr : 0 < r) (hs : 0 < Real.sin (2 * r))
    (hsmall : r * Real.sin (2 * r) < 2) :
    ∃ m : ℤ, (2 * (m : ℝ) < 2 * r / Real.pi ∧
      2 * r / Real.pi < 2 * m + 1 / r) ∨
      (2 * (m : ℝ) + 1 - 1 / r < 2 * r / Real.pi ∧
        2 * r / Real.pi < 2 * m + 1) := by
  obtain ⟨m, hpos, hpi⟩ := positive_phase r hs
  let t := 2 * r - (m : ℝ) * (2 * Real.pi)
  have ht : 0 < t := hpos
  have ht' : t < Real.pi := hpi
  have he : Real.sin t = Real.sin (2 * r) := Real.sin_sub_int_mul_two_pi (2 * r) m
  have hratio : 2 * r / Real.pi = 2 * (m : ℝ) + t / Real.pi := by
    dsimp [t]
    field_simp <;> ring
  refine ⟨m, ?_⟩
  by_cases hhalf : t ≤ Real.pi / 2
  · have hd := short_side hr ht.le hhalf (by rwa [he])
    have hp := div_pos ht Real.pi_pos
    left
    constructor <;> linarith
  · have hs' : r * Real.sin (Real.pi - t) < 2 := by
      rw [Real.sin_pi_sub, he]
      exact hsmall
    have hd := short_side hr (by linarith : 0 ≤ Real.pi - t)
      (by linarith : Real.pi - t ≤ Real.pi / 2) hs'
    have hh : (Real.pi - t) / Real.pi = 1 - t / Real.pi := by
      field_simp <;> ring
    have hp : t / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr ht'
    right
    constructor <;> linarith

theorem main : ∀ k : ℕ, (k : ℝ) < sec k * csc k →
    ∃ m : ℤ, (2 * (m : ℝ) < 2 * k / Real.pi ∧ 2 * k / Real.pi < 2 * m + 1 / k) ∨
      (2 * (m : ℝ) + 1 - 1 / k < 2 * k / Real.pi ∧ 2 * k / Real.pi < 2 * m + 1) := by
  intro k hk
  by_cases hk0 : k = 0
  · subst k
    norm_num [sec, csc] at hk
  have hr : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
  have hk' : (k : ℝ) < 1 / (Real.sin k * Real.cos k) := by
    simpa only [sec, csc, one_div, mul_inv_rev] using hk
  have hp : 0 < Real.sin k * Real.cos k := one_div_pos.mp (hr.trans hk')
  have hb : (k : ℝ) * (Real.sin k * Real.cos k) < 1 := (lt_div_iff₀ hp).mp hk'
  have hs : 0 < Real.sin (2 * (k : ℝ)) := by
    rw [Real.sin_two_mul]
    nlinarith
  have hsmall : (k : ℝ) * Real.sin (2 * (k : ℝ)) < 2 := by
    rw [Real.sin_two_mul]
    nlinarith
  exact location k hr hs hsmall

end A342171Model


theorem OMA.solution : type_of% @OMA.S_oeis_a342171.main :=
  A342171Model.main
