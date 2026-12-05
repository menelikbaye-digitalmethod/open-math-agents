import OMAStatements.S_mo_262061
import Mathlib

theorem OMA.W286.key7 : ∀ z : ZMod 7, z ^ 2 - 3 * z + 1 ≠ 0 := by decide

theorem OMA.W286.noroot7 [Fact (Nat.Prime 7)] (x : ℚ_[7]) : x ^ 2 - 3 * x + 1 ≠ 0 := by
  intro hx
  have h3 : ‖(3 : ℚ_[7])‖ ≤ 1 := by
    have := Padic.norm_int_le_one (p := 7) 3
    simpa using this
  have hle : ‖x‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have heq : x ^ 2 = 3 * x - 1 := by linear_combination hx
    have h1 : ‖x ^ 2‖ = ‖x‖ ^ 2 := norm_pow x 2
    have h2 : ‖3 * x - 1‖ ≤ max ‖3 * x‖ ‖(1 : ℚ_[7])‖ := by
      have := Padic.nonarchimedean (3 * x) (-1)
      rwa [norm_neg, ← sub_eq_add_neg] at this
    have h4 : ‖3 * x‖ ≤ ‖x‖ := by
      rw [norm_mul]
      nlinarith [norm_nonneg x]
    rw [norm_one] at h2
    rw [← heq, h1] at h2
    have : max ‖3 * x‖ 1 ≤ ‖x‖ := max_le h4 hgt.le
    nlinarith
  set y : ℤ_[7] := ⟨x, hle⟩ with hy
  have hy0 : y ^ 2 - 3 * y + 1 = 0 := by
    apply Subtype.ext
    simp only [PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow,
      PadicInt.coe_one, PadicInt.coe_zero]
    have : ((3 : ℤ_[7]) : ℚ_[7]) = 3 := by norm_cast
    rw [this]
    exact hx
  have hz := congrArg (PadicInt.toZMod (p := 7)) hy0
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_zero, map_ofNat] at hz
  exact OMA.W286.key7 _ hz

theorem OMA.solution : type_of% @OMA.S_mo_262061.main := by
  intro _
  refine ⟨OMA.W286.noroot7, ?_⟩
  rintro ⟨x, v, hv, h⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hv0 : v 0 ≠ 0 := by
    intro h00
    apply hv
    funext i
    fin_cases i
    · exact h00
    · simp only [h00] at h0
      simpa using h0
  apply OMA.W286.noroot7 x
  have : (x ^ 2 - 3 * x + 1) * v 0 = 0 := by linear_combination (-(x - 1)) * h0 - h1
  rcases mul_eq_zero.mp this with h' | h'
  · exact h'
  · exact absurd h' hv0

