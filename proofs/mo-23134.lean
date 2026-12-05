import OMAStatements.S_mo_23134
import Mathlib

namespace OMA.P_mo_23134

lemma bounds (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) < Real.sqrt ((n : ℝ) ^ 2 + 1) ∧ Real.sqrt ((n : ℝ) ^ 2 + 1) < (n : ℝ) + 1 := by
  have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  constructor
  · rw [show (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) from (Real.sqrt_sq h0).symm]
    rw [Real.sqrt_sq h0]
    apply Real.lt_sqrt_of_sq_lt
    linarith
  · rw [Real.sqrt_lt' (by linarith)]
    nlinarith

lemma sq_sqrt' (n : ℕ) : Real.sqrt ((n : ℝ) ^ 2 + 1) ^ 2 = (n : ℝ) ^ 2 + 1 :=
  Real.sq_sqrt (by positivity)

lemma floor_v (n : ℕ) (hn : 1 ≤ n) : ⌊Real.sqrt ((n : ℝ) ^ 2 + 1)⌋ = (n : ℤ) := by
  obtain ⟨h1, h2⟩ := bounds n hn
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

lemma floor_w (n : ℕ) (hn : 1 ≤ n) :
    ⌊Real.sqrt ((n : ℝ) ^ 2 + 1) + n⌋ = 2 * (n : ℤ) := by
  obtain ⟨h1, h2⟩ := bounds n hn
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

lemma fract_v (n : ℕ) (hn : 1 ≤ n) :
    Int.fract (Real.sqrt ((n : ℝ) ^ 2 + 1)) = Real.sqrt ((n : ℝ) ^ 2 + 1) - n := by
  rw [Int.fract, floor_v n hn]
  push_cast
  ring

lemma fract_w (n : ℕ) (hn : 1 ≤ n) :
    Int.fract (Real.sqrt ((n : ℝ) ^ 2 + 1) + n) = Real.sqrt ((n : ℝ) ^ 2 + 1) - n := by
  rw [Int.fract, floor_w n hn]
  push_cast
  ring

lemma inv_eq (n : ℕ) (hn : 1 ≤ n) :
    (Real.sqrt ((n : ℝ) ^ 2 + 1) - n)⁻¹ = Real.sqrt ((n : ℝ) ^ 2 + 1) + n := by
  obtain ⟨h1, h2⟩ := bounds n hn
  have hs := sq_sqrt' n
  apply inv_eq_of_mul_eq_one_right
  linear_combination hs

lemma ne_zero (n : ℕ) (hn : 1 ≤ n) : Real.sqrt ((n : ℝ) ^ 2 + 1) - n ≠ 0 := by
  obtain ⟨h1, h2⟩ := bounds n hn
  linarith

lemma tail_w (n : ℕ) (hn : 1 ≤ n) : ∀ k : ℕ,
    (GenContFract.of (Real.sqrt ((n : ℝ) ^ 2 + 1) + n)).s.get? k =
      some ⟨1, 2 * (n : ℝ)⟩ := by
  intro k
  induction k with
  | zero =>
    have hf : Int.fract (Real.sqrt ((n : ℝ) ^ 2 + 1) + n) ≠ 0 := by
      rw [fract_w n hn]; exact ne_zero n hn
    rw [show ∀ s : Stream'.Seq (GenContFract.Pair ℝ), s.get? 0 = s.head from fun _ => rfl,
      GenContFract.of_s_head hf, fract_w n hn, inv_eq n hn, floor_w n hn]
    push_cast
    rfl
  | succ k ih =>
    rw [GenContFract.of_s_succ, fract_w n hn, inv_eq n hn]
    exact ih

end OMA.P_mo_23134

theorem OMA.solution : type_of% @OMA.S_mo_23134.main := by
  intro n hn
  constructor
  · rw [GenContFract.of_h_eq_floor, OMA.P_mo_23134.floor_v n hn]
    push_cast
    rfl
  · intro k
    cases k with
    | zero =>
      have hf : Int.fract (Real.sqrt ((n : ℝ) ^ 2 + 1)) ≠ 0 := by
        rw [OMA.P_mo_23134.fract_v n hn]; exact OMA.P_mo_23134.ne_zero n hn
      rw [show ∀ s : Stream'.Seq (GenContFract.Pair ℝ), s.get? 0 = s.head from fun _ => rfl,
        GenContFract.of_s_head hf, OMA.P_mo_23134.fract_v n hn, OMA.P_mo_23134.inv_eq n hn,
        OMA.P_mo_23134.floor_w n hn]
      push_cast
      rfl
    | succ k =>
      rw [GenContFract.of_s_succ, OMA.P_mo_23134.fract_v n hn, OMA.P_mo_23134.inv_eq n hn]
      exact OMA.P_mo_23134.tail_w n hn k
