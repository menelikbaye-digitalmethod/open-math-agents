import OMAStatements.S_arxiv_2605_23601
import Mathlib

-- Proof of the twenty-eight families of arXiv:2605.23601 (Xiaoping Xu). Each family is the
-- data (I1, I2, X1, X2) of the paper's numerator summands and cofactors, with
-- 6m + k = I1 X1 = I2 X2 and 24m + 1 = 4(6m + k) - I1 - I2, checked by ring.

namespace OMA.Proof_arxiv_2605_23601

open OMA.S_arxiv_2605_23601

theorem tame_of (m I1 I2 X1 X2 : ℤ) (h1 : 0 < I1) (h2 : 0 < I2) (hx1 : 0 < X1) (hx2 : 0 < X2)
    (hA : I1 * X1 = I2 * X2) (hm : 24 * m + 1 = 4 * (I1 * X1) - I1 - I2) : IsTame m := by
  have hA0 : 0 < I1 * X1 := mul_pos h1 hx1
  have hI1 : I1 ≤ I1 * X1 := le_mul_of_one_le_right h1.le hx1
  have hI2 : I2 ≤ I2 * X2 := le_mul_of_one_le_right h2.le hx2
  have hN1 : I1 ≤ 24 * m + 1 := by linarith
  have hN2 : I2 ≤ 24 * m + 1 := by linarith
  have hNpos : 0 < 24 * m + 1 := by linarith
  refine ⟨I1 * X1, X1 * (24 * m + 1), X2 * (24 * m + 1), hA0, ?_, ?_, ⟨I1, by ring⟩,
    ⟨I2, by rw [hA]; ring⟩, ?_⟩
  · nlinarith
  · rw [hA]; nlinarith
  · have key : 4 * (I1 * X1 * (X1 * (24 * m + 1)) * (X2 * (24 * m + 1))) =
        ((1 * (X1 * (24 * m + 1)) + I1 * X1 * 1) * (X2 * (24 * m + 1)) +
          I1 * X1 * (X1 * (24 * m + 1)) * 1) * (24 * m + 1) := by
      linear_combination (-(24 * m + 1) ^ 2 * X1 * X2) * hm - (24 * m + 1) ^ 2 * X1 * hA
    have hN : ((24 * m + 1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hNpos.ne'
    have ha : ((I1 * X1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hA0.ne'
    have hb : ((X1 * (24 * m + 1) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (mul_pos hx1 hNpos).ne'
    have hc : ((X2 * (24 * m + 1) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (mul_pos hx2 hNpos).ne'
    have hN' : (24 * (m : ℚ) + 1) ≠ 0 := by exact_mod_cast hN
    rw [div_add_div _ _ ha hb, div_add_div _ _ (mul_ne_zero ha hb) hc,
      div_eq_div_iff hN' (mul_ne_zero (mul_ne_zero ha hb) hc)]
    have key' := congrArg (fun z : ℤ => (z : ℚ)) key
    push_cast at key' ⊢
    linear_combination key'

theorem pow4 (r : ℕ) : (3 : ℤ) ∣ 4 ^ r - 1 := by
  simpa using sub_dvd_pow_sub_pow (4 : ℤ) 1 r

theorem e2 (r : ℕ) : (2 : ℤ) ^ (2 * r) = 4 ^ r := by
  rw [pow_mul]; norm_num

theorem d1 (r : ℕ) : (3 : ℤ) ∣ 2 ^ (2 * r + 1) + 1 := by
  rw [pow_succ, e2]
  have : (4 : ℤ) ^ r * 2 + 1 = 2 * (4 ^ r - 1) + 3 := by ring
  rw [this]; exact dvd_add (dvd_mul_of_dvd_right (pow4 r) 2) (dvd_refl 3)

theorem d2 (r : ℕ) : (3 : ℤ) ∣ 5 * 2 ^ (2 * r + 1) + 2 := by
  rw [pow_succ, e2]
  have : 5 * ((4 : ℤ) ^ r * 2) + 2 = 10 * (4 ^ r - 1) + 3 * 4 := by ring
  rw [this]; exact dvd_add (dvd_mul_of_dvd_right (pow4 r) 10) (dvd_mul_right 3 4)

theorem d3 (r : ℕ) : (3 : ℤ) ∣ 2 ^ (2 * r) - 1 := by
  rw [e2]; exact pow4 r

theorem d4 (r : ℕ) : (3 : ℤ) ∣ 2 ^ (2 * r) + 2 := by
  rw [e2]
  have : (4 : ℤ) ^ r + 2 = (4 ^ r - 1) + 3 := by ring
  rw [this]; exact dvd_add (pow4 r) (dvd_refl 3)

theorem d5 (r : ℕ) : (3 : ℤ) ∣ 5 * 2 ^ (2 * r) + 1 := by
  rw [e2]
  have : 5 * (4 : ℤ) ^ r + 1 = 5 * (4 ^ r - 1) + 3 * 2 := by ring
  rw [this]; exact dvd_add (dvd_mul_of_dvd_right (pow4 r) 5) (dvd_mul_right 3 2)

end OMA.Proof_arxiv_2605_23601

open OMA.S_arxiv_2605_23601 OMA.Proof_arxiv_2605_23601 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_23601.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t d _ _
    exact tame_of _ (2*(4*(s:ℤ)+1)) (24*(t:ℤ)+5) ((3*(d:ℤ)+2)*(24*(t:ℤ)+5)) (2*(3*(d:ℤ)+2)*(4*(s:ℤ)+1))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro s₁ t d _
    exact tame_of _ (6*(4*(s₁:ℤ)+3)) (24*(t:ℤ)+5) (((d:ℤ)+1)*(24*(t:ℤ)+5)) (6*((d:ℤ)+1)*(4*(s₁:ℤ)+3))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro s t d _
    exact tame_of _ (2*(12*(s:ℤ)+1)) (24*(t:ℤ)+13) ((3*(d:ℤ)+2)*(24*(t:ℤ)+13)) (2*(3*(d:ℤ)+2)*(12*(s:ℤ)+1))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro s t d _
    exact tame_of _ (2*(12*(s:ℤ)+1)) (3*(8*(t:ℤ)+7)) (3*((d:ℤ)+1)*(8*(t:ℤ)+7)) (2*((d:ℤ)+1)*(12*(s:ℤ)+1))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro s t d _
    exact tame_of _ (6*(4*(s:ℤ)+1)) (24*(t:ℤ)+17) (((d:ℤ)+1)*(24*(t:ℤ)+17)) (6*((d:ℤ)+1)*(4*(s:ℤ)+1))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro s t d _
    exact tame_of _ (2*(12*(s:ℤ)+5)) (24*(t:ℤ)+13) (3*((d:ℤ)+1)*(24*(t:ℤ)+13)) (6*((d:ℤ)+1)*(12*(s:ℤ)+5))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro s t d _
    exact tame_of _ (2*(12*(s:ℤ)+7)) (24*(t:ℤ)+1) ((3*(d:ℤ)+2)*(24*(t:ℤ)+1)) (2*(3*(d:ℤ)+2)*(12*(s:ℤ)+7))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro s t d _ _
    exact tame_of _ (2*(12*(s:ℤ)+7)) (3*(8*(t:ℤ)+3)) (3*((d:ℤ)+1)*(8*(t:ℤ)+3)) (2*((d:ℤ)+1)*(12*(s:ℤ)+7))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro s t d _
    exact tame_of _ (2*(12*(s:ℤ)+7)) (24*(t:ℤ)+17) ((3*(d:ℤ)+2)*(24*(t:ℤ)+17)) (2*(3*(d:ℤ)+2)*(12*(s:ℤ)+7))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro s t d _ _
    exact tame_of _ (2*(12*(s:ℤ)+11)) (24*(t:ℤ)+1) (3*((d:ℤ)+1)*(24*(t:ℤ)+1)) (6*((d:ℤ)+1)*(12*(s:ℤ)+11))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro s t d _ _
    exact tame_of _ (4*(4*(s:ℤ)+1)) (48*(t:ℤ)+11) ((3*(d:ℤ)+2)*(48*(t:ℤ)+11)) (4*(3*(d:ℤ)+2)*(4*(s:ℤ)+1))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro s₁ t d _
    exact tame_of _ (12*(4*(s₁:ℤ)+3)) (48*(t:ℤ)+11) (((d:ℤ)+1)*(48*(t:ℤ)+11)) (12*((d:ℤ)+1)*(4*(s₁:ℤ)+3))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro s t d _ _
    exact tame_of _ (4*(12*(s:ℤ)+5)) (16*(t:ℤ)+3) ((3*(d:ℤ)+2)*(16*(t:ℤ)+3)) (4*(3*(d:ℤ)+2)*(12*(s:ℤ)+5))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro s t₁ d _
    exact tame_of _ (4*(12*(s:ℤ)+5)) (3*(16*(t₁:ℤ)+1)) (3*((d:ℤ)+1)*(16*(t₁:ℤ)+1)) (4*((d:ℤ)+1)*(12*(s:ℤ)+5))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro s t d _
    exact tame_of _ (4*(12*(s:ℤ)+7)) (48*(t:ℤ)+19) (3*((d:ℤ)+1)*(48*(t:ℤ)+19)) (12*((d:ℤ)+1)*(12*(s:ℤ)+7))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro s t d _
    exact tame_of _ (4*(12*(s:ℤ)+1)) (48*(t:ℤ)+19) (3*((d:ℤ)+1)*(48*(t:ℤ)+19)) (12*((d:ℤ)+1)*(12*(s:ℤ)+1))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro s₁ t d _
    exact tame_of _ (12*(4*(s₁:ℤ)+1)) (48*(t:ℤ)+11) (((d:ℤ)+1)*(48*(t:ℤ)+11)) (12*((d:ℤ)+1)*(4*(s₁:ℤ)+1))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro s t d _ _
    exact tame_of _ (4*(4*(s:ℤ)+3)) (48*(t:ℤ)+11) ((3*(d:ℤ)+2)*(48*(t:ℤ)+11)) (4*(3*(d:ℤ)+2)*(4*(s:ℤ)+3))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro s t d _ _
    exact tame_of _ (4*(12*(s:ℤ)+11)) (16*(t:ℤ)+3) ((3*(d:ℤ)+2)*(16*(t:ℤ)+3)) (4*(3*(d:ℤ)+2)*(12*(s:ℤ)+11))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro s t₁ d _
    exact tame_of _ (4*(12*(s:ℤ)+11)) (3*(16*(t₁:ℤ)+1)) (3*((d:ℤ)+1)*(16*(t₁:ℤ)+1)) (4*((d:ℤ)+1)*(12*(s:ℤ)+11))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro r s t d _
    exact tame_of _ (3*2^(r+3)*(2*(s:ℤ)+1)) (3*2^(r+5)*(t:ℤ)+23) (((d:ℤ)+1)*(3*2^(r+5)*(t:ℤ)+23)) (3*((d:ℤ)+1)*2^(r+3)*(2*(s:ℤ)+1))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro r s t d _ _
    exact tame_of _ (2^(r+3)*(2*(s:ℤ)+1)) (3*2^(r+5)*(t:ℤ)+23) ((3*(d:ℤ)+2)*(3*2^(r+5)*(t:ℤ)+23)) ((3*(d:ℤ)+2)*2^(r+3)*(2*(s:ℤ)+1))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  · intro r s t d _
    have hw := Int.ediv_mul_cancel (d1 r)
    exact tame_of _ (2^(2*r+4)*(6*(s:ℤ)+1)) (3*2^(2*r+6)*(t:ℤ)+7) (3*((d:ℤ)+1)*(3*2^(2*r+6)*(t:ℤ)+7)) (3*((d:ℤ)+1)*2^(2*r+4)*(6*(s:ℤ)+1))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by linear_combination (-8) * hw)
  · intro r s t d _
    have hw := Int.ediv_mul_cancel (d1 r)
    exact tame_of _ (2^(2*r+4)*(6*(s:ℤ)+5)) (3*2^(2*r+6)*(t:ℤ)+7) ((3*(d:ℤ)+2)*(3*2^(2*r+6)*(t:ℤ)+7)) ((3*(d:ℤ)+2)*2^(2*r+4)*(6*(s:ℤ)+5))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by linear_combination (-8) * hw)
  · intro r s t d _
    have hw := Int.ediv_mul_cancel (d2 r)
    exact tame_of _ (2^(2*r+4)*(6*(s:ℤ)+5)) (3*2^(2*r+6)*(t:ℤ)+15) (3*((d:ℤ)+1)*(2^(2*r+6)*(t:ℤ)+5)) (((d:ℤ)+1)*2^(2*r+4)*(6*(s:ℤ)+5))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by linear_combination (-8) * hw)
  · intro r s t d _
    have hw := Int.ediv_mul_cancel (d3 r)
    exact tame_of _ (2^(2*r+3)*(6*(s:ℤ)+1)) (3*2^(2*r+5)*(t:ℤ)+7) ((3*(d:ℤ)+2)*(3*2^(2*r+5)*(t:ℤ)+7)) ((3*(d:ℤ)+2)*2^(2*r+3)*(6*(s:ℤ)+1))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by linear_combination (8) * hw)
  · intro r s t d _
    have hw := Int.ediv_mul_cancel (d4 r)
    exact tame_of _ (2^(2*r+3)*(6*(s:ℤ)+1)) (3*2^(2*r+5)*(t:ℤ)+15) (3*((d:ℤ)+1)*(2^(2*r+5)*(t:ℤ)+5)) (((d:ℤ)+1)*2^(2*r+3)*(6*(s:ℤ)+1))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by linear_combination (-8) * hw)
  · intro r s t d _
    have hw := Int.ediv_mul_cancel (d5 r)
    exact tame_of _ (2^(2*r+3)*(6*(s:ℤ)+5)) (3*2^(2*r+5)*(t:ℤ)+7) (3*((d:ℤ)+1)*(3*2^(2*r+5)*(t:ℤ)+7)) (3*((d:ℤ)+1)*2^(2*r+3)*(6*(s:ℤ)+5))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by linear_combination (-8) * hw)
