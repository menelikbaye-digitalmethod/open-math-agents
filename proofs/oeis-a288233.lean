import OMAStatements.S_oeis_a288233
import Mathlib

open OMA.S_oeis_a288233 PowerSeries Finset

namespace FloorReciprocal

private noncomputable def shiftAdd (F : PowerSeries ℚ) := F + F*X
private noncomputable def b (r : ℝ) (n : ℕ) :=
  coeff n (shiftAdd (shiftAdd (denominator r)))
private noncomputable def t (n : ℕ) := coeff n (shiftAdd (shiftAdd (1 : PowerSeries ℚ)))

private lemma shiftZero (F : PowerSeries ℚ) : coeff 0 (shiftAdd F) = coeff 0 F := by
  simp [shiftAdd]

private lemma shiftSucc (F : PowerSeries ℚ) (n : ℕ) :
    coeff (n+1) (shiftAdd F) = coeff (n+1) F + coeff n F := by
  simp [shiftAdd, coeff_succ_mul_X]

private lemma dCoeff (r : ℝ) (n : ℕ) :
    coeff n (denominator r) = (-1 : ℚ)^n * weight r n := by
  simp [denominator]

private lemma starts (r : ℝ) (lo : 3/2 ≤ r) (hi : r < 5/3) :
    b r 0 = 1 ∧ b r 1 = -1 ∧ b r 2 = -1 ∧ b r 3 = -1 ∧ b r 4 ≤ 0 := by
  have h0 : ⌊r⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have h1 : ⌊2*r⌋ = 3 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have h2 : ⌊3*r⌋ = 4 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have h3 : ⌊4*r⌋ = 6 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have h4 : ⌊5*r⌋ ≤ 8 := Int.floor_le_iff.mpr (by norm_num; linarith)
  have q4 : ((⌊5*r⌋ : ℤ) : ℚ) ≤ 8 := by exact_mod_cast h4
  norm_num [b, shiftSucc, shiftZero, dCoeff, weight, h0, h1, h2, h3] <;> linarith

private lemma differences (r : ℝ) (lo : 3/2 ≤ r) (hi : r < 5/3) (n : ℕ) :
    1 ≤ weight r (n+1)-weight r n ∧ weight r (n+1)-weight r n ≤ 2 := by
  let x := ((n : ℝ)+1)*r
  have shift : (((n+1 : ℕ) : ℝ)+1)*r = x+r := by dsimp [x]; push_cast; ring
  have d : weight r (n+1)-weight r n = ((⌊x+r⌋-⌊x⌋ : ℤ) : ℚ) := by
    unfold weight
    rw [shift]
    push_cast
    rfl
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.floor_le (x+r)
  have h4 := Int.lt_floor_add_one (x+r)
  have l : (0 : ℝ) < (⌊x+r⌋ : ℝ) - (⌊x⌋ : ℝ) := by linarith
  have u : (⌊x+r⌋ : ℝ) - (⌊x⌋ : ℝ) < 3 := by linarith
  have l' : (0 : ℤ) < ⌊x+r⌋-⌊x⌋ := by exact_mod_cast l
  have u' : ⌊x+r⌋-⌊x⌋ < (3:ℤ) := by exact_mod_cast u
  rw [d]
  constructor
  · exact_mod_cast (show (1:ℤ) ≤ ⌊x+r⌋-⌊x⌋ by omega)
  · exact_mod_cast (show ⌊x+r⌋-⌊x⌋ ≤ (2:ℤ) by omega)

private lemma bound (r : ℝ) (lo : 3/2 ≤ r) (hi : r < 5/3) (n : ℕ) :
    b r (n+2) ≤ 1 := by
  have f : b r (n+2) = (-1 : ℚ)^n *
      ((weight r (n+2)-weight r (n+1))-(weight r (n+1)-weight r n)) := by
    simp only [b, shiftSucc, dCoeff, pow_succ]
    ring
  obtain ⟨l1,u1⟩ := differences r lo hi n
  obtain ⟨l2,u2⟩ := differences r lo hi (n+1)
  change 1 ≤ weight r (n+2)-weight r (n+1) at l2
  change weight r (n+2)-weight r (n+1) ≤ 2 at u2
  rcases neg_one_pow_eq_or ℚ n with h | h <;> rw [f,h] <;> linarith

private lemma conv (r : ℝ) (lo : 3/2 ≤ r) (hi : r < 5/3) (n : ℕ) :
    (∑ j ∈ range (n+1), a r j * b r (n-j)) = t n := by
  have h0 := (starts r lo hi).1
  have nonzero : constantCoeff (denominator r) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simpa [b, shiftZero] using (ne_of_eq_of_ne h0 one_ne_zero)
  have prod : (denominator r)⁻¹ * shiftAdd (shiftAdd (denominator r)) = shiftAdd (shiftAdd 1) := by
    calc
      _ = ((denominator r)⁻¹ * denominator r) * (1 + X)^2 := by unfold shiftAdd; ring
      _ = _ := by rw [PowerSeries.inv_mul_cancel _ nonzero]; unfold shiftAdd; ring
  have eqn := congrArg (coeff (R := ℚ) n) prod
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at eqn
  exact eqn

/-- The three initial negative coefficients leave a Fibonacci lower bound.
The third one pays for the entire remaining tail by telescoping that bound. -/
theorem monotone (r : ℝ) (lo : 3/2 ≤ r) (hi : r < 5/3) : StrictMono (a r) := by
  obtain ⟨b0,b1,b2,b3,b4⟩ := starts r lo hi
  have e0 := conv r lo hi 0
  have e1 := conv r lo hi 1
  have e2 := conv r lo hi 2
  have e3 := conv r lo hi 3
  norm_num [sum_range_succ,b0,b1,b2,b3,t,shiftZero,shiftSucc,coeff_one] at e0 e1 e2 e3
  have h0 : a r 0 = 1 := by linarith
  have h1 : a r 1 = 3 := by linarith
  have h2 : a r 2 = 5 := by linarith
  have h3 : a r 3 = 9 := by linarith
  have growth (m : ℕ) : 0 < a r m ∧ a r m < a r (m+1) ∧
      (∑ j ∈ range (m+1), a r j) ≤ a r (m+2) ∧ a r m + a r (m+1) ≤ a r (m+2) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      match m with
      | 0 => norm_num [sum_range_succ,h0,h1,h2]
      | 1 => norm_num [sum_range_succ,h0,h1,h2,h3]
      | n+2 =>
        obtain ⟨p0,_,_,_⟩ := ih n (by omega)
        obtain ⟨p1,p2,prevSum,prevFib⟩ := ih (n+1) (by omega)
        have tail : (∑ j ∈ range n, a r j * b r (n+4-j)) ≤ ∑ j ∈ range n, a r j := by
          apply sum_le_sum
          intro j hj
          have small := mem_range.mp hj
          have positive := (ih j (by omega)).1
          have coef : b r (n+4-j) ≤ 1 := by
            simpa only [show n+4-j = (n+2-j)+2 by omega] using bound r lo hi (n+2-j)
          simpa using mul_le_mul_of_nonneg_left coef positive.le
        have tailSum : (∑ j ∈ range n, a r j) ≤ a r (n+1) := by
          cases n with
          | zero => simp [h1]
          | succ k => exact (ih k (by omega)).2.2.1
        have eqn := conv r lo hi (n+4)
        rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ] at eqn
        have rhs : t (n+4) = 0 := by simp [t,shiftSucc,coeff_one]
        simp only [Nat.sub_self, show n+4-(n+3) = 1 by omega,
          show n+4-(n+2) = 2 by omega, show n+4-(n+1) = 3 by omega,
          show n+4-n = 4 by omega, b0,b1,b2,b3,mul_one,mul_neg,rhs] at eqn
        have fourth : a r n * b r 4 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos p0.le b4
        have fib : a r (n+2) + a r (n+3) ≤ a r (n+4) := by linarith
        rw [sum_range_succ]
        exact ⟨by linarith, by linarith, by linarith, fib⟩
  exact strictMono_nat_of_lt_succ fun n => (growth n).2.1

end FloorReciprocal

theorem OMA.solution : type_of% @OMA.S_oeis_a288233.main := by
  apply FloorReciprocal.monotone
  · apply Real.le_sqrt_of_sq_le; norm_num
  · apply (Real.sqrt_lt' (by norm_num)).mpr; norm_num
