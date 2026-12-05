import OMAStatements.S_oeis_a289245

open OMA.S_oeis_a289245 PowerSeries Finset

namespace ReciprocalGrowth

lemma slopeBounds : 5 / 2 < slope ∧ slope < 8 / 3 := by
  unfold OMA.S_oeis_a289245.slope
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg 5
  constructor <;> nlinarith

lemma weights : weight 0 = 1 ∧ weight 1 = 4 ∧ weight 2 = 6 := by
  have ⟨lo,hi⟩ := slopeBounds
  have h0 : ⌊slope⌋ = 2 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have h1 : ⌊2*slope⌋ = 5 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have h2 : ⌊3*slope⌋ = 7 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  norm_num [weight, h0, h1, h2]

lemma differences (n : ℕ) : 2 ≤ weight (n+1)-weight n ∧ weight (n+1)-weight n ≤ 3 := by
  set x := ((n : ℝ)+1)*slope with hx
  have ⟨lo,hi⟩ := slopeBounds
  have h1 : ⌊x+((2:ℤ):ℝ)⌋ ≤ ⌊x+slope⌋ := Int.floor_mono (by push_cast; linarith)
  have h2 : ⌊x+slope⌋ ≤ ⌊x+((3:ℤ):ℝ)⌋ := Int.floor_mono (by push_cast; linarith)
  rw [Int.floor_add_intCast] at h1 h2
  unfold weight
  rw [← hx, show (((n+1 : ℕ) : ℝ)+1)*slope = x+slope by push_cast; ring]
  omega

noncomputable abbrev D := alternatingSeries weight 0
noncomputable def shiftAdd (F : PowerSeries ℤ) := F + F*X
noncomputable def b (n : ℕ) := coeff n (shiftAdd (shiftAdd D))
noncomputable def t (n : ℕ) := coeff n (shiftAdd (shiftAdd (1 : PowerSeries ℤ)))

lemma shiftZero (F : PowerSeries ℤ) : coeff 0 (shiftAdd F) = coeff 0 F := by
  simp [shiftAdd]

lemma shiftSucc (F : PowerSeries ℤ) (n : ℕ) :
    coeff (n+1) (shiftAdd F) = coeff (n+1) F + coeff n F := by
  simp [shiftAdd, coeff_succ_mul_X]

lemma dCoeff (n : ℕ) : coeff n D = (-1 : ℤ)^n * weight n := by
  simp [alternatingSeries]

lemma starts : b 0 = 1 ∧ b 1 = -2 ∧ b 2 = -1 := by
  obtain ⟨w0,w1,w2⟩ := weights
  norm_num [b, shiftSucc, shiftZero, dCoeff, w0, w1, w2]

lemma bound (n : ℕ) : b (n+2) ≤ 1 := by
  have f : b (n+2) = (-1 : ℤ)^n * ((weight (n+2)-weight (n+1))-(weight (n+1)-weight n)) := by
    simp only [b, shiftSucc, dCoeff, pow_succ]
    ring
  obtain ⟨l1,u1⟩ := differences n
  obtain ⟨l2,u2⟩ := differences (n+1)
  change 2 ≤ weight (n+2)-weight (n+1) at l2
  change weight (n+2)-weight (n+1) ≤ 3 at u2
  rcases neg_one_pow_eq_or ℤ n with h | h <;> rw [f,h] <;> omega

lemma product : generating * shiftAdd (shiftAdd D) = shiftAdd (shiftAdd 1) := by
  have unit : constantCoeff D = (1 : ℤˣ) := by
    rw [← coeff_zero_eq_constantCoeff_apply, dCoeff, weights.1]
    simp
  have inverse : generating * D = 1 := invOfUnit_mul D 1 unit
  calc
    generating * shiftAdd (shiftAdd D) = (generating * D) * (1+X)^2 := by unfold shiftAdd; ring
    _ = shiftAdd (shiftAdd 1) := by rw [inverse]; unfold shiftAdd; ring

lemma conv (n : ℕ) : (∑ j ∈ range (n+1), a j * b (n-j)) = t n := by
  have h := congrArg (coeff (R := ℤ) n) product
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  exact h

lemma rhs (n : ℕ) : 0 ≤ t (n+2) := by
  cases n with
  | zero => norm_num [t, shiftSucc, shiftZero, coeff_one]
  | succ n => simp [t, shiftSucc, coeff_one]

lemma initial : a 0 = 1 ∧ a 1 = 4 := by
  obtain ⟨b0,b1,_⟩ := starts
  have h0 := conv 0
  have h1 := conv 1
  norm_num [sum_range_succ, b0, b1, t, shiftZero, shiftSucc, coeff_one] at h0 h1
  omega

lemma growth (m : ℕ) :
    0 < a m ∧ (∑ j ∈ range m, a j) ≤ a m ∧ 2*a m ≤ a (m+1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      obtain ⟨h0,h1⟩ := initial
      simp [h0,h1]
    | succ n =>
      obtain ⟨pos,total,doubles⟩ := ih n (by omega)
      have tail : (∑ j ∈ range n, a j * b (n+2-j)) ≤ ∑ j ∈ range n, a j := by
        apply sum_le_sum
        intro j hj
        have small := mem_range.mp hj
        have positive := (ih j (by omega)).1
        have coef : b (n+2-j) ≤ 1 := by
          simpa only [show n+2-j = (n-j)+2 by omega] using bound (n-j)
        simpa using mul_le_mul_of_nonneg_left coef positive.le
      have eqn := conv (n+2)
      rw [sum_range_succ, sum_range_succ, sum_range_succ] at eqn
      obtain ⟨b0,b1,b2⟩ := starts
      simp only [Nat.sub_self, show n+2-(n+1) = 1 by omega,
        show n+2-n = 2 by omega, b0,b1,b2, mul_one, mul_neg] at eqn
      have nonnegative := rhs n
      rw [sum_range_succ]
      refine ⟨by omega, by omega, ?_⟩
      linarith

end ReciprocalGrowth

theorem OMA.solution : type_of% @OMA.S_oeis_a289245.main := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨pos,_,growth⟩ := ReciprocalGrowth.growth n
  omega
