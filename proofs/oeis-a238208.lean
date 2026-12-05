import OMAStatements.S_oeis_a238208

/-! Coefficients after adjoining arbitrarily many parts of a fixed positive weight. -/

namespace OMA.A238208

open Finset PowerSeries OMA.S_oeis_a238208

theorem coeff_geometric_mul (w d : ℕ) (hw : 0<w) (F : PowerSeries ℤ) :
    coeff d (geometric w * F) =
      ∑ j ∈ range (d+1), if w*j ≤ d then coeff (d-w*j) F else 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [geometric, coeff_mk, ite_mul, one_mul, zero_mul]
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun n => n / w) (fun j => w*j) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    have hle := mem_range.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.div_le_self n w).trans_lt hle),
      (Nat.mul_div_cancel' hd).trans_le (by omega)⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_filter.mp hj).2; omega),
      dvd_mul_right w j⟩
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro j _
    exact Nat.mul_div_cancel_left j hw
  · intro n hn
    simp only [Nat.mul_div_cancel' (mem_filter.mp hn).2]

/-- Minimum sum of `r` distinct parts, each at least `l`. -/
def offset (r l : ℕ) := r*l + r.choose 2

private theorem offset_step (r l j : ℕ) :
    l+j + offset r (l+j+1) = offset (r+1) l + (r+1)*j := by
  have h : (r+1).choose 2 = r.choose 1 + r.choose 2 := Nat.choose_succ_succ r 1
  simp only [offset, h, Nat.choose_one_right]
  ring


/-- Keeping the staircase monomial inside the series makes both sums run to the same total. -/
theorem tails_shifted (r l total : ℕ) :
    tails r l total = coeff total (factors r * X^(offset r l)) := by
  induction r generalizing l total with
  | zero => simp [tails, factors, offset, PowerSeries.coeff_one]
  | succ r ih =>
    rw [tails, factors, mul_assoc, coeff_geometric_mul _ _ (Nat.zero_lt_succ _)]
    apply sum_congr rfl
    intro j _
    have h := offset_step r l j
    have degrees : total - (l+j) - offset r (l+j+1) =
        total - ((r+1)*j) - offset (r+1) l := by omega
    simp only [ih, coeff_mul_X_pow', Nat.succ_eq_add_one, degrees]
    split_ifs <;> first | rfl | omega

private theorem final_offset (k : ℕ) :
    offset (2*k) 2 + 1 = (k+1)*(2*k+1) := by
  rcases k with _ | k
  · decide
  · rw [offset, Nat.choose_two_right, show 2*(k+1)-1 = 2*k+1 by omega,
        Nat.mul_assoc 2 (k+1) (2*k+1), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    ring


end OMA.A238208

open Finset PowerSeries OMA.S_oeis_a238208 OMA.A238208 in
theorem OMA.solution : type_of% @OMA.S_oeis_a238208.main := by
  intro n
  cases n with
  | zero => simp [a, coeff_mul_X_pow']
  | succ n =>
    simp only [a, Nat.succ_ne_zero, if_false, Nat.add_one_sub_one]
    apply sum_congr rfl
    intro k _
    rw [tails_shifted, ← final_offset, pow_succ, ← mul_assoc]
    simp

