import OMAStatements.S_oeis_a127752

open Matrix Finset OMA.S_oeis_a127752

def FFL_A127752.r : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n % 2 = 0 then r (n / 2) + 3 else 3

open FFL_A127752 in
theorem OMA.solution : type_of% @OMA.S_oeis_a127752.main := by
  have ro : ∀ m, r (2 * m + 1) = r m + 3 := fun m => by simp [r]
  have re : ∀ m, r (2 * m + 2) = 3 := fun m => by simp [r, Nat.add_mod]
  have B : ∀ n, ∑ k ∈ Ico ((n + 1) / 2) (n + 1), r k = 3 * n + 1 := by
    intro n
    induction n with
    | zero => simp [r]
    | succ n ih =>
      obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
      · rw [show (2 * m + 1) / 2 = m by omega] at ih
        rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
        have e := sum_eq_sum_Ico_succ_bot (show m < 2 * m + 1 + 1 by omega) r
        rw [sum_Ico_succ_top (by omega), ih, ro] at e
        omega
      · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega] at ih
        rw [show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega, sum_Ico_succ_top (by omega), ih, re]
        omega
  intro N n
  have T : triangle N *ᵥ (fun k : Fin N => (r k : ℚ)) = fun _ => 1 := by
    funext i
    simp only [mulVec, dotProduct, triangle, ite_mul, zero_mul]
    rw [Fin.sum_univ_eq_sum_range
      (fun x => if x ≤ (i : ℕ) ∧ (i : ℕ) ≤ 2 * x then 1 / (3 * (i : ℚ) + 1) * (r x : ℚ) else 0),
      ← sum_filter, ← mul_sum, show (range N).filter (fun x => x ≤ (i : ℕ) ∧ (i : ℕ) ≤ 2 * x)
      = Ico (((i : ℕ) + 1) / 2) ((i : ℕ) + 1) by ext x; simp only [mem_filter, mem_range, mem_Ico]; omega,
      ← Nat.cast_sum, B]
    push_cast
    field_simp
  have h : (triangle N)⁻¹ *ᵥ (fun _ => (1 : ℚ)) = fun k : Fin N => (r k : ℚ) := by
    rw [← T, mulVec_mulVec, nonsing_inv_mul, one_mulVec]
    rw [det_of_isLowerTriangular (triangle N) fun i j h => if_neg (by simp at h; omega), isUnit_iff_ne_zero,
      prod_ne_zero_iff]
    intro i _
    simp [triangle, two_mul]
    norm_cast
  refine ⟨r n, by simpa [a, mulVec, dotProduct] using congrFun h n, ?_⟩
  norm_cast
  unfold A035263
  generalize (n : ℕ) = n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [r]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · have := ih m (by omega)
      rw [ro, show 2 * (2 * m + 1 + 1) = 2 * (2 * (m + 1)) by ring,
        padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
      omega
    · rw [re, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num),
        padicValNat.eq_zero_of_not_dvd (by omega)]
