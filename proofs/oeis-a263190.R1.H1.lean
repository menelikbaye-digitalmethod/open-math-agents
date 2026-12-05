import OMAReductions.R_oeis_a263190_R1

namespace A263190Exist

open Polynomial

noncomputable def step (m : ℕ) (P : ℤ[X]) : ℤ[X] :=
  P + C ((((m + 2).factorial : ℤ) ^ 2 - (P ^ ((m + 2) ^ 2)).coeff (m + 1)) /
    (((m + 2 : ℕ) : ℤ) ^ 2)) * X ^ (m + 1)

noncomputable def seq : ℕ → ℤ[X]
  | 0 => 1
  | m + 1 => step m (seq m)

noncomputable def A : PowerSeries ℤ := PowerSeries.mk fun k => (seq k).coeff k

lemma coeff_seq_gt : ∀ m i, m < i → (seq m).coeff i = 0 := by
  intro m
  induction m with
  | zero =>
    intro i hi
    simp [seq, coeff_one, show i ≠ 0 by omega]
  | succ m ih =>
    intro i hi
    simp only [seq, step, coeff_add, coeff_C_mul_X_pow, ih i (by omega),
      show i ≠ m + 1 by omega, if_false, add_zero]

lemma coeff_seq_stable (i : ℕ) : ∀ k, (seq (i + k)).coeff i = (seq i).coeff i := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, show i + (k + 1) = (i + k) + 1 by omega]
    simp only [seq, step, coeff_add, coeff_C_mul_X_pow, show i ≠ i + k + 1 by omega,
      if_false, add_zero]

lemma trunc_A (m : ℕ) : PowerSeries.trunc (m + 1) A = seq m := by
  ext i
  rw [PowerSeries.coeff_trunc]
  split_ifs with h
  · simp only [A, PowerSeries.coeff_mk]
    obtain ⟨k, rfl⟩ : ∃ k, m = i + k := ⟨m - i, by omega⟩
    exact (coeff_seq_stable i k).symm
  · exact (coeff_seq_gt m i (by omega)).symm

lemma coeff_A_pow (j N : ℕ) : PowerSeries.coeff j (A ^ N) = ((seq j) ^ N).coeff j := by
  have h := PowerSeries.trunc_trunc_pow A (j + 1) N
  rw [trunc_A] at h
  have h2 := congrArg (fun p : ℤ[X] => p.coeff j) h
  simp only [PowerSeries.coeff_trunc, show j < j + 1 by omega, if_true] at h2
  rw [← h2, ← Polynomial.coeff_coe]
  simp

lemma eval_seq (m : ℕ) : (seq m).eval 0 = 1 := by
  induction m with
  | zero => simp [seq]
  | succ m ih => simp [seq, step, ih]

lemma coeff_pow_add (P : ℤ[X]) (hP : P.eval 0 = 1) (c : ℤ) (j N : ℕ) (hj : 1 ≤ j) :
    ((P + C c * X ^ j) ^ N).coeff j = (P ^ N).coeff j + N * c := by
  have hQ : (P + C c * X ^ j).eval 0 = 1 := by
    simp [hP, show j ≠ 0 by omega]
  have hg := geom_sum₂_mul (P + C c * X ^ j) P N
  have hsub : (P + C c * X ^ j) - P = C c * X ^ j := by ring
  rw [hsub] at hg
  have h1 : (P + C c * X ^ j) ^ N = P ^ N +
      C c * (X ^ j * ∑ i ∈ Finset.range N, (P + C c * X ^ j) ^ i * P ^ (N - 1 - i)) := by
    rw [sub_eq_iff_eq_add'.mp hg.symm]; ring
  rw [h1, coeff_add, coeff_C_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_eval_zero, eval_finsetSum]
  simp [eval_mul, eval_pow, hP, zero_pow (show j ≠ 0 by omega)]
  ring

lemma dvd_coeff (P : ℤ[X]) (m : ℕ) :
    (((m + 2 : ℕ) : ℤ) ^ 2) ∣ (P ^ ((m + 2) ^ 2)).coeff (m + 1) := by
  have hd := coeff_derivative (P ^ ((m + 2) ^ 2)) m
  rw [derivative_pow, mul_assoc, coeff_C_mul] at hd
  have hdv : (((m + 2 : ℕ) : ℤ) ^ 2) ∣ (P ^ ((m + 2) ^ 2)).coeff (m + 1) * ((m : ℤ) + 1) := by
    rw [← hd]; push_cast; exact Dvd.intro _ rfl
  refine IsCoprime.dvd_of_dvd_mul_right ?_ hdv
  apply IsCoprime.pow_left
  refine ⟨1, -1, ?_⟩
  push_cast; ring

lemma dvd_fact (m : ℕ) : (((m + 2 : ℕ) : ℤ) ^ 2) ∣ (((m + 2).factorial : ℕ) : ℤ) ^ 2 := by
  apply pow_dvd_pow_of_dvd
  exact_mod_cast Nat.dvd_factorial (by omega) le_rfl

end A263190Exist

open A263190Exist in
theorem OMA.solution : OMA.R_oeis_a263190_R1.H1 := by
  refine ⟨A, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ | rfl : (∃ m, n = m + 2) ∨ n = 1 := by
    rcases n with _ | _ | m
    · omega
    · right; rfl
    · left; exact ⟨m, rfl⟩
  · rw [show m + 2 - 1 = m + 1 by omega, coeff_A_pow]
    show ((step m (seq m)) ^ ((m + 2) ^ 2)).coeff (m + 1) = _
    unfold step
    rw [coeff_pow_add _ (eval_seq m) _ _ _ (by omega)]
    have h := dvd_sub (dvd_fact m) (dvd_coeff (seq m) m)
    push_cast at h ⊢
    rw [Int.mul_ediv_cancel' h]
    ring
  · simp [seq, A]
