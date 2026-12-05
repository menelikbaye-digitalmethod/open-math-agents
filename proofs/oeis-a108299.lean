import OMAStatements.S_oeis_a108299

/-! The two-term determinant recurrence gives both Pascal's rule for the coefficients and a sine evaluation at twice a cosine. -/

open Polynomial Matrix Finset Real OMA.S_oeis_a108299

noncomputable abbrev P (n : ℕ) := (jeffery n).charpoly

lemma rP (n : ℕ) : P (n+2)=X*P (n+1)-P n := by
  unfold P Matrix.charpoly
  rw [det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_succ,det_succ_column_zero (submatrix _ _ (Fin.succ 0).succAbove),Fin.sum_univ_succ]
  simp [jeffery,Fin.ext_iff,sub_eq_add_neg]
  congr 3<;>ext i j<;>simp [charmatrix_apply,diagonal_apply,jeffery,Fin.ext_iff,Fin.succAbove]

lemma p1 : P 1=X-1 := by simp [Matrix.charpoly,det_unique,jeffery]

lemma cf (m a t : ℕ) (ht : t ≤ 1) :
    (P (m+2*a+t)).coeff m = (-1:ℝ)^(a+t)*(m+a).choose a := by
  induction m generalizing a with
  | zero =>
    induction a with
    | zero => interval_cases t <;> simp [p1]
    | succ a ih =>
      rw [show 0+2*(a+1)+t=(0+2*a+t)+2 by omega,rP]
      simp_all
      ring
  | succ m ihm =>
    induction a with
    | zero =>
      interval_cases t
      · simpa using (jeffery (m+1)).charpoly_monic.coeff_natDegree
      · simpa [rP,coeff_eq_zero_of_natDegree_lt] using ihm 0
    | succ a iha =>
      rw [show m+1+2*(a+1)+t=(m+1+2*a+t)+2 by omega,rP,coeff_sub,coeff_X_mul,
        show m+1+2*a+t+1=m+2*(a+1)+t by omega,ihm,iha,show m+1+(a+1)=m+(a+1)+1 by omega,
        Nat.choose_succ_succ,show m+(a+1)=m+1+a by omega]
      push_cast
      ring

theorem rw' (n k : ℕ) (hk : k ≤ n) : (P n).coeff (n-k)=rowEntry n k := by
  have h := cf (n-k) (k/2) (k%2) (by omega)
  rw [show n-k+2*(k/2)+k%2=n by omega,show k/2+k%2=(k+1)/2 by omega,
    show n-k+k/2=n-(k+1)/2 by omega] at h
  unfold rowEntry
  push_cast
  rw [h]
  ring

lemma se (n : ℕ) (θ : ℝ) : (P n).eval (2*cos θ)*sin θ = sin ((n+1)*θ)-sin (n*θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num [p1,sin_two_mul]; ring
  | more n h0 h1 =>
    have u (x : ℝ) : sin (x+θ)+sin (x-θ)=2*cos θ*sin x := by rw [sin_add,sin_sub]; ring
    rw [rP,eval_sub,eval_mul,eval_X]
    push_cast at h1 ⊢
    linear_combination (norm := ring_nf) 2*cos θ*h1-h0+u ((n+1)*θ)-u ((n+2)*θ)

noncomputable abbrev A (n : ℕ) (j : Fin n) : ℝ := (2*j.val+1)*π/(2*n+1)

lemma ab (n : ℕ) (j : Fin n) : A n j ∈ Set.Ioo 0 π :=
  ⟨by positivity,(div_lt_iff₀ (by positivity)).2 (by nlinarith [mul_pos (sub_pos.2 (Nat.cast_lt (α := ℝ).2 j.2)) pi_pos])⟩

lemma ir (n : ℕ) (j : Fin n) : (P n).IsRoot (rootValue n j) := by
  have h := se n (A n j)
  rw [show (n+1)*A n j=π-n*A n j+j*(2*π) by field_simp; ring,sin_add_nat_mul_two_pi,sin_pi_sub,sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sin_pos_of_mem_Ioo (ab n j)).ne'

theorem rc (n : ℕ) (t : ℝ) : (P n).IsRoot t ↔ ∃ j : Fin n, t=rootValue n j := by
  classical
  have hP : P n ≠ 0 := (jeffery n).charpoly_monic.ne_zero
  refine ⟨fun ht => ?_,fun ⟨j,e⟩ => e ▸ ir n j⟩
  obtain ⟨j,-,h⟩ := surjOn_of_injOn_of_card_le (rootValue n) (s := univ) (t := (P n).roots.toFinset)
    (fun j _ => by simpa [hP] using ir n j)
    (fun i _ j _ h => by
      have := injOn_cos (Set.Ioo_subset_Icc_self (ab n i)) (Set.Ioo_subset_Icc_self (ab n j)) (mul_left_cancel₀ two_ne_zero h)
      field_simp at this
      exact Fin.ext (by exact_mod_cast (by linarith : (i:ℝ)=j)))
    (by simpa using (Multiset.toFinset_card_le _).trans ((P n).card_roots'.trans (by simp))) (by simpa [hP] using ht)
  exact ⟨j,h.symm⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a108299.main :=
  fun n _ => ⟨rw' n,rc n⟩
