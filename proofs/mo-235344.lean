import OMAStatements.S_mo_235344

open Matrix OMA.S_mo_235344

namespace N0

private def left : Matrix (Fin 6) (Fin 6) ℚ :=
  !![-4 / 3, -1 / 3, 5 / 3, 1 / 3, 1 / 3, 1 / 3;
    5 / 3, 2 / 3, -7 / 3, 1 / 3, 1 / 3, 1 / 3;
    -1 / 3, -1 / 3, 2 / 3, 1 / 3, 1 / 3, 1 / 3;
    1 / 3, 1 / 3, 1 / 3, -1 / 3, -1 / 3, 2 / 3;
    1 / 3, 1 / 3, 1 / 3, 2 / 3, -1 / 3, -1 / 3;
    1 / 3, 1 / 3, 1 / 3, -1 / 3, 2 / 3, -1 / 3]

private def right : Matrix (Fin 6) (Fin 6) ℚ :=
  !![-4 / 3, -1 / 3, 5 / 3, 1 / 3, 1 / 3, 1 / 3;
    5 / 3, 2 / 3, -7 / 3, 1 / 3, 1 / 3, 1 / 3;
    -1 / 3, -1 / 3, 2 / 3, 1 / 3, 1 / 3, 1 / 3;
    1 / 3, 1 / 3, 1 / 3, -1 / 3, 2 / 3, -1 / 3;
    1 / 3, 1 / 3, 1 / 3, -1 / 3, -1 / 3, 2 / 3;
    1 / 3, 1 / 3, 1 / 3, 2 / 3, -1 / 3, -1 / 3]

def Q0 : {n : ℕ} → Matrix (Fin n) (Fin n) ℚ → ℚ
  | 0, _ => 1
  | n + 1, A => (List.ofFn fun j : Fin (n + 1) =>
      (-1) ^ (j : ℕ) * A 0 j * Q0 (A.submatrix Fin.succ j.succAbove)).sum

lemma Q1 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    Q0 A = A.det := by
  induction n with
  | zero => simp [Q0]
  | succ n ih => rw [Matrix.det_succ_row_zero]; simp only [Q0, List.sum_ofFn, ih]

private def select (s : Finset (Fin 6)) (i : Fin s.card) : Fin 6 :=
  s.sort[i]'(by rw [Finset.length_sort]; exact i.isLt)

def Q4 (M : Matrix (Fin 6) (Fin 6) ℚ) (l : List (Fin 6)) :
    Matrix (Fin l.length) (Fin l.length) ℚ :=
  fun i j => M l[i.val] l[j.val]

private def marked (f : Fin 6 → Bool) : List (Fin 6) :=
  (List.finRange 6).filter f

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Q5 :
    ∀ f : Fin 6 → Bool,
      Q0 (Q4 left (marked f)) = Q0 (Q4 right (marked f)) := by
  intro f
  have hf : f = ![f 0, f 1, f 2, f 3, f 4, f 5] := by
    funext i
    fin_cases i <;> rfl
  rw [hf]
  generalize f 0 = b0, f 1 = b1, f 2 = b2, f 3 = b3, f 4 = b4, f 5 = b5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    decide +kernel

private lemma minors (s : Finset (Fin 6)) :
    (left.submatrix (select s) (select s)).det =
      (right.submatrix (select s) (select s)).det := by
  have hs : marked (fun i => decide (i ∈ s)) = s.sort := by
    refine (((List.sortedLT_finRange 6).pairwise.filter _).sortedLT).eq_of_mem_iff (s.sortedLT_sort) ?_
    intro x
    simp
  have h := Q5 (fun i => decide (i ∈ s))
  rw [hs, Q1, Q1] at h
  let e : Fin s.card ≃ Fin s.sort.length := finCongr (Finset.length_sort (s := s) (fun a b => a ≤ b)).symm
  have he (M : Matrix (Fin 6) (Fin 6) ℚ) :
      (Q4 M s.sort).submatrix e e = M.submatrix (select s) (select s) := by
    ext i j
    rfl
  rw [← he, ← he, Matrix.det_submatrix_equiv_self, Matrix.det_submatrix_equiv_self]
  exact h

lemma Q7 :
    ∀ i j : Fin 6, (left * right) i j = (1 : Matrix (Fin 6) (Fin 6) ℚ) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

lemma Q2 : ∀ i j : Fin 6, left i j ≠ 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private noncomputable def A := left.map (Rat.castHom ℝ)
private noncomputable def B := right.map (Rat.castHom ℝ)

lemma Q8 : A * B = 1 := by
  rw [A, B, ← Matrix.map_mul]
  have h : left * right = 1 := Matrix.ext Q7
  rw [h]
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

lemma Q3 : A⁻¹ = B := Matrix.inv_eq_right_inv Q8

lemma Q9 : IsUnit A.det := by
  have h : A.det * B.det = 1 := by rw [← Matrix.det_mul, Q8, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (by intro h0; rw [h0, zero_mul] at h; exact zero_ne_one h)

private lemma irreducible : IrreducibleSupport A := by
  intro s hs hproper
  obtain ⟨i, hi⟩ := hs
  have hout : ∃ j, j ∉ s := by
    by_contra! hall
    exact hproper (Finset.eq_univ_of_forall hall)
  obtain ⟨j, hj⟩ := hout
  refine ⟨i, hi, j, hj, ?_⟩
  simpa [A] using Q2 i j

lemma Q6 (s : Finset (Fin 6)) :
    principalMinor A s = principalMinor A⁻¹ s := by
  rw [Q3]
  have h := minors s
  unfold principalMinor A B
  change ((Rat.castHom ℝ).mapMatrix (left.submatrix (select s) (select s))).det =
    ((Rat.castHom ℝ).mapMatrix (right.submatrix (select s) (select s))).det
  rw [← RingHom.map_det, ← RingHom.map_det, h]

private lemma obstruction (d : Fin 6 → ℝ) (hd : ∀ i, d i ≠ 0) :
    ¬ (A * diagonal d = diagonal d * A⁻¹ ∨
        A.transpose * diagonal d = diagonal d * A⁻¹) := by
  rw [Q3]
  rintro (h | h)
  · have h1 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 0 3) h
    have h2 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 3 4) h
    have h3 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 4 0) h
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1 h2 h3
    change ((1 / 3 : ℚ) : ℝ) * d 3 = d 0 * ((1 / 3 : ℚ) : ℝ) at h1
    change ((-1 / 3 : ℚ) : ℝ) * d 4 = d 3 * ((2 / 3 : ℚ) : ℝ) at h2
    change ((1 / 3 : ℚ) : ℝ) * d 0 = d 4 * ((1 / 3 : ℚ) : ℝ) at h3
    norm_num at h1 h2 h3
    exact hd 0 (by linarith)
  · have h1 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 0 1) h
    have h2 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 1 2) h
    have h3 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 2 0) h
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1 h2 h3
    change ((5 / 3 : ℚ) : ℝ) * d 1 = d 0 * ((-1 / 3 : ℚ) : ℝ) at h1
    change ((-1 / 3 : ℚ) : ℝ) * d 2 = d 1 * ((-7 / 3 : ℚ) : ℝ) at h2
    change ((5 / 3 : ℚ) : ℝ) * d 0 = d 2 * ((-1 / 3 : ℚ) : ℝ) at h3
    norm_num at h1 h2 h3
    exact hd 0 (by linarith)

lemma counterexample : ¬ (type_of% @OMA.S_mo_235344.main) := by
  intro h
  obtain ⟨d, hd, hsim⟩ := h 6 A Q9 irreducible Q6
  exact obstruction d hd hsim

end N0

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235344.main) :=
  N0.counterexample
