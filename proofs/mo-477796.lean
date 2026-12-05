import OMAStatements.S_mo_477796

open OMA.S_mo_477796
open scoped BigOperators Matrix

private theorem push_notMem (c : Fin 7 → SpinMatrix)
    (anti : ∀ i j, i ≠ j → c i * c j = -(c j * c i))
    (j : Fin 7) (l : List (Fin 7)) (hj : j ∉ l) :
    word c l * c j = (-1 : ℂ)^l.length • (c j * word c l) := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    have hji : j ≠ i ∧ j ∉ l := by simpa [List.mem_cons] using hj
    rw [word, mul_assoc, ih hji.2, Matrix.mul_smul, ← mul_assoc, anti _ _ hji.1.symm,
      neg_mul, mul_assoc]
    simp [pow_succ]

private theorem push_mem (c : Fin 7 → SpinMatrix)
    (anti : ∀ i j, i ≠ j → c i * c j = -(c j * c i))
    (j : Fin 7) (l : List (Fin 7)) (hl : l.Nodup) (hj : j ∈ l) :
    word c l * c j = (-1 : ℂ)^(l.length+1) • (c j * word c l) := by
  induction l with
  | nil => simp at hj
  | cons i l ih =>
    have hn := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hj with rfl | hj'
    · rw [word, mul_assoc, push_notMem c anti _ _ hn.1, Matrix.mul_smul, ← mul_assoc]
      simp [pow_succ]
    · have hji : i ≠ j := fun h => hn.1 (h ▸ hj')
      rw [word, mul_assoc, ih hn.2 hj', Matrix.mul_smul, ← mul_assoc, anti _ _ hji,
        neg_mul, mul_assoc]
      simp [pow_succ]

private def adjSign : ℕ → ℂ
  | 0 => 1
  | n + 1 => (-1)^(n+1) * adjSign n

private theorem adj_word (c : Fin 7 → SpinMatrix)
    (skew : ∀ i, (c i)ᴴ = -(c i))
    (anti : ∀ i j, i ≠ j → c i * c j = -(c j * c i))
    (l : List (Fin 7)) (hl : l.Nodup) :
    (word c l)ᴴ = adjSign l.length • word c l := by
  induction l with
  | nil => simp [word, adjSign]
  | cons i l ih =>
    have hn := List.nodup_cons.mp hl
    rw [word, Matrix.conjTranspose_mul, skew, ih hn.2, Matrix.smul_mul, mul_neg,
      push_notMem c anti _ _ hn.1]
    simp [adjSign, pow_succ, mul_smul, mul_comm]

private theorem unit_word (c : Fin 7 → SpinMatrix)
    (sq : ∀ i, c i * c i = -1) (skew : ∀ i, (c i)ᴴ = -(c i)) (l : List (Fin 7)) :
    (word c l)ᴴ * word c l = 1 := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    simp only [word, Matrix.conjTranspose_mul, mul_assoc, skew]
    rw [← mul_assoc (-(c i)) (c i), neg_mul, sq, neg_neg, one_mul, ih]

private theorem spin_hermitian (c : Fin 7 → SpinMatrix) (skew : ∀ i, (c i)ᴴ = -(c i))
    (anti : ∀ i j, i ≠ j → c i * c j = -(c j * c i)) (s : EvenSets) :
    (spinWord c s)ᴴ = spinWord c s := by
  have hc : s.val.card ≤ 7 := by simpa using s.val.card_le_univ
  obtain ⟨k, hk⟩ := s.property
  change s.val.card = k + k at hk
  have hd : s.val.card = 0 ∨ s.val.card = 2 ∨ s.val.card = 4 ∨ s.val.card = 6 := by omega
  unfold spinWord
  rw [Matrix.conjTranspose_smul, adj_word c skew anti _ (Finset.sort_nodup _ _),
    Finset.length_sort, smul_smul]
  rcases hd with h | h | h | h <;> rw [h] <;> norm_num [phase, adjSign, Complex.conj_I]

private theorem spin_unit (c : Fin 7 → SpinMatrix)
    (sq : ∀ i, c i * c i = -1) (skew : ∀ i, (c i)ᴴ = -(c i)) (s : EvenSets) :
    (spinWord c s)ᴴ * spinWord c s = 1 := by
  unfold spinWord
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, unit_word c sq skew]
  unfold phase
  split <;> simp [Complex.conj_I, Complex.I_mul_I]

private theorem commute_spin (c : Fin 7 → SpinMatrix)
    (anti : ∀ i j, i ≠ j → c i * c j = -(c j * c i)) (s : EvenSets) (i : Fin 7) :
    spinWord c s * c i = if i ∈ s.val then -(c i * spinWord c s) else c i * spinWord c s := by
  unfold spinWord
  rw [Matrix.smul_mul, Matrix.mul_smul]
  have he := s.property.neg_one_pow (α := ℂ)
  by_cases h : i ∈ s.val
  · rw [if_pos h, push_mem c anti _ _ (Finset.sort_nodup _ _) (by simpa using h),
      Finset.length_sort, pow_succ, he, one_mul, neg_smul, one_smul, smul_neg]
  · rw [if_neg h, push_notMem c anti _ _ (by simpa using h), Finset.length_sort, he, one_smul]

private theorem trace_ortho (c : Fin 7 → SpinMatrix)
    (sq : ∀ i, c i * c i = -1) (skew : ∀ i, (c i)ᴴ = -(c i))
    (anti : ∀ i j, i ≠ j → c i * c j = -(c j * c i)) (s t : EvenSets) :
    Matrix.trace ((spinWord c s)ᴴ * spinWord c t) = if s = t then 8 else 0 := by
  classical
  by_cases hst : s = t
  · subst t
    rw [if_pos rfl, spin_unit c sq skew, Matrix.trace_one]
    norm_num
  rw [if_neg hst, spin_hermitian c skew anti]
  have hdiff : ∃ i : Fin 7, (i ∈ s.val ∧ i ∉ t.val) ∨ (i ∈ t.val ∧ i ∉ s.val) := by
    by_contra! h
    apply hst
    apply Subtype.ext
    ext i
    exact ⟨(h i).1, (h i).2⟩
  obtain ⟨i, hi⟩ := hdiff
  have hs := commute_spin c anti s i
  have ht := commute_spin c anti t i
  let X := spinWord c s * spinWord c t
  have hx : X * c i = -(c i * X) := by
    dsimp [X]
    rcases hi with ⟨hs', ht'⟩ | ⟨ht', hs'⟩
    · rw [if_pos hs'] at hs
      rw [if_neg ht'] at ht
      rw [mul_assoc, ht, ← mul_assoc, hs, neg_mul, mul_assoc]
    · rw [if_neg hs'] at hs
      rw [if_pos ht'] at ht
      rw [mul_assoc, ht, mul_neg, ← mul_assoc, hs, mul_assoc]
  have h₁ : Matrix.trace ((X * c i) * c i) = -Matrix.trace X := by
    rw [mul_assoc, sq, mul_neg, mul_one, Matrix.trace_neg]
  have h₂ : Matrix.trace ((X * c i) * c i) = Matrix.trace X := by
    rw [hx, neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm (c i * X) (c i),
      ← mul_assoc, sq, neg_mul, one_mul, Matrix.trace_neg, neg_neg]
  change Matrix.trace X = 0
  linear_combination (h₂.symm.trans h₁) / 2

private theorem coord_sum (c : Fin 7 → SpinMatrix)
    (orth : ∀ s t : EvenSets,
      Matrix.trace ((spinWord c s)ᴴ * spinWord c t) = if s = t then 8 else 0)
    (a : EvenSets → ℂ) (s : EvenSets) :
    spinCoord c (∑ t : EvenSets, a t • spinWord c t) s = a s := by
  classical
  unfold spinCoord
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, orth,
    smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

private theorem count_even : Fintype.card EvenSets = 64 := by decide

private theorem expansion (c : Fin 7 → SpinMatrix)
    (orth : ∀ s t : EvenSets,
      Matrix.trace ((spinWord c s)ᴴ * spinWord c t) = if s = t then 8 else 0) :
    ∀ A : SpinMatrix, A = ∑ s : EvenSets, spinCoord c A s • spinWord c s := by
  have hli : LinearIndependent ℂ (spinWord c) := by
    rw [linearIndependent_iff_injective_fintypeLinearCombination]
    intro a b hab
    funext s
    have hh := congrArg (fun A => spinCoord c A s) hab
    simpa [Fintype.linearCombination_apply, coord_sum c orth] using hh
  have hcard : Fintype.card EvenSets = Module.finrank ℂ SpinMatrix := by
    norm_num [count_even, Module.finrank_matrix]
  let B := Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' hcard).ge
  intro A
  have hex : A = ∑ s : EvenSets, (B.repr A s) • spinWord c s := by
    simpa [B] using (B.sum_repr A).symm
  have hcoeff (s : EvenSets) : spinCoord c A s = B.repr A s := by
    conv_lhs => rw [hex]
    exact coord_sum c orth _ _
  conv_rhs => simp only [hcoeff]
  exact hex

theorem OMA.solution : type_of% @OMA.S_mo_477796.main := by
  classical
  intro c sq skew anti
  have herm := spin_hermitian c skew anti
  have orth := trace_ortho c sq skew anti
  have exp := expansion c orth
  refine ⟨herm, orth, exp, ?_, ?_, ?_⟩
  · intro A a
    refine ⟨fun ha => funext (fun s => ?_), fun ha => ha ▸ exp A⟩
    rw [ha, coord_sum c orth]
  · intro A hA s
    have h := Matrix.trace_conjTranspose ((spinWord c s)ᴴ * A)
    rw [Matrix.conjTranspose_mul, hA, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm] at h
    rw [herm s] at h
    have hi := congrArg Complex.im h
    have hz : (Matrix.trace ((spinWord c s)ᴴ * A)).im = 0 := by
      rw [herm s]
      simp only [Complex.star_def, Complex.conj_im] at hi
      linarith
    simp [spinCoord, hz]
  · intro A
    simp [spinCoord, spinWord, emptySet, phase, word]
