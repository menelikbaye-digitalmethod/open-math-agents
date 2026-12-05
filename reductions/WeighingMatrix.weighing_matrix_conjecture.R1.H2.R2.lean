import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1

/-! Skew doubling removes every case with a suitable half-order skew witness.
An order-24 seed table removes all dyadic multiples of 24, including gaps in
the half-order construction. -/

-- Credit: @witeg4
open WeighingMatrix Matrix
namespace OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R2

/-- A finite collection of skew witnesses. -/
def H1 : Prop := ∀ k : ℕ, k < 24 → (∃ A : Matrix (Fin 24) (Fin 24) ℤ, IsWeighingMatrix k A ∧ A.transpose = -A)

/-- Cases outside the order-24 family with no skew witness at half the order. -/
def H2 : Prop := ∀ m w : ℕ, m % 2 = 0 → w % 2 = 1 → 4*(m/2) < w → w ≤ 4*m →
    (∀ s : ℕ, 4*m ≠ 24*2^s) → (¬ (∃ A : Matrix (Fin (2*m)) (Fin (2*m)) ℤ, IsWeighingMatrix (w/2) A ∧ A.transpose = -A)) →
    ∃ B, IsWeighingMatrix (n := 4*m) w B

private theorem pack {n k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : Fin n ≃ ι) (A : Matrix ι ι ℤ)
    (ent : ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1)
    (gram : A * A.transpose = (k : ℤ) • 1) (skew : A.transpose = -A) :
    (∃ A : Matrix (Fin n) (Fin n) ℤ, IsWeighingMatrix k A ∧ A.transpose = -A) := by
  refine ⟨A.submatrix e e, ⟨fun i j => ent (e i) (e j), ?_⟩, ?_⟩
  · change A.submatrix e e * A.transpose.submatrix e e = _
    rw [submatrix_mul_equiv, gram]
    change (k : ℤ) • (1 : Matrix ι ι ℤ).submatrix e e = _
    rw [submatrix_one_equiv]
  · change A.transpose.submatrix e e = _
    rw [skew]
    rfl

theorem evenLift {n k : ℕ} (h : (∃ A : Matrix (Fin n) (Fin n) ℤ, IsWeighingMatrix k A ∧ A.transpose = -A)) : (∃ A : Matrix (Fin (n+n)) (Fin (n+n)) ℤ, IsWeighingMatrix (k+k) A ∧ A.transpose = -A) := by
  obtain ⟨A,ha,hs⟩ := h
  apply pack finSumFinEquiv.symm (fromBlocks A A A (-A))
  · rintro (i|i) (j|j)
    exacts [ha.1 i j,ha.1 i j,ha.1 i j,ha.neg.1 i j]
  · simp [fromBlocks_transpose,fromBlocks_multiply,ha.2,← fromBlocks_one,fromBlocks_smul]
  · simp [fromBlocks_transpose,hs,fromBlocks_neg]

theorem oddLift {n k : ℕ} (h : (∃ A : Matrix (Fin n) (Fin n) ℤ, IsWeighingMatrix k A ∧ A.transpose = -A)) : (∃ A : Matrix (Fin (n+n)) (Fin (n+n)) ℤ, IsWeighingMatrix (k+k+1) A ∧ A.transpose = -A) := by
  obtain ⟨A,ha,hs⟩ := h
  have diag (i : Fin n) : A i i = 0 := by
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i i) hs
    change A i i = -(A i i) at hh
    omega
  apply pack finSumFinEquiv.symm (fromBlocks A (A+1) (A-1) (-A))
  · rintro (i|i) (j|j)
    · exact ha.1 i j
    · change (A+1) i j = _ ∨ _; by_cases e : i = j
      · subst j; simp [diag]
      · simpa [Matrix.one_apply,e] using ha.1 i j
    · change (A-1) i j = _ ∨ _; by_cases e : i = j
      · subst j; simp [diag]
      · simpa [Matrix.one_apply,e] using ha.1 i j
    · exact ha.neg.1 i j
  · have gram := ha.2
    rw [hs,mul_neg] at gram
    have sq : A*A = -((k:ℤ) • 1) := by rw [← gram,neg_neg]
    rw [fromBlocks_transpose,fromBlocks_multiply]
    simp only [transpose_add,transpose_sub,transpose_neg,transpose_one,hs,neg_neg]
    rw [← fromBlocks_one,fromBlocks_smul]
    apply fromBlocks_inj.mpr
    simp [mul_add,mul_sub,add_mul,sub_mul,sq,add_smul] <;> abel <;> simp
  · rw [fromBlocks_transpose,fromBlocks_neg]
    simp [hs,sub_eq_add_neg,add_comm]

private theorem dyadic24 (base : H1) (s k : ℕ) (hk : k < 24 * 2^s) : (∃ A : Matrix (Fin (24 * 2^s)) (Fin (24 * 2^s)) ℤ, IsWeighingMatrix k A ∧ A.transpose = -A) := by
  induction s generalizing k with
  | zero => simpa using base k (by simpa using hk)
  | succ s ih =>
    rw [show 24 * 2^(s+1) = 24 * 2^s + 24 * 2^s by ring] at hk ⊢
    have h := ih (k/2) (by omega)
    obtain e|e : k = k/2+k/2 ∨ k = k/2+k/2+1 := by omega
    · exact e ▸ evenLift h
    · exact e ▸ oddLift h

theorem main : H1 → H2 → OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1.H2 := by
  intro base remaining m w hm hw low high
  by_cases shape : ∃ s : ℕ, 4*m = 24*2^s
  · obtain ⟨s,hs⟩ := shape
    have lt0 : w < 4*m := by omega
    have lt : w < 24*2^s := hs ▸ lt0
    obtain ⟨A,hA,_⟩ := dyadic24 base s w lt
    rw [hs]
    exact ⟨A,hA⟩
  · by_cases seed : (∃ A : Matrix (Fin (2*m)) (Fin (2*m)) ℤ, IsWeighingMatrix (w/2) A ∧ A.transpose = -A)
    · obtain ⟨B,hB,_⟩ := oddLift seed
      have hn : 2*m+2*m = 4*m := by omega
      have hk : w/2+w/2+1 = w := by omega
      rw [← hn,← hk]
      exact ⟨B,hB⟩
    · exact remaining m w hm hw low high (fun s hs => shape ⟨s,hs⟩) seed

end OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R2
