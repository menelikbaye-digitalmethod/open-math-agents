import OMAStatements.S_arxiv_1805_03603

-- Proposition 3.2 of arXiv:1805.03603, following the paper: with M(a) the block matrix
-- [[0, 1], [1, a]] and Pi = M(A 0) * ... * M(A m), the bottom row of Pi is (P_m, P_{m+1}) and
-- (Q_{m+1}, Q_m(shifted)) * Pi = (1, 0). Hence [[Q_{m+1}, Q_m(shifted)], [0, 1]] * Pi equals
-- [[1, 0], [P_m, P_{m+1}]],
-- and taking determinants gives the claim, since det M(a) = (-1)^n.

namespace OMA.Proof_arxiv_1805_03603

open Matrix OMA.S_arxiv_1805_03603

variable {K : Type} [Field K] {n : ℕ}

/-- The block matrix [[0, 1], [1, a]]. -/
def M (a : Matrix (Fin n) (Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  @fromBlocks (Fin n) (Fin n) (Fin n) (Fin n) K 0 1 1 a

/-- The product M(A 0) * ... * M(A (m-1)). -/
def Pi (A : ℕ → Matrix (Fin n) (Fin n) K) : ℕ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K
  | 0 => 1
  | (m + 1) => Pi A m * M (A m)

theorem Pi_succ' (A : ℕ → Matrix (Fin n) (Fin n) K) (m : ℕ) :
    Pi A (m + 1) = M (A 0) * Pi (fun i => A (i + 1)) m := by
  induction m with
  | zero => simp [Pi]
  | succ m ih =>
    rw [Pi, ih, Pi, Matrix.mul_assoc]

theorem det_M (a : Matrix (Fin n) (Fin n) K) : (M a).det = (-1) ^ n := by
  have h : M a * @fromBlocks (Fin n) (Fin n) (Fin n) (Fin n) K 1 0 1 1 = @fromBlocks (Fin n) (Fin n) (Fin n) (Fin n) K 1 1 (1 + a) a := by
    simp [M, fromBlocks_multiply, add_comm]
  have h2 : (M a * @fromBlocks (Fin n) (Fin n) (Fin n) (Fin n) K (1 : Matrix (Fin n) (Fin n) K) 0 1 1).det = (-1) ^ n := by
    rw [h, det_fromBlocks_one₁₁]
    have : a - (1 + a) * 1 = -1 := by simp
    rw [this, det_neg, det_one]
    simp
  rw [det_mul, det_fromBlocks_zero₁₂] at h2
  simpa using h2

theorem det_Pi (A : ℕ → Matrix (Fin n) (Fin n) K) (m : ℕ) : (Pi A m).det = ((-1) ^ n) ^ m := by
  induction m with
  | zero => simp [Pi]
  | succ m ih => rw [Pi, det_mul, ih, det_M, pow_succ]

theorem rowP (A : ℕ → Matrix (Fin n) (Fin n) K) (m : ℕ) :
    @fromBlocks (Fin n) (Fin n) (Fin n) (Fin n) K 0 0 0 1 * Pi A (m + 1) = @fromBlocks (Fin n) (Fin n) (Fin n) (Fin n) K 0 0 (P A m) (P A (m + 1)) := by
  induction m with
  | zero => simp [Pi, M, P, fromBlocks_multiply]
  | succ m ih =>
    rw [Pi, ← Matrix.mul_assoc, ih]
    simp [M, P, fromBlocks_multiply, add_comm]

theorem rowQ (m : ℕ) : ∀ A : ℕ → Matrix (Fin n) (Fin n) K,
    @fromBlocks (Fin n) (Fin n) (Fin n) (Fin n) K (Q A (m + 1)) (Q (fun i => A (i + 1)) m) 0 0 * Pi A (m + 1)
      = @fromBlocks (Fin n) (Fin n) (Fin n) (Fin n) K 1 0 0 0 := by
  induction m with
  | zero => intro A; simp [Pi, M, Q, fromBlocks_multiply]
  | succ m ih =>
    intro A
    rw [Pi_succ', ← Matrix.mul_assoc, ← ih (fun i => A (i + 1))]
    congr 1
    simp [M, Q, fromBlocks_multiply]

end OMA.Proof_arxiv_1805_03603

open Matrix OMA.S_arxiv_1805_03603 OMA.Proof_arxiv_1805_03603 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1805_03603.main := by
  intro K _ n m A
  cases m with
  | zero => simp [P, Q]
  | succ m =>
    have h : @fromBlocks (Fin n) (Fin n) (Fin n) (Fin n) K (Q A (m + 1)) (Q (fun i => A (i + 1)) m) 0 1 * Pi A (m + 1)
        = @fromBlocks (Fin n) (Fin n) (Fin n) (Fin n) K 1 0 (P A m) (P A (m + 1)) := by
      have e1 : @fromBlocks (Fin n) (Fin n) (Fin n) (Fin n) K (Q A (m + 1)) (Q (fun i => A (i + 1)) m) 0 1
          = @fromBlocks (Fin n) (Fin n) (Fin n) (Fin n) K (Q A (m + 1)) (Q (fun i => A (i + 1)) m) 0 0 + @fromBlocks (Fin n) (Fin n) (Fin n) (Fin n) K 0 0 0 1 := by
        simp [fromBlocks_add]
      rw [e1, Matrix.add_mul, rowQ, rowP, fromBlocks_add]
      simp
    have hd := congrArg Matrix.det h
    rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_Pi] at hd
    rw [← pow_mul, det_one, mul_one, one_mul] at hd
    rw [← hd, mul_comm (m + 1) n, mul_comm]
