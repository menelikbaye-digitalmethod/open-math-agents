import OMAStatements.S_mo_221918

open Matrix Finset

theorem OMA.solution : type_of% @OMA.S_mo_221918.main := by
  intro k C hk hValid
  let n : ℕ := 2 * k
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun _ _ => 1)
  have hspec := hValid n A
  have hn_pos : 0 < n := by omega
  have htraceA : A.trace = (n : ℝ) := by
    simp [Matrix.trace, Matrix.diag, A]
  have hAA : A * A = (n : ℝ) • A := by
    ext i j
    simp [Matrix.mul_apply, A]
  have hAT : A.transpose = A := by
    ext i j
    rfl
  have hAAT : A * A.transpose = (n : ℝ) • A := by
    rw [hAT, hAA]
  have hpow : ∀ m : ℕ, 1 ≤ m → (A * A.transpose) ^ m = ((n : ℝ) ^ (2 * m - 1)) • A := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
      · simp [hAAT]
      · rw [pow_succ, ih hmpos, hAAT, smul_mul_smul_comm, hAA, smul_smul]
        congr 1
        have h1 : 2 * (m + 1) - 1 = (2 * m - 1) + 2 := by omega
        rw [h1, pow_add, sq]
        ring
  have htr1 : (A * A.transpose).trace = (n : ℝ) ^ 2 := by
    rw [hAAT, Matrix.trace_smul, htraceA, smul_eq_mul, sq]
  have htr2 : ((A * A.transpose) ^ k).trace = (n : ℝ) ^ (2 * k) := by
    rw [hpow k hk, Matrix.trace_smul, htraceA, smul_eq_mul]
    have h1 : 2 * k = (2 * k - 1) + 1 := by omega
    conv_rhs => rw [h1, pow_succ]
  let st : Fin n → Bool := fun _ => true
  let sf : Fin n → Bool := fun _ => false
  have hne : st ≠ sf := by
    intro h
    have := congr_fun h ⟨0, hn_pos⟩
    simp [st, sf] at this
  have hquad_t : OMA.S_mo_221918.quad A st = (n : ℝ) ^ 2 := by
    simp [OMA.S_mo_221918.quad, OMA.S_mo_221918.sign, A, st, sq]
  have hquad_f : OMA.S_mo_221918.quad A sf = (n : ℝ) ^ 2 := by
    simp [OMA.S_mo_221918.quad, OMA.S_mo_221918.sign, A, sf, sq]
  have hsum_ge :
      |OMA.S_mo_221918.quad A st - A.trace| ^ (2 * k) +
        |OMA.S_mo_221918.quad A sf - A.trace| ^ (2 * k) ≤
      ∑ s : Fin n → Bool, |OMA.S_mo_221918.quad A s - A.trace| ^ (2 * k) := by
    have hsub : ({st, sf} : Finset (Fin n → Bool)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun s : Fin n → Bool => |OMA.S_mo_221918.quad A s - A.trace| ^ (2 * k))
      hsub (fun s _ _ => pow_nonneg (abs_nonneg _) _)
    rw [Finset.sum_pair hne] at hle
    exact hle
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have habs : |(n : ℝ) ^ 2 - (n : ℝ)| = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [abs_of_nonneg (by nlinarith)]
    ring
  rw [hquad_t, hquad_f, htraceA, habs, mul_pow] at hsum_ge
  rw [htr1, htr2, htraceA, ← pow_mul] at hspec
  have hpos : 0 < 2 * (n : ℝ) ^ (2 * k) := by positivity
  have hcomb : 2 * (n : ℝ) ^ (2 * k) * ((n : ℝ) - 1) ^ (2 * k) ≤
      2 * (n : ℝ) ^ (2 * k) * (2 ^ (2 * k) * C) := by
    have hn_eq : (2 : ℝ) ^ n = (2 : ℝ) ^ (2 * k) := rfl
    rw [hn_eq] at hspec
    linarith
  exact le_of_mul_le_mul_left hcomb hpos
