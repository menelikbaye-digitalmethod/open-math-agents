import OMAStatements.S_mo_514613

namespace OMA.R_mo_514613_R2

open Matrix OMA.S_mo_514613

private def extendOne {I : Type*} (j : Fin 2) : I ⊕ Unit → I ⊕ Fin 2 :=
  Sum.map id (fun _ => j)

private theorem condensation {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix (I ⊕ Fin 2) (I ⊕ Fin 2) ℚ)
    (h : M.toBlocks₁₁.det ≠ 0) :
    M.toBlocks₁₁.det * M.det =
      (M.submatrix (extendOne 0) (extendOne 0)).det * (M.submatrix (extendOne 1) (extendOne 1)).det -
      (M.submatrix (extendOne 0) (extendOne 1)).det * (M.submatrix (extendOne 1) (extendOne 0)).det := by
  classical
  let K := M.toBlocks₁₁
  let B := M.toBlocks₁₂
  let C := M.toBlocks₂₁
  let D := M.toBlocks₂₂
  let _ : Invertible K := Matrix.invertibleOfIsUnitDet K (isUnit_iff_ne_zero.mpr h)
  let S := D - C * ⅟K * B
  have full : M.det = K.det * S.det := by
    conv_lhs => rw [← fromBlocks_toBlocks M]
    exact det_fromBlocks₁₁ _ _ _ _
  have entry (u v : Fin 2) : (M.submatrix (extendOne u) (extendOne v)).det = K.det * S u v := by
    let B' : Matrix I Unit ℚ := B.submatrix id (fun _ => v)
    let C' : Matrix Unit I ℚ := C.submatrix (fun _ => u) id
    let D' : Matrix Unit Unit ℚ := D.submatrix (fun _ => u) (fun _ => v)
    have m : M.submatrix (extendOne u) (extendOne v) = fromBlocks K B' C' D' := by
      ext i j; cases i <;> cases j <;> rfl
    rw [m, det_fromBlocks₁₁, det_unique (D' - C' * ⅟K * B')]
    rfl
  rw [full,det_fin_two,entry,entry,entry,entry]
  ring

private def allPos (n : ℕ) : Fin n ⊕ Fin 2 → Fin (n+2) :=
  Sum.elim (fun i => i.succ.castSucc) (fun e => if e = 0 then 0 else Fin.last (n+1))

private noncomputable def allOrder (n : ℕ) : (Fin n ⊕ Fin 2) ≃ Fin (n+2) := by
  apply Equiv.ofBijective (allPos n)
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, by simp⟩
  intro a b h
  cases a with
  | inl i =>
    cases b with
    | inl j => exact congrArg Sum.inl (Fin.ext (by simpa [allPos] using congrArg Fin.val h))
    | inr j =>
      have e := congrArg Fin.val h
      fin_cases j
      · change i.val + 1 = 0 at e; omega
      · change i.val + 1 = n+1 at e; omega
  | inr i =>
    cases b with
    | inl j =>
      have e := congrArg Fin.val h
      fin_cases i
      · change 0 = j.val + 1 at e; omega
      · change n+1 = j.val + 1 at e; omega
    | inr j =>
      have e := congrArg Fin.val h
      fin_cases i <;> fin_cases j
      · rfl
      · change 0 = n+1 at e; omega
      · change n+1 = 0 at e; omega
      · rfl

private noncomputable def leftOrder (n : ℕ) : (Fin n ⊕ Unit) ≃ Fin (n+1) :=
  (Equiv.sumComm _ _).trans ((Equiv.sumCongr (Fintype.equivFinOfCardEq (by simp : Fintype.card Unit = 1))
      (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (Nat.add_comm _ _))))

private noncomputable def rightOrder (n : ℕ) : (Fin n ⊕ Unit) ≃ Fin (n+1) :=
  (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFinOfCardEq (by simp : Fintype.card Unit = 1))).trans
    finSumFinEquiv

private theorem left_pos {n : ℕ} (i : Fin n ⊕ Unit) :
    allPos n (extendOne 0 i) = (leftOrder n i).castSucc := by
  cases i with
  | inl j => apply Fin.ext; simp [allPos,extendOne,leftOrder]
  | inr j => apply Fin.ext; simp [allPos,extendOne,leftOrder]

private theorem right_pos {n : ℕ} (i : Fin n ⊕ Unit) :
    allPos n (extendOne 1 i) = (rightOrder n i).succ := by
  cases i with
  | inl j => apply Fin.ext; simp [allPos,extendOne,rightOrder]
  | inr j => apply Fin.ext; simp [allPos,extendOne,rightOrder]


private theorem symmetric_entry (n : ℕ) (i j : Fin n) : A n i j = A n j i := by
  simp only [A, of_apply]
  rw [show (j : ℤ) - i = -((i : ℤ) - j) by ring, Int.natAbs_neg]

/-- For a nonsingular interior, the two overlapping minors give the
Desnanot–Jacobi identity specialized to the prime-difference matrices. -/
theorem prime_condensation (n : ℕ) (h : (A n).det ≠ 0) :
    (A n).det * (A (n+2)).det = (A (n+1)).det ^ 2 - ((A (n+2)).submatrix
      (Fin.lastCases 0 (fun i : Fin n => i.succ.castSucc))
      (Fin.lastCases (Fin.last (n+1)) (fun i : Fin n => i.succ.castSucc))).det ^ 2 := by
  let mixed := ((A (n+2)).submatrix
      (Fin.lastCases 0 (fun i : Fin n => i.succ.castSucc))
      (Fin.lastCases (Fin.last (n+1)) (fun i : Fin n => i.succ.castSucc))).det
  let M := (A (n+2)).submatrix (allPos n) (allPos n)
  have mid : M.toBlocks₁₁ = A n := by
    ext i j
    change A (n+2) i.succ.castSucc j.succ.castSucc = A n i j
    simp [A]
  have full : M.det = (A (n+2)).det := det_submatrix_equiv_self (allOrder n) _
  have left : (M.submatrix (extendOne 0) (extendOne 0)).det = (A (n+1)).det := by
    have eq : M.submatrix (extendOne 0) (extendOne 0) =
        (A (n+1)).submatrix (leftOrder n) (leftOrder n) := by
      ext i j
      change A (n+2) (allPos n (extendOne 0 i)) (allPos n (extendOne 0 j)) = _
      rw [left_pos,left_pos]
      rfl
    rw [eq,det_submatrix_equiv_self]
  have right : (M.submatrix (extendOne 1) (extendOne 1)).det = (A (n+1)).det := by
    have eq : M.submatrix (extendOne 1) (extendOne 1) =
        (A (n+1)).submatrix (rightOrder n) (rightOrder n) := by
      ext i j
      change A (n+2) (allPos n (extendOne 1 i)) (allPos n (extendOne 1 j)) = _
      rw [right_pos,right_pos]
      simp [A]
    rw [eq,det_submatrix_equiv_self]
  have crossForward : (M.submatrix (extendOne 0) (extendOne 1)).det = mixed := by
    let E : Fin n ⊕ Unit ≃ Fin (n+1) := rightOrder n
    let L : Fin (n+1) → Fin (n+2) := Fin.lastCases (0 : Fin (n+2)) (fun i : Fin n => i.succ.castSucc)
    let R : Fin (n+1) → Fin (n+2) := Fin.lastCases (Fin.last (n+1)) (fun i : Fin n => i.succ.castSucc)
    have el (j : Fin n) : E (.inl j) = j.castSucc := rfl
    have er (j : Unit) : E (.inr j) = Fin.last n := by
      apply Fin.ext
      simp [E, rightOrder]
    have l (i : Fin n ⊕ Unit) : allPos n (extendOne 0 i) = L (E i) := by
      cases i with
      | inl j => rw [el]; simp [L, allPos, extendOne]
      | inr j => rw [er]; simp [L, allPos, extendOne]
    have r (i : Fin n ⊕ Unit) : allPos n (extendOne 1 i) = R (E i) := by
      cases i with
      | inl j => rw [el]; simp [R, allPos, extendOne]
      | inr j => rw [er]; simp [R, allPos, extendOne]
    have eq : M.submatrix (extendOne 0) (extendOne 1) =
        ((A (n+2)).submatrix L R).submatrix E E := by
      ext i j
      change A (n+2) (allPos n (extendOne 0 i)) (allPos n (extendOne 1 j)) = _
      rw [l,r]
      rfl
    rw [eq, det_submatrix_equiv_self]
  have cross : (M.submatrix (extendOne 1) (extendOne 0)).det = mixed := by
    rw [← crossForward, ← det_transpose (M.submatrix (extendOne 1) (extendOne 0))]
    congr 1
    ext i j
    exact symmetric_entry _ _ _
  have result := condensation M (mid ▸ h)
  rw [mid, full, left, right, cross, crossForward] at result
  simpa only [pow_two] using result

private theorem base4 : (A 4).det ≠ 0 := by
  apply Matrix.det_ne_zero_of_right_inverse (B := (!![0, 0, 1, 0; 0, 0, -1, 1; 1, -1, 0, 0; 0, 1, 0, 0] : Matrix (Fin 4) (Fin 4) ℚ))
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private theorem base5 : (A 5).det ≠ 0 := by
  apply Matrix.det_ne_zero_of_right_inverse (B := (!![1/2, -1/2, 1/2, 1/2, -1/2; -1/2, 1/2, -1/2, 1/2, 1/2; 1/2, -1/2, 1/2, -1/2, 1/2; 1/2, 1/2, -1/2, 1/2, -1/2; -1/2, 1/2, 1/2, -1/2, 1/2] : Matrix (Fin 5) (Fin 5) ℚ))
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]


/-- Rule out equality of the bordering minor with the preceding principal determinant. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → (A n).det ≠ 0 → (A (n+1)).det ≠ 0 →
    ((A (n+2)).submatrix
      (Fin.lastCases 0 (fun i : Fin n => i.succ.castSucc))
      (Fin.lastCases (Fin.last (n+1)) (fun i : Fin n => i.succ.castSucc))).det ≠ (A (n+1)).det

/-- Rule out equality with its negative. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → (A n).det ≠ 0 → (A (n+1)).det ≠ 0 →
    ((A (n+2)).submatrix
      (Fin.lastCases 0 (fun i : Fin n => i.succ.castSucc))
      (Fin.lastCases (Fin.last (n+1)) (fun i : Fin n => i.succ.castSucc))).det ≠ -(A (n+1)).det

theorem main : H1 → H2 → type_of% @OMA.S_mo_514613.main := by
  intro plus minus n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases n with _ | _ | _ | _ | _ | _ | k
    all_goals first | omega | exact base4 | exact base5 | skip
    have h0 := ih (k+4) (by omega) (by omega)
    have h1 := ih (k+5) (by omega) (by omega)
    let mixed := fun n : ℕ => ((A (n+2)).submatrix
      (Fin.lastCases 0 (fun i : Fin n => i.succ.castSucc))
      (Fin.lastCases (Fin.last (n+1)) (fun i : Fin n => i.succ.castSucc))).det
    have hp : mixed (k+4) ≠ (A (k+5)).det := plus (k+4) (by omega) h0 h1
    have hm : mixed (k+4) ≠ -(A (k+5)).det := minus (k+4) (by omega) h0 h1
    intro zero
    have eq := prime_condensation (k+4) h0
    change _ = (A (k+5)).det ^ 2 - mixed (k+4)^2 at eq
    rw [show k+4+2 = k+6 by rfl, zero, mul_zero] at eq
    apply (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hp)) (by
      intro h
      apply hm
      linarith : (A (k+5)).det + mixed (k+4) ≠ 0))
    nlinarith only [eq]

end OMA.R_mo_514613_R2
