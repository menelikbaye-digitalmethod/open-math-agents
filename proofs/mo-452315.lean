import OMAStatements.S_mo_452315
import Mathlib
open OMA.S_mo_452315
private theorem parity : ∀ s, (signMat s).det = 1 ↔ evenSign s := by
  simp only [signMat, Matrix.det_diagonal, evenSign]
  decide +kernel
private theorem diagcol (A : Matrix I I ℤ) (h : A.transpose * D * A = D) (j : I) : ∀ i, (if i = j then A i j ^ 2 = 1 else A i j = 0) := by
  have eqn := congrArg (fun M : Matrix I I ℤ => M j j) h
  simp [D, Matrix.mul_apply, Matrix.diagonal_apply] at eqn
  let f := fun i : I => A i j ^ 2
  have hsum : (∑ i, 10 * f i) ≤ ∑ i, A i j * (10 + (i.val : ℤ)) * A i j := by
    apply Finset.sum_le_sum
    intro i _
    dsimp [f]
    nlinarith [mul_nonneg (Int.natCast_nonneg i.val) (sq_nonneg (A i j))]
  rw [← Finset.mul_sum] at hsum
  have hj := j.isLt
  change j.val < 5 at hj
  have pos : ∃ k, A k j ≠ 0 := by
    by_contra! hh
    simp [hh] at eqn
    omega
  obtain ⟨k,hk⟩ := pos
  have h1 : 1 ≤ f k := by dsimp [f]; have := sq_pos_of_ne_zero hk; omega
  have small : ∑ i, f i ≤ 1 := by omega
  have split := Finset.sum_erase_add Finset.univ f (Finset.mem_univ k)
  have nonneg (i : I) : 0 ≤ f i := sq_nonneg _
  have rest := Finset.sum_nonneg (s := Finset.univ.erase k) (fun i _ => nonneg i)
  have fk : f k = 1 := by omega
  have hz (i : I) (hi : i ≠ k) : A i j = 0 := by
    have lb := Finset.single_le_sum (f := f) (fun i _ => nonneg i) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    have := nonneg i
    have : f i = 0 := by omega
    simpa [f] using this
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [hz b hb]) (by simp)] at eqn
  change A k j ^ 2 = 1 at fk
  have hkj : k = j := by
    apply Fin.ext
    rcases sq_eq_one_iff.mp fk with e | e <;> simp [e] at eqn <;> omega
  subst k
  intro i
  split_ifs with he
  · simpa [he] using fk
  · exact hz i he

theorem OMA.solution : type_of% @OMA.S_mo_452315.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    constructor
    · rintro ⟨h,hd⟩
      let s : I → ZMod 2 := fun i => if A i i = 1 then 0 else 1
      have he : A = signMat s := by
        ext i j
        have hh := diagcol A h j i
        by_cases e : i = j
        · subst j
          simp only [if_pos rfl] at hh
          rcases sq_eq_one_iff.mp hh with ha | ha <;> simp [signMat,s,ha]
        · simpa [e, signMat, Matrix.diagonal_apply] using hh
      exact ⟨s,(parity s).mp (he ▸ hd),he⟩
    · rintro ⟨s,hs,rfl⟩
      refine ⟨?_,(parity s).mpr hs⟩
      simp only [signMat,D,Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      split_ifs <;> ring
  · intro s t
    simp only [signMat,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    change (if s i + t i = 0 then (1:ℤ) else -1) = _
    generalize s i = x
    generalize t i = y
    fin_cases x <;> fin_cases y <;> decide
  · unfold evenSign
    decide +kernel
