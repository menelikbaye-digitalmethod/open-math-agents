import OMAStatements.S_mo_182336
import Mathlib
open OMA.S_mo_182336 Matrix

private theorem inBox (x : ℤ) (T : ℝ) (hn : 0 ≤ T) (h : (x:ℝ)^2 ≤ T^2) : x ∈ Finset.Icc (-(⌊T⌋₊ : ℤ)) (⌊T⌋₊ : ℤ) := by
  have ha : |(x : ℝ)| ≤ T := (sq_le_sq₀ (abs_nonneg _) hn).mp (by simpa using h)
  have hnat : x.natAbs ≤ ⌊T⌋₊ := Nat.le_floor (by simpa using ha)
  simp only [Finset.mem_Icc]; omega

private theorem boxPower (n q : ℕ) : (n+1)*((q^(n+1))^n*q^n) = (n+1)*q^((n+1)^2-1) := by
  rw [←pow_mul, ←pow_add]; congr 2; rw [show (n+1)^2 = (n+1)*n+n+1 by ring]; omega

theorem OMA.solution : type_of% @OMA.S_mo_182336.main := by
  intro d hd k hk T hT
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  classical
  let P := Points (n+1) k T
  let b : ℤ := ⌊T⌋₊
  let I := ↥(Finset.Icc (-b) b)
  have val (A : P) (i j : Fin (n+1)) : A.val i j ∈ Finset.Icc (-b) b := by
    apply inBox _ _ hT
    exact (Finset.single_le_sum (f := fun l => (A.val i l : ℝ)^2)
      (fun l _ => sq_nonneg _) (Finset.mem_univ j)).trans ((Finset.single_le_sum
      (f := fun l => ∑ m, (A.val l m : ℝ)^2) (fun l _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (Finset.mem_univ i)).trans A.property.2)
  let minor (A : P) (j : Fin (n+1)) := (A.val.submatrix Fin.succ j.succAbove).det
  have ex (A : P) : ∃ j, minor A j ≠ 0 := by
    by_contra! h
    apply hk
    calc
      k = A.val.det := A.property.1.symm
      _ = ∑ j, (-1 : ℤ)^j.val * A.val 0 j * minor A j := Matrix.det_succ_row_zero _
      _ = 0 := by simp [h]
  let c (A : P) := (ex A).choose
  let v (A : P) (i j) : I := ⟨_, val A i j⟩
  let D := Fin (n+1) × (Fin n → Fin (n+1) → I) × (Fin n → I)
  let f (A : P) : D := (c A, fun i j => v A i.succ j, fun j => v A 0 ((c A).succAbove j))
  have inj : Function.Injective f := by
    intro A B e
    have hc : c A = c B := congrArg Prod.fst e
    have low (i : Fin n) (j : Fin (n+1)) : A.val i.succ j = B.val i.succ j :=
      congrArg (fun z : D => (z.2.1 i j).val) e
    have top (j : Fin n) : A.val 0 ((c A).succAbove j) = B.val 0 ((c A).succAbove j) := by
      have h := congrArg (fun z : D => (z.2.2 j).val) e
      change A.val 0 ((c A).succAbove j) = B.val 0 ((c B).succAbove j) at h
      rwa [← hc] at h
    have hm (j : Fin (n+1)) : minor A j = minor B j := by
      unfold minor
      congr 1
      ext i l
      exact low i (j.succAbove l)
    have detEq : A.val.det = B.val.det := A.property.1.trans B.property.1.symm
    rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero] at detEq
    change (∑ j, (-1:ℤ)^j.val * A.val 0 j * minor A j) =
      ∑ j, (-1:ℤ)^j.val * B.val 0 j * minor B j at detEq
    simp_rw [← hm] at detEq
    rw [Fin.sum_univ_succAbove (fun j => (-1:ℤ)^j.val * A.val 0 j * minor A j) (c A),
      Fin.sum_univ_succAbove (fun j => (-1:ℤ)^j.val * B.val 0 j * minor A j) (c A)] at detEq
    simp_rw [top] at detEq
    have hn : minor A (c A) ≠ 0 := (ex A).choose_spec
    have hsign : (-1:ℤ)^(c A).val ≠ 0 := pow_ne_zero _ (by decide)
    have center : A.val 0 (c A) = B.val 0 (c A) :=
      mul_left_cancel₀ hsign (mul_right_cancel₀ hn (add_right_cancel detEq))
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    exact Fin.cases (motive := fun r => A.val r j = B.val r j)
      ((c A).succAboveCases (α := fun l => A.val 0 l = B.val 0 l) center top j) (fun r => low r j) i
  letI : Finite P := Finite.of_injective f inj
  refine ⟨inferInstance, ?_⟩
  have hcard := Nat.card_le_card_of_injective f inj
  have hi : Fintype.card I = 2 * ⌊T⌋₊ + 1 := by simp [I, Int.card_Icc, b]; omega
  simp only [D, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hi] at hcard
  exact hcard.trans_eq (boxPower n _)
