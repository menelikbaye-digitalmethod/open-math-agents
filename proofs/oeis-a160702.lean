import OMAStatements.S_oeis_a160702

namespace OMA.P_oeis_a160702

open OMA.S_oeis_a160702
open scoped Matrix

-- Part 1: Desnanot-Jacobi identity over any CommRing

section DesnanotJacobi

variable {α : Type*} [CommRing α]

private lemma det_updateRow_single {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) α)
    (i j : Fin (m + 1)) :
    (M.updateRow i (Pi.single j 1)).det =
      (-1 : α) ^ (i.val + j.val) * (M.submatrix i.succAbove j.succAbove).det := by
  rw [Matrix.det_succ_row _ i]
  have hterm : ∀ k : Fin (m + 1),
      (-1 : α) ^ (i.val + k.val) * (M.updateRow i (Pi.single j 1) i k) *
        ((M.updateRow i (Pi.single j 1)).submatrix i.succAbove k.succAbove).det =
      if k = j then (-1 : α) ^ (i.val + j.val) * (M.submatrix i.succAbove j.succAbove).det
      else 0 := by
    intro k
    rw [Matrix.updateRow_self]
    by_cases hkj : k = j
    · subst hkj
      simp only [Pi.single_eq_same, mul_one, ↓reduceIte]
      congr 2
      ext a b
      simp [Matrix.submatrix_apply]
    · simp [hkj]
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  simp

private lemma adjugate_corner_eq {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) α)
    (i j : Fin (n + 2)) :
    M.adjugate i j = (-1 : α) ^ (j.val + i.val) * (M.submatrix j.succAbove i.succAbove).det := by
  rw [Matrix.adjugate_apply, det_updateRow_single]

private def cornerEquiv (n : ℕ) : Fin (n + 2) ≃ Fin 2 ⊕ Fin n where
  toFun k :=
    if hk0 : k.val = 0 then Sum.inl 0
    else if hkl : k.val = n + 1 then Sum.inl 1
    else Sum.inr ⟨k.val - 1, by omega⟩
  invFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => Fin.last (n + 1)
    | Sum.inr k => k.castSucc.succ
  left_inv k := by
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceDIte]
      exact Fin.ext hk0.symm
    · by_cases hkl : k.val = n + 1
      · simp only [hkl, ↓reduceDIte]
        exact Fin.ext (by simp [Fin.last, hkl])
      · simp only [hk0, hkl, ↓reduceDIte]
        apply Fin.ext
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
  right_inv x := by
    rcases x with (i | k)
    · fin_cases i
      · simp
      · simp [Fin.last]
    · have hlt : k.val ≠ n := ne_of_lt k.isLt
      simp [Fin.val_succ, Fin.val_castSucc, hlt]

private lemma cornerEquiv_symm_inl0 (n : ℕ) : (cornerEquiv n).symm (Sum.inl 0) = 0 := rfl
private lemma cornerEquiv_symm_inl1 (n : ℕ) :
    (cornerEquiv n).symm (Sum.inl 1) = Fin.last (n + 1) := rfl
private lemma cornerEquiv_symm_inr (n : ℕ) (k : Fin n) :
    (cornerEquiv n).symm (Sum.inr k) = k.castSucc.succ := rfl

private lemma desnanot_jacobi_mul {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) α) :
    M.det * (M.det * (M.submatrix (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)).det) =
      M.det * ((M.submatrix Fin.succ Fin.succ).det * (M.submatrix Fin.castSucc Fin.castSucc).det -
        (M.submatrix Fin.succ Fin.castSucc).det * (M.submatrix Fin.castSucc Fin.succ).det) := by
  let e := cornerEquiv n
  let B : Matrix (Fin (n + 2)) (Fin (n + 2)) α := Matrix.of fun i j =>
    if j = 0 ∨ j = Fin.last (n + 1) then M.adjugate i j else if i = j then 1 else 0
  have hBdet : B.det =
      (M.submatrix Fin.succ Fin.succ).det * (M.submatrix Fin.castSucc Fin.castSucc).det -
      (M.submatrix Fin.succ Fin.castSucc).det * (M.submatrix Fin.castSucc Fin.succ).det := by
    rw [← Matrix.det_reindex_self e B]
    have hre : Matrix.reindex e e B =
        Matrix.fromBlocks
          (Matrix.of ![![M.adjugate 0 0, M.adjugate 0 (Fin.last (n + 1))],
                       ![M.adjugate (Fin.last (n + 1)) 0, M.adjugate (Fin.last (n + 1)) (Fin.last (n + 1))]])
          0
          (Matrix.of fun k j => M.adjugate (k.castSucc.succ) (if j = 0 then 0 else Fin.last (n + 1)))
          (1 : Matrix (Fin n) (Fin n) α) := by
      ext x y
      rcases x with (i | i) <;> rcases y with (j | j)
      · fin_cases i <;> fin_cases j <;>
          simp [Matrix.reindex_apply, Matrix.submatrix_apply, e,
            cornerEquiv_symm_inl0, cornerEquiv_symm_inl1, B]
      · have hj0 : j.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
        have hjl : j.castSucc.succ ≠ Fin.last (n + 1) := by
          intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
        fin_cases i <;>
          simp [Matrix.reindex_apply, Matrix.submatrix_apply, e,
            cornerEquiv_symm_inl0, cornerEquiv_symm_inl1, cornerEquiv_symm_inr, B,
            hj0, hjl, hj0.symm, hjl.symm]
      · fin_cases j <;>
          simp [Matrix.reindex_apply, Matrix.submatrix_apply, e,
            cornerEquiv_symm_inl0, cornerEquiv_symm_inl1, cornerEquiv_symm_inr, B]
      · have hj0 : j.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
        have hjl : j.castSucc.succ ≠ Fin.last (n + 1) := by
          intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
        have hiff : (i.castSucc.succ = j.castSucc.succ) ↔ i = j := by simp [Fin.ext_iff]
        simp [Matrix.reindex_apply, Matrix.submatrix_apply, e, cornerEquiv_symm_inr,
          B, hj0, hjl, Matrix.one_apply, hiff]
    rw [hre, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [adjugate_corner_eq M 0 0, adjugate_corner_eq M (Fin.last (n + 1)) (Fin.last (n + 1)),
        adjugate_corner_eq M 0 (Fin.last (n + 1)), adjugate_corner_eq M (Fin.last (n + 1)) 0]
    simp only [Fin.val_zero, Fin.val_last, add_zero, zero_add, pow_zero, one_mul,
      Fin.succAbove_zero, Fin.succAbove_last]
    have heven : (-1 : α) ^ (n + 1 + (n + 1)) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    have hsq : (-1 : α) ^ (n + 1) * (-1 : α) ^ (n + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [heven, one_mul]
    calc
      (M.submatrix Fin.succ Fin.succ).det * (M.submatrix Fin.castSucc Fin.castSucc).det -
        (-1 : α) ^ (n + 1) * (M.submatrix Fin.castSucc Fin.succ).det *
        ((-1 : α) ^ (n + 1) * (M.submatrix Fin.succ Fin.castSucc).det)
      = (M.submatrix Fin.succ Fin.succ).det * (M.submatrix Fin.castSucc Fin.castSucc).det -
        ((-1 : α) ^ (n + 1) * (-1 : α) ^ (n + 1)) *
        ((M.submatrix Fin.succ Fin.castSucc).det * (M.submatrix Fin.castSucc Fin.succ).det) := by ring
      _ = _ := by rw [hsq, one_mul]
  have hMBdet : (M * B).det =
      M.det * M.det * (M.submatrix (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)).det := by
    rw [← Matrix.det_reindex_self e (M * B)]
    have hMB_col : ∀ i j : Fin (n + 2),
        (M * B) i j =
          if j = 0 ∨ j = Fin.last (n + 1) then (if i = j then M.det else 0)
          else M i j := by
      intro i j
      rw [Matrix.mul_apply]
      by_cases hj : j = 0 ∨ j = Fin.last (n + 1)
      · rw [if_pos hj]
        have hsum : ∑ k, M i k * B k j = (M * M.adjugate) i j := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [B, hj]
        rw [hsum, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero]
      · rw [if_neg hj]
        have hsum : ∑ k, M i k * B k j = ∑ k, if k = j then M i k else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [B, Matrix.of_apply, hj, ↓reduceIte]
          split_ifs <;> simp
        rw [hsum, Finset.sum_ite_eq' Finset.univ j]
        simp
    have hre : Matrix.reindex e e (M * B) =
        Matrix.fromBlocks
          (M.det • (1 : Matrix (Fin 2) (Fin 2) α))
          (Matrix.of fun i j => M (if i = 0 then 0 else Fin.last (n + 1)) j.castSucc.succ)
          0
          (M.submatrix (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)) := by
      ext x y
      rcases x with (i | i) <;> rcases y with (j | j)
      · have h0l : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
          intro h; have := congrArg Fin.val h; simp [Fin.last] at this
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.reindex_apply, Matrix.submatrix_apply, e,
            cornerEquiv_symm_inl0, cornerEquiv_symm_inl1, hMB_col, h0l, h0l.symm]
      · have hj0 : j.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
        have hjl : j.castSucc.succ ≠ Fin.last (n + 1) := by
          intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
        fin_cases i <;>
          simp [Matrix.reindex_apply, Matrix.submatrix_apply, e,
            cornerEquiv_symm_inl0, cornerEquiv_symm_inl1, cornerEquiv_symm_inr, hMB_col, hj0, hjl]
      · have hi0 : i.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
        have hil : i.castSucc.succ ≠ Fin.last (n + 1) := by
          intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
        fin_cases j <;>
          simp [Matrix.reindex_apply, Matrix.submatrix_apply, e,
            cornerEquiv_symm_inl0, cornerEquiv_symm_inl1, cornerEquiv_symm_inr, hMB_col, hi0, hil]
      · have hj0 : j.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
        have hjl : j.castSucc.succ ≠ Fin.last (n + 1) := by
          intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
        simp [Matrix.reindex_apply, Matrix.submatrix_apply, e, cornerEquiv_symm_inr, hMB_col, hj0, hjl]
    rw [hre, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin, sq]
  have hmul : (M * B).det = M.det * B.det := Matrix.det_mul M B
  rw [hMBdet, hBdet] at hmul
  linear_combination hmul

private lemma desnanot_jacobi {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) α) :
    M.det * (M.submatrix (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)).det =
      (M.submatrix Fin.succ Fin.succ).det * (M.submatrix Fin.castSucc Fin.castSucc).det -
      (M.submatrix Fin.succ Fin.castSucc).det * (M.submatrix Fin.castSucc Fin.succ).det := by
  let Mp : Matrix (Fin (n + 2)) (Fin (n + 2)) (Polynomial α) := Matrix.charmatrix (-M)
  have hreg : IsRegular Mp.det := (Matrix.charpoly_monic (-M)).isRegular
  have hpoly : Mp.det * (Mp.submatrix (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)).det =
      (Mp.submatrix Fin.succ Fin.succ).det * (Mp.submatrix Fin.castSucc Fin.castSucc).det -
      (Mp.submatrix Fin.succ Fin.castSucc).det * (Mp.submatrix Fin.castSucc Fin.succ).det :=
    hreg.left (desnanot_jacobi_mul Mp)
  have hev_map : (Polynomial.evalRingHom (0 : α)).mapMatrix Mp = M := by
    ext i j
    simp [Mp, Matrix.charmatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.sub_apply, Matrix.diagonal_apply, Polynomial.eval_C]
    split_ifs <;> simp
  have hev := congrArg (Polynomial.evalRingHom (0 : α)) hpoly
  simp only [map_mul, map_sub, RingHom.map_det] at hev
  have hsub : ∀ {m : ℕ} (f g : Fin m → Fin (n + 2)),
      (Polynomial.evalRingHom (0 : α)).mapMatrix (Mp.submatrix f g) = M.submatrix f g := by
    intro m f g
    ext i j
    have := congrFun (congrFun hev_map (f i)) (g j)
    simpa [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply] using this
  rw [hev_map, hsub, hsub, hsub, hsub, hsub] at hev
  exact hev

end DesnanotJacobi

-- Part 2: Universal ring sequences genR, bSeq, qSeq, pSeq and Hankel congruences

section RingHankel

variable {α : Type*} [CommRing α]

private def genR (r s : α) : ℕ → α
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => r * genR r s (n + 2) + s * ∑ k : Fin (n + 2), genR r s k * genR r s (n + 2 - k)
decreasing_by all_goals omega

private lemma genR_int (r s : ℤ) (n : ℕ) : genR r s n = gen r s n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [genR, gen]
    | 1 => simp [genR, gen]
    | 2 => simp [genR, gen]
    | n + 3 =>
      simp only [genR, gen]
      rw [ih (n + 2) (by omega)]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ih k.val (by omega), ih (n + 2 - k.val) (by omega)]

private lemma map_genR {β : Type*} [CommRing β] (φ : α →+* β) (r s : α) (n : ℕ) :
    φ (genR r s n) = genR (φ r) (φ s) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [genR]
    | 1 => simp [genR]
    | 2 => simp [genR]
    | n + 3 =>
      simp only [genR, map_add, map_mul, map_sum]
      rw [ih (n + 2) (by omega)]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ih k.val (by omega), ih (n + 2 - k.val) (by omega)]

private def bSeq (r s : α) (n : ℕ) : α := genR r s (n + 1)

private lemma bSeq_zero (r s : α) : bSeq r s 0 = 1 := by simp [bSeq, genR]
private lemma bSeq_one (r s : α) : bSeq r s 1 = 1 := by simp [bSeq, genR]

private lemma bSeq_succ_succ (r s : α) (n : ℕ) :
    bSeq r s (n + 2) = (r + s) * bSeq r s (n + 1) +
      s * ∑ k ∈ Finset.range (n + 1), bSeq r s k * bSeq r s (n - k) := by
  unfold bSeq
  simp only [genR]
  have hsum : (∑ k : Fin (n + 2), genR r s k.val * genR r s (n + 2 - k.val)) =
      genR r s (n + 2) + ∑ k ∈ Finset.range (n + 1), genR r s (k + 1) * genR r s (n - k + 1) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, genR, one_mul, Nat.sub_zero, Fin.val_succ]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k => genR r s (k + 1) * genR r s (n + 2 - (k + 1))) (n + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    congr 2; omega
  rw [hsum]
  ring

private def qSeq (r s : α) : ℕ → α
  | 0 => 1
  | n + 1 => bSeq r s (n + 1) - (1 - r - s) * qSeq r s n

private def qPad (r s : α) : ℕ → α
  | 0 => 0
  | n + 1 => qSeq r s n

private lemma qPad_add_c (r s : α) (n : ℕ) :
    qPad r s (n + 1) + (1 - r - s) * qPad r s n = bSeq r s n := by
  cases n with
  | zero => simp [qPad, qSeq, bSeq_zero]
  | succ n => simp [qPad, qSeq]

private def pSeq (r s : α) : ℕ → α
  | 0 => 1
  | 1 => -(r + s)
  | n + 2 => -s * bSeq r s n

private lemma conv_p_q (r s : α) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), pSeq r s k * qSeq r s (m - k) = if m = 0 then 1 else 0 := by
  let B : PowerSeries α := PowerSeries.mk (bSeq r s)
  let Q : PowerSeries α := PowerSeries.mk (qSeq r s)
  let P : PowerSeries α := PowerSeries.mk (pSeq r s)
  let c : α := 1 - r - s
  have hQ : (1 + PowerSeries.C c * PowerSeries.X) * Q = B := by
    ext n
    rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul]
    cases n with
    | zero =>
      have h0 : PowerSeries.coeff 0 (PowerSeries.X * Q) = 0 := by
        simp [PowerSeries.coeff_zero_eq_constantCoeff]
      simp [h0, Q, B, qSeq, bSeq_zero]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul]
      simp [Q, B, qSeq, c]
  have hPB : P * B = 1 + PowerSeries.C c * PowerSeries.X := by
    ext n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i P * PowerSeries.coeff j B)]
    simp only [P, B, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    rcases n with _ | _ | n
    · simp [pSeq, bSeq_zero]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [pSeq, bSeq_zero, bSeq_one, c]
      ring
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, pSeq, Nat.sub_zero, one_mul, Nat.add_sub_add_right]
      have hne : n + 1 + 1 ≠ 1 := by omega
      simp only [hne, ↓reduceIte, mul_zero, zero_add]
      have hb := bSeq_succ_succ r s n
      have hsum : (∑ k ∈ Finset.range (n + 1), -s * bSeq r s k * bSeq r s (n - k)) =
          -s * ∑ k ∈ Finset.range (n + 1), bSeq r s k * bSeq r s (n - k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]
      linear_combination hb
  have hu : IsUnit ((1 : PowerSeries α) + PowerSeries.C c * PowerSeries.X) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have hPQ : P * Q = 1 := by
    apply hu.mul_left_cancel
    calc (1 + PowerSeries.C c * PowerSeries.X) * (P * Q)
        = P * ((1 + PowerSeries.C c * PowerSeries.X) * Q) := by ring
      _ = P * B := by rw [hQ]
      _ = (1 + PowerSeries.C c * PowerSeries.X) * 1 := by rw [hPB, mul_one]
  have hm := congrArg (PowerSeries.coeff m) hPQ
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i P * PowerSeries.coeff j Q)] at hm
  simpa [P, Q, PowerSeries.coeff_one] using hm

private lemma conv_q_p (r s : α) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), qSeq r s k * pSeq r s (m - k) = if m = 0 then 1 else 0 := by
  rw [← Finset.sum_range_reflect]
  have h := conv_p_q r s m
  rw [← h]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : m - (m - k) = k := Nat.sub_sub_self hk'
  have hsub1 : m + 1 - 1 - k = m - k := by omega
  rw [hsub1, hsub, mul_comm]

-- Triangular sum reindexing helper
private lemma double_sum_reindex (f g h : ℕ → α) (n : ℕ) :
    (∑ b ∈ Finset.range n, ∑ u ∈ Finset.range (b + 1), f (b - u) * g u * h (n - 1 - b)) =
      ∑ v ∈ Finset.range n, f v * ∑ u ∈ Finset.range (n - v), g u * h (n - 1 - v - u) := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hprev : (∑ b ∈ Finset.range n, ∑ u ∈ Finset.range (b + 1),
        f (b - u) * g u * h (n + 1 - 1 - b)) =
        ∑ v ∈ Finset.range n, f v * ∑ u ∈ Finset.range (n - v), g u * h (n - v - u) := by
      have h' := ih (fun k => h (k + 1))
      refine (Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun u _ => ?_).trans
        (h'.trans (Finset.sum_congr rfl fun v hv => by
          congr 1; refine Finset.sum_congr rfl fun u hu => ?_
          have hv' := Finset.mem_range.mp hv
          have hu' := Finset.mem_range.mp hu
          congr 2; omega))
      have hb' := Finset.mem_range.mp hb
      congr 2; omega
    rw [hprev]
    have hlast : (∑ u ∈ Finset.range (n + 1), f (n - u) * g u * h (n + 1 - 1 - n)) =
        ∑ v ∈ Finset.range (n + 1), f v * (g (n - v) * h 0) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv' : v ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
      have h1 : n + 1 - 1 - v = n - v := by omega
      have h2 : n - (n - v) = v := Nat.sub_sub_self hv'
      have h3 : n + 1 - 1 - n = 0 := by omega
      rw [h1, h2, h3, mul_assoc]
    rw [hlast, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hv' : v < n := Finset.mem_range.mp hv
      have hsub : n + 1 - v = (n - v) + 1 := by omega
      rw [hsub, Finset.sum_range_succ, mul_add]
      have hterm1 : (∑ u ∈ Finset.range (n - v), g u * h (n - v - u)) =
          ∑ u ∈ Finset.range (n - v), g u * h (n + 1 - 1 - v - u) := rfl
      have hterm2 : n + 1 - 1 - v - (n - v) = 0 := by omega
      rw [hterm1, hterm2]
    · simp

-- Entrywise Hankel congruence identities
private lemma tp_hC_tp_entry (r s : α) (i j : ℕ) :
    (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      pSeq r s (i - a) * qSeq r s (a + b) * pSeq r s (j - b)) =
    if i = 0 ∧ j = 0 then 1 else if i = 0 ∨ j = 0 then 0 else -pSeq r s (i + j) := by
  have hR : ∀ b : ℕ, (∑ a ∈ Finset.range (i + 1), pSeq r s (i - a) * qSeq r s (a + b)) =
      (if i = 0 ∧ b = 0 then 1 else 0) -
        ∑ u ∈ Finset.range b, pSeq r s (i + b - u) * qSeq r s u := by
    intro b
    have hfull := conv_p_q r s (i + b)
    have hrev : (∑ k ∈ Finset.range (i + b + 1), pSeq r s (i + b - k) * qSeq r s k) =
        if i + b = 0 then 1 else 0 := by
      rw [← hfull, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ i + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : i + b + 1 - 1 - k = i + b - k := by omega
      have h2 : i + b - (i + b - k) = k := Nat.sub_sub_self hk'
      rw [h1, h2]
    have hsplit : (∑ k ∈ Finset.range (i + b + 1), pSeq r s (i + b - k) * qSeq r s k) =
        (∑ u ∈ Finset.range b, pSeq r s (i + b - u) * qSeq r s u) +
        (∑ a ∈ Finset.range (i + 1), pSeq r s (i - a) * qSeq r s (a + b)) := by
      rw [show i + b + 1 = b + (i + 1) by omega, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : i + b - (b + a) = i - a := by omega
      have h2 : b + a = a + b := by omega
      rw [h1, h2]
    have hcond : (if i + b = 0 then (1 : α) else 0) = if i = 0 ∧ b = 0 then 1 else 0 := by
      by_cases hi : i = 0 <;> by_cases hb : b = 0 <;> simp [hi, hb]
    rw [hsplit, hcond] at hrev
    linear_combination hrev
  have hstep : (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      pSeq r s (i - a) * qSeq r s (a + b) * pSeq r s (j - b)) =
      ∑ b ∈ Finset.range (j + 1),
        (∑ a ∈ Finset.range (i + 1), pSeq r s (i - a) * qSeq r s (a + b)) * pSeq r s (j - b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
  rw [hstep]
  simp only [hR, sub_mul, Finset.sum_sub_distrib]
  have hfirst : (∑ b ∈ Finset.range (j + 1), (if i = 0 ∧ b = 0 then (1 : α) else 0) * pSeq r s (j - b)) =
      if i = 0 then pSeq r s j else 0 := by
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero,
      zero_add, and_true, Nat.sub_zero]
    split_ifs <;> simp
  have hsec : (∑ b ∈ Finset.range (j + 1),
      (∑ u ∈ Finset.range b, pSeq r s (i + b - u) * qSeq r s u) * pSeq r s (j - b)) =
      if j = 0 then 0 else pSeq r s (i + j) := by
    cases j with
    | zero => simp
    | succ j =>
      rw [Finset.sum_range_succ']
      simp only [Finset.range_zero, Finset.sum_empty, zero_mul, add_zero, Nat.succ_ne_zero, ↓reduceIte]
      have hre : (∑ b ∈ Finset.range (j + 1),
          (∑ u ∈ Finset.range (b + 1), pSeq r s (i + (b + 1) - u) * qSeq r s u) *
            pSeq r s (j + 1 - (b + 1))) =
          ∑ b ∈ Finset.range (j + 1), ∑ u ∈ Finset.range (b + 1),
            pSeq r s (i + 1 + (b - u)) * qSeq r s u * pSeq r s (j + 1 - 1 - b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu' : u ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        have h1 : i + (b + 1) - u = i + 1 + (b - u) := by omega
        have h2 : j + 1 - (b + 1) = j + 1 - 1 - b := by omega
        rw [h1, h2]
      rw [hre, double_sum_reindex (fun v => pSeq r s (i + 1 + v)) (qSeq r s) (pSeq r s) (j + 1)]
      have hinner : ∀ v ∈ Finset.range (j + 1),
          pSeq r s (i + 1 + v) *
            ∑ u ∈ Finset.range (j + 1 - v), qSeq r s u * pSeq r s (j + 1 - 1 - v - u) =
          if v = j then pSeq r s (i + (j + 1)) else 0 := by
        intro v hv
        have hv' : v ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
        have hm : j + 1 - v = (j - v) + 1 := by omega
        rw [hm]
        have hconv : (∑ u ∈ Finset.range (j - v + 1), qSeq r s u * pSeq r s (j + 1 - 1 - v - u)) =
            if j - v = 0 then 1 else 0 := conv_q_p r s (j - v)
        rw [hconv]
        by_cases hvej : v = j
        · subst hvej; simp; congr 1; omega
        · have hne : j - v ≠ 0 := by omega
          simp [hvej, hne]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range (j + 1)) j]
      simp
  rw [hfirst, hsec]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, pSeq]

private lemma tp_hC1_tp_entry (r s : α) (i j : ℕ) :
    (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      pSeq r s (i - a) * qSeq r s (a + b + 1) * pSeq r s (j - b)) =
    -pSeq r s (i + j + 1) := by
  have hR : ∀ b : ℕ, (∑ a ∈ Finset.range (i + 1), pSeq r s (i - a) * qSeq r s (a + b + 1)) =
      -∑ u ∈ Finset.range (b + 1), pSeq r s (i + b + 1 - u) * qSeq r s u := by
    intro b
    have hfull := conv_p_q r s (i + b + 1)
    have hrev : (∑ k ∈ Finset.range (i + b + 2), pSeq r s (i + b + 1 - k) * qSeq r s k) = 0 := by
      rw [← Finset.sum_range_reflect]
      have h0 : (if i + b + 1 = 0 then (1 : α) else 0) = 0 := by simp
      rw [← h0, ← hfull]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ i + b + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : i + b + 2 - 1 - k = i + b + 1 - k := by omega
      have h2 : i + b + 1 - (i + b + 1 - k) = k := Nat.sub_sub_self hk'
      rw [h1, h2]
    have hsplit : (∑ k ∈ Finset.range (i + b + 2), pSeq r s (i + b + 1 - k) * qSeq r s k) =
        (∑ u ∈ Finset.range (b + 1), pSeq r s (i + b + 1 - u) * qSeq r s u) +
        (∑ a ∈ Finset.range (i + 1), pSeq r s (i - a) * qSeq r s (a + b + 1)) := by
      rw [show i + b + 2 = (b + 1) + (i + 1) by omega, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : i + b + 1 - (b + 1 + a) = i - a := by omega
      have h2 : b + 1 + a = a + b + 1 := by omega
      rw [h1, h2]
    rw [hsplit] at hrev
    linear_combination hrev
  have hstep : (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      pSeq r s (i - a) * qSeq r s (a + b + 1) * pSeq r s (j - b)) =
      ∑ b ∈ Finset.range (j + 1),
        (∑ a ∈ Finset.range (i + 1), pSeq r s (i - a) * qSeq r s (a + b + 1)) * pSeq r s (j - b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
  rw [hstep]
  simp only [hR, neg_mul, Finset.sum_neg_distrib]
  congr 1
  have hre : (∑ b ∈ Finset.range (j + 1),
      (∑ u ∈ Finset.range (b + 1), pSeq r s (i + b + 1 - u) * qSeq r s u) * pSeq r s (j - b)) =
      ∑ b ∈ Finset.range (j + 1), ∑ u ∈ Finset.range (b + 1),
        pSeq r s (i + 1 + (b - u)) * qSeq r s u * pSeq r s (j + 1 - 1 - b) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' : u ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    have h1 : i + b + 1 - u = i + 1 + (b - u) := by omega
    have h2 : j + 1 - 1 - b = j - b := by omega
    rw [h1, h2]
  rw [hre, double_sum_reindex (fun v => pSeq r s (i + 1 + v)) (qSeq r s) (pSeq r s) (j + 1)]
  have hinner : ∀ v ∈ Finset.range (j + 1),
      pSeq r s (i + 1 + v) *
        ∑ u ∈ Finset.range (j + 1 - v), qSeq r s u * pSeq r s (j + 1 - 1 - v - u) =
      if v = j then pSeq r s (i + j + 1) else 0 := by
    intro v hv
    have hv' : v ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    have hm : j + 1 - v = (j - v) + 1 := by omega
    rw [hm]
    have hconv : (∑ u ∈ Finset.range (j - v + 1), qSeq r s u * pSeq r s (j + 1 - 1 - v - u)) =
        if j - v = 0 then 1 else 0 := conv_q_p r s (j - v)
    rw [hconv]
    by_cases hvej : v = j
    · subst hvej; simp; congr 1; omega
    · have hne : j - v ≠ 0 := by omega
      simp [hvej, hne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range (j + 1)) j]
  simp

private lemma tp_hCpad_tp_entry (r s : α) (i j : ℕ) :
    (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      pSeq r s (i - a) * qPad r s (a + b) * pSeq r s (j - b)) =
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
    else if i = 1 ∧ j = 1 then pSeq r s 1
    else if i < 2 ∨ j < 2 then 0
    else -pSeq r s (i + j - 1) := by
  have hR : ∀ b : ℕ, (∑ a ∈ Finset.range (i + 1), pSeq r s (i - a) * qPad r s (a + b)) =
      (if i + b = 1 then 1 else 0) -
        (if b ≤ 1 then 0 else ∑ u ∈ Finset.range (b - 1), pSeq r s (i + b - 1 - u) * qSeq r s u) := by
    intro b
    cases b with
    | zero =>
      cases i with
      | zero => simp [qPad]
      | succ i =>
        rw [Finset.sum_range_succ']
        simp only [qPad, mul_zero, add_zero, Nat.add_sub_add_right]
        have hfull := conv_p_q r s i
        have hrev : (∑ x ∈ Finset.range (i + 1), pSeq r s (i - x) * qSeq r s x) =
            if i = 0 then 1 else 0 := by
          rw [← hfull, ← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have h1 : i + 1 - 1 - k = i - k := by omega
          have h2 : i - (i - k) = k := Nat.sub_sub_self hk'
          rw [h1, h2]
        rw [hrev]
        by_cases hi : i = 0 <;> simp [hi]
    | succ b =>
      have hfull := conv_p_q r s (i + b)
      have hrev : (∑ k ∈ Finset.range (i + b + 1), pSeq r s (i + b - k) * qSeq r s k) =
          if i + b = 0 then 1 else 0 := by
        rw [← hfull, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≤ i + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h1 : i + b + 1 - 1 - k = i + b - k := by omega
        have h2 : i + b - (i + b - k) = k := Nat.sub_sub_self hk'
        rw [h1, h2]
      have hsplit : (∑ k ∈ Finset.range (i + b + 1), pSeq r s (i + b - k) * qSeq r s k) =
          (∑ u ∈ Finset.range b, pSeq r s (i + b - u) * qSeq r s u) +
          (∑ a ∈ Finset.range (i + 1), pSeq r s (i - a) * qPad r s (a + (b + 1))) := by
        rw [show i + b + 1 = b + (i + 1) by omega, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        have h1 : i + b - (b + a) = i - a := by omega
        have h2 : a + (b + 1) = (b + a) + 1 := by omega
        rw [h1, h2, qPad]
      rw [hsplit] at hrev
      have hcond : (if i + b = 0 then (1 : α) else 0) = if i + (b + 1) = 1 then 1 else 0 := by
        by_cases h : i + b = 0
        · have h1 : i + (b + 1) = 1 := by omega
          rw [if_pos h, if_pos h1]
        · have h1 : i + (b + 1) ≠ 1 := by omega
          rw [if_neg h, if_neg h1]
      rw [hcond] at hrev
      cases b with
      | zero => simp at hrev ⊢; exact hrev
      | succ b =>
        have hle : ¬ (b + 1 + 1 ≤ 1) := by omega
        have hsub : b + 1 + 1 - 1 = b + 1 := by omega
        simp only [hle, ↓reduceIte, hsub]
        have hsum_eq : (∑ u ∈ Finset.range (b + 1), pSeq r s (i + (b + 1 + 1) - 1 - u) * qSeq r s u) =
            ∑ u ∈ Finset.range (b + 1), pSeq r s (i + (b + 1) - u) * qSeq r s u := rfl
        rw [hsum_eq]
        linear_combination hrev
  have hstep : (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      pSeq r s (i - a) * qPad r s (a + b) * pSeq r s (j - b)) =
      ∑ b ∈ Finset.range (j + 1),
        (∑ a ∈ Finset.range (i + 1), pSeq r s (i - a) * qPad r s (a + b)) * pSeq r s (j - b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
  rw [hstep]
  simp only [hR, sub_mul, Finset.sum_sub_distrib]
  have hfirst : (∑ b ∈ Finset.range (j + 1), (if i + b = 1 then (1 : α) else 0) * pSeq r s (j - b)) =
      (if i = 1 then pSeq r s j else 0) + (if i = 0 ∧ 1 ≤ j then pSeq r s (j - 1) else 0) := by
    rcases i with _ | _ | i
    · simp only [zero_add, Nat.zero_ne_one, ↓reduceIte, true_and]
      have hterm : ∀ b ∈ Finset.range (j + 1),
          (if b = 1 then (1 : α) else 0) * pSeq r s (j - b) =
          if b = 1 then pSeq r s (j - 1) else 0 := by
        intro b _; by_cases hb : b = 1 <;> simp [hb]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (j + 1)) 1]
      by_cases hj : 1 ≤ j
      · have hmem : 1 ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
        simp [hj, hmem]
      · have hmem : 1 ∉ Finset.range (j + 1) := by simp; omega
        simp [hj, hmem]
    · rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, add_zero, ↓reduceIte, one_mul, Nat.succ_ne_zero, false_and]
      have hz : ∑ x ∈ Finset.range j,
          (if 0 + 1 + (x + 1) = 1 then (1 : α) else 0) * pSeq r s (j - (x + 1)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        simp
      rw [hz, zero_add]
    · have hz : ∑ b ∈ Finset.range (j + 1),
          (if i + 2 + b = 1 then (1 : α) else 0) * pSeq r s (j - b) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : i + 2 + b ≠ 1 := by omega
        simp [hne]
      rw [hz]
      simp
  have hsec : (∑ b ∈ Finset.range (j + 1),
      (if b ≤ 1 then (0 : α)
       else ∑ u ∈ Finset.range (b - 1), pSeq r s (i + b - 1 - u) * qSeq r s u) * pSeq r s (j - b)) =
      if j < 2 then 0 else pSeq r s (i + j - 1) := by
    rcases j with _ | _ | j
    · simp
    · rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [le_refl, ↓reduceIte, zero_mul, add_zero, Nat.zero_le]
      have hre : (∑ b ∈ Finset.range (j + 1),
          (if b + 1 + 1 ≤ 1 then (0 : α)
           else ∑ u ∈ Finset.range (b + 1 + 1 - 1), pSeq r s (i + (b + 1 + 1) - 1 - u) * qSeq r s u) *
            pSeq r s (j + 1 + 1 - (b + 1 + 1))) =
          ∑ b ∈ Finset.range (j + 1), ∑ u ∈ Finset.range (b + 1),
            pSeq r s (i + 1 + (b - u)) * qSeq r s u * pSeq r s (j + 1 - 1 - b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        have hle : ¬ (b + 1 + 1 ≤ 1) := by omega
        have hsub : b + 1 + 1 - 1 = b + 1 := by omega
        simp only [hle, ↓reduceIte, hsub]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu' : u ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        have h1 : i + (b + 1 + 1) - 1 - u = i + 1 + (b - u) := by omega
        have h2 : j + 1 + 1 - (b + 1 + 1) = j + 1 - 1 - b := by omega
        rw [h1, h2]
      rw [hre, double_sum_reindex (fun v => pSeq r s (i + 1 + v)) (qSeq r s) (pSeq r s) (j + 1)]
      have hlt : ¬ (j + 2 < 2) := by omega
      simp only [hlt, ↓reduceIte]
      have hinner : ∀ v ∈ Finset.range (j + 1),
          pSeq r s (i + 1 + v) *
            ∑ u ∈ Finset.range (j + 1 - v), qSeq r s u * pSeq r s (j + 1 - 1 - v - u) =
          if v = j then pSeq r s (i + (j + 2) - 1) else 0 := by
        intro v hv
        have hv' : v ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
        have hm : j + 1 - v = (j - v) + 1 := by omega
        rw [hm]
        have hconv : (∑ u ∈ Finset.range (j - v + 1), qSeq r s u * pSeq r s (j + 1 - 1 - v - u)) =
            if j - v = 0 then 1 else 0 := conv_q_p r s (j - v)
        rw [hconv]
        by_cases hvej : v = j
        · subst hvej; simp; congr 1; omega
        · have hne : j - v ≠ 0 := by omega
          simp [hvej, hne]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range (j + 1)) j]
      simp
  rw [hfirst, hsec]
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp [pSeq]

-- Matrix definitions and determinant congruences

private def Hmat (f : ℕ → α) (n : ℕ) : Matrix (Fin n) (Fin n) α :=
  Matrix.of fun i j => f (i.val + j.val)

private def hDet (r s : α) (n : ℕ) : α := (Hmat (bSeq r s) n).det
private def uDet (r s : α) (n : ℕ) : α := (Hmat (fun k => bSeq r s (k + 1)) n).det
private def vDet (r s : α) (n : ℕ) : α := (Hmat (fun k => bSeq r s (k + 2)) n).det
private def hCDet (r s : α) (n : ℕ) : α := (Hmat (qSeq r s) n).det
private def uCDet (r s : α) (n : ℕ) : α := (Hmat (fun k => qSeq r s (k + 1)) n).det

private def Tmat (r s : α) (n : ℕ) : Matrix (Fin n) (Fin n) α :=
  Matrix.of fun i j => if j.val ≤ i.val then pSeq r s (i.val - j.val) else 0

private lemma Tmat_det (r s : α) (n : ℕ) : (Tmat r s n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (Tmat r s n)]
  · simp [Tmat, pSeq]
  · intro i j hij
    have hlt : ¬ (j.val ≤ i.val) := Nat.not_le.mpr hij
    simp only [Tmat, Matrix.of_apply, hlt, ↓reduceIte]

private lemma Tmat_mul_H_mul_TmatT (r s : α) (f : ℕ → α) (n : ℕ) (i j : Fin n) :
    (Tmat r s n * Hmat f n * (Tmat r s n)ᵀ) i j =
      ∑ a ∈ Finset.range (i.val + 1), ∑ b ∈ Finset.range (j.val + 1),
        pSeq r s (i.val - a) * f (a + b) * pSeq r s (j.val - b) := by
  rw [Matrix.mul_apply]
  have h1 : ∀ k : Fin n, (Tmat r s n * Hmat f n) i k * (Tmat r s n)ᵀ k j =
      if k.val ≤ j.val then
        (∑ a ∈ Finset.range (i.val + 1), pSeq r s (i.val - a) * f (a + k.val)) *
          pSeq r s (j.val - k.val)
      else 0 := by
    intro k
    simp only [Matrix.transpose_apply, Tmat, Matrix.of_apply]
    split_ifs with hkj
    · congr 1
      rw [Matrix.mul_apply]
      simp only [Hmat, Matrix.of_apply]
      rw [Fin.sum_univ_eq_sum_range (fun a => (if a ≤ i.val then pSeq r s (i.val - a) else 0) * f (a + k.val)) n]
      have hsplit : Finset.range n = Finset.range (i.val + 1) ∪ Finset.Ico (i.val + 1) n := by
        ext a; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (i.val + 1)) (Finset.Ico (i.val + 1) n) := by
        rw [Finset.disjoint_left]; intro a h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have h2 : ∑ a ∈ Finset.Ico (i.val + 1) n,
          (if a ≤ i.val then pSeq r s (i.val - a) else 0) * f (a + k.val) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have := (Finset.mem_Ico.mp ha).1
        rw [if_neg (by omega), zero_mul]
      rw [h2, add_zero]
      refine Finset.sum_congr rfl fun a ha => ?_
      have := Finset.mem_range.mp ha
      rw [if_pos (by omega)]
    · ring
  rw [Finset.sum_congr rfl (fun k _ => h1 k)]
  rw [Fin.sum_univ_eq_sum_range (fun b =>
    if b ≤ j.val then
      (∑ a ∈ Finset.range (i.val + 1), pSeq r s (i.val - a) * f (a + b)) * pSeq r s (j.val - b)
    else 0) n]
  have hsplit : Finset.range n = Finset.range (j.val + 1) ∪ Finset.Ico (j.val + 1) n := by
    ext b; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (j.val + 1)) (Finset.Ico (j.val + 1) n) := by
    rw [Finset.disjoint_left]; intro b h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have h2 : ∑ b ∈ Finset.Ico (j.val + 1) n,
      (if b ≤ j.val then
        (∑ a ∈ Finset.range (i.val + 1), pSeq r s (i.val - a) * f (a + b)) * pSeq r s (j.val - b)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    have := (Finset.mem_Ico.mp hb).1
    rw [if_neg (by omega)]
  rw [h2, add_zero]
  have h3 : (∑ b ∈ Finset.range (j.val + 1),
      if b ≤ j.val then
        (∑ a ∈ Finset.range (i.val + 1), pSeq r s (i.val - a) * f (a + b)) * pSeq r s (j.val - b)
      else 0) =
      ∑ b ∈ Finset.range (j.val + 1), ∑ a ∈ Finset.range (i.val + 1),
        pSeq r s (i.val - a) * f (a + b) * pSeq r s (j.val - b) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    have := Finset.mem_range.mp hb
    rw [if_pos (by omega), Finset.sum_mul]
  rw [h3, Finset.sum_comm]

private lemma hCDet_eq (r s : α) (n : ℕ) : hCDet r s (n + 1) = s ^ n * hDet r s n := by
  have hdet : (Tmat r s (n + 1) * Hmat (qSeq r s) (n + 1) * (Tmat r s (n + 1))ᵀ).det =
      hCDet r s (n + 1) := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Tmat_det, one_mul, mul_one]; rfl
  rw [← hdet]
  let e : Fin (n + 1) ≃ Fin 1 ⊕ Fin n :=
    { toFun := fun k => if hk : k.val = 0 then Sum.inl 0 else Sum.inr ⟨k.val - 1, by omega⟩
      invFun := fun | Sum.inl _ => 0 | Sum.inr k => k.succ
      left_inv := fun k => by
        by_cases hk : k.val = 0
        · simp [hk, Fin.ext_iff]
        · simp [hk, Fin.ext_iff]; omega
      right_inv := fun x => by
        rcases x with (i | k)
        · fin_cases i; simp
        · simp [Fin.val_succ] }
  rw [← Matrix.det_reindex_self e]
  have hblk : Matrix.reindex e e (Tmat r s (n + 1) * Hmat (qSeq r s) (n + 1) * (Tmat r s (n + 1))ᵀ) =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) α) 0 0 (s • Hmat (bSeq r s) n) := by
    ext x y
    rcases x with (i | i) <;> rcases y with (j | j)
    · fin_cases i; fin_cases j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
        e, Equiv.coe_fn_symm_mk]
      rw [Tmat_mul_H_mul_TmatT, tp_hC_tp_entry]
      simp
    · fin_cases i
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, e, Equiv.coe_fn_symm_mk]
      rw [Tmat_mul_H_mul_TmatT, tp_hC_tp_entry]
      simp
    · fin_cases j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, e, Equiv.coe_fn_symm_mk]
      rw [Tmat_mul_H_mul_TmatT, tp_hC_tp_entry]
      simp
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.smul_apply, smul_eq_mul, e, Equiv.coe_fn_symm_mk]
      rw [Tmat_mul_H_mul_TmatT, tp_hC_tp_entry]
      simp only [Fin.val_succ, Nat.succ_ne_zero, and_false, or_self, ↓reduceIte, Hmat, Matrix.of_apply]
      have hidx : i.val + 1 + (j.val + 1) = (i.val + j.val) + 2 := by omega
      rw [hidx, pSeq]
      ring
  rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_smul, Fintype.card_fin]
  rfl

private lemma hCpadDet_eq (r s : α) (n : ℕ) :
    (Hmat (qPad r s) (n + 2)).det = -(s ^ n * uDet r s n) := by
  have hdet : (Tmat r s (n + 2) * Hmat (qPad r s) (n + 2) * (Tmat r s (n + 2))ᵀ).det =
      (Hmat (qPad r s) (n + 2)).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Tmat_det, one_mul, mul_one]
  rw [← hdet]
  let e : Fin (n + 2) ≃ Fin 2 ⊕ Fin n :=
    { toFun := fun k =>
        if hk0 : k.val = 0 then Sum.inl 0
        else if hk1 : k.val = 1 then Sum.inl 1
        else Sum.inr ⟨k.val - 2, by omega⟩
      invFun := fun
        | Sum.inl 0 => ⟨0, by omega⟩
        | Sum.inl 1 => ⟨1, by omega⟩
        | Sum.inr k => k.succ.succ
      left_inv := fun k => by
        by_cases hk0 : k.val = 0
        · simp [hk0, Fin.ext_iff]
        · by_cases hk1 : k.val = 1
          · simp [hk1, Fin.ext_iff]
          · simp [hk0, hk1, Fin.ext_iff]; omega
      right_inv := fun x => by
        rcases x with (i | k)
        · fin_cases i <;> simp
        · simp [Fin.val_succ] }
  rw [← Matrix.det_reindex_self e]
  have hblk : Matrix.reindex e e (Tmat r s (n + 2) * Hmat (qPad r s) (n + 2) * (Tmat r s (n + 2))ᵀ) =
      Matrix.fromBlocks (Matrix.of ![![0, 1], ![1, pSeq r s 1]]) 0 0
        (s • Hmat (fun k => bSeq r s (k + 1)) n) := by
    ext x y
    rcases x with (i | i) <;> rcases y with (j | j)
    · fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
          e, Equiv.coe_fn_symm_mk]; rw [Tmat_mul_H_mul_TmatT, tp_hCpad_tp_entry]; simp)
    · fin_cases i <;>
        (simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, e, Equiv.coe_fn_symm_mk]; rw [Tmat_mul_H_mul_TmatT, tp_hCpad_tp_entry];
          simp [Fin.val_succ])
    · fin_cases j <;>
        (simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
          Matrix.zero_apply, e, Equiv.coe_fn_symm_mk]; rw [Tmat_mul_H_mul_TmatT, tp_hCpad_tp_entry];
          simp [Fin.val_succ])
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.smul_apply, smul_eq_mul, e, Equiv.coe_fn_symm_mk]
      rw [Tmat_mul_H_mul_TmatT, tp_hCpad_tp_entry]
      have hge1 : ¬ (i.val + 2 < 2) := by omega
      have hge2 : ¬ (j.val + 2 < 2) := by omega
      have hne1 : ¬ (i.val + 2 = 0) := by omega
      have hne2 : ¬ (i.val + 2 = 1) := by omega
      simp only [Fin.val_succ, hne1, hne2, hge1, hge2, false_and, or_self, ↓reduceIte, Hmat, Matrix.of_apply]
      have hidx : i.val + 2 + (j.val + 2) - 1 = (i.val + j.val + 1) + 2 := by omega
      rw [hidx, pSeq]
      ring
  rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two, Matrix.det_smul, Fintype.card_fin]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_mul, mul_one, zero_sub, neg_mul, one_mul]
  rfl

-- Matrix K_n = T_P * H_n(C, 1) * T_P^T with K_n[i, j] = -pSeq (i + j + 1)
private def Kmat (r s : α) (n : ℕ) : Matrix (Fin n) (Fin n) α :=
  Matrix.of fun i j => -pSeq r s (i.val + j.val + 1)

private lemma Kmat_det (r s : α) (n : ℕ) : (Kmat r s n).det = uCDet r s n := by
  have hdet : (Tmat r s n * Hmat (fun k => qSeq r s (k + 1)) n * (Tmat r s n)ᵀ).det =
      uCDet r s n := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Tmat_det, one_mul, mul_one]; rfl
  rw [← hdet]
  congr 1
  ext i j
  rw [Tmat_mul_H_mul_TmatT, tp_hC1_tp_entry]
  rfl

-- Column-operation matrix U_c for bordered determinants M_n and N_n
private def Umat (c : α) (n : ℕ) : Matrix (Fin n) (Fin n) α :=
  Matrix.of fun i j => if i.val = j.val then 1 else if i.val + 1 = j.val then c else 0

private lemma Umat_det (c : α) (n : ℕ) : (Umat c n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [Umat]
  · intro i j hij
    have h1 : ¬ (i.val = j.val) := ne_of_gt hij
    have h2 : ¬ (i.val + 1 = j.val) := by have : j.val < i.val := hij; omega
    simp [Umat, h1, h2]

private lemma mul_Umat_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) α) (c : α) (i j : Fin n) :
    (X * Umat c n) i j =
      if _hj : j.val = 0 then X i j
      else X i j + c * X i ⟨j.val - 1, by omega⟩ := by
  rw [Matrix.mul_apply]
  by_cases hj : j.val = 0
  · rw [dif_pos hj]
    have hterm : ∀ k : Fin n, X i k * Umat c n k j = if k = j then X i k else 0 := by
      intro k
      simp only [Umat, Matrix.of_apply, hj]
      by_cases hkj : k = j
      · subst hkj; simp [hj]
      · have hne : k.val ≠ 0 := fun h => hkj (Fin.ext (h.trans hj.symm))
        simp [hne, hkj]
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_ite_eq' Finset.univ j]
    simp
  · rw [dif_neg hj]
    let jprev : Fin n := ⟨j.val - 1, by omega⟩
    have hne : jprev ≠ j := by intro h; have := congrArg Fin.val h; simp [jprev] at this; omega
    have hterm : ∀ k : Fin n, X i k * Umat c n k j =
        (if k = j then X i k else 0) + (if k = jprev then c * X i k else 0) := by
      intro k
      simp only [Umat, Matrix.of_apply]
      by_cases hk1 : k = j
      · subst hk1
        have h1 : ¬ (k = jprev) := hne.symm
        simp [h1]
      · by_cases hk2 : k = jprev
        · subst hk2
          have h1 : ¬ (jprev.val = j.val) := fun h => hne (Fin.ext h)
          have h2 : jprev.val + 1 = j.val := by simp [jprev]; omega
          simp [hk1, h1, h2, mul_comm]
        · have h1 : ¬ (k.val = j.val) := fun h => hk1 (Fin.ext h)
          have h2 : ¬ (k.val + 1 = j.val) := fun h => hk2 (Fin.ext (by simp [jprev]; omega))
          simp [hk1, hk2, h1, h2]
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ j, Finset.sum_ite_eq' Finset.univ jprev]
    simp [jprev]

-- Generic bordered determinant lemma:
-- row 0 is a0 * (-c)^j, row (i+1) is f (i + j); then det = a0 * det (f(i+j+1) + c*f(i+j))
private lemma det_bordered_eq {n : ℕ} (a0 c : α) (f : ℕ → α) :
    (Matrix.of fun i j : Fin (n + 1) =>
      if i.val = 0 then a0 * (-c) ^ j.val else f (i.val - 1 + j.val)).det =
    a0 * (Hmat (fun k => f (k + 1) + c * f k) n).det := by
  let X : Matrix (Fin (n + 1)) (Fin (n + 1)) α :=
    Matrix.of fun i j => if i.val = 0 then a0 * (-c) ^ j.val else f (i.val - 1 + j.val)
  change X.det = _
  have hmul : (X * Umat c (n + 1)).det = X.det := by
    rw [Matrix.det_mul, Umat_det, mul_one]
  rw [← hmul, Matrix.det_succ_row_zero]
  have hrow0 : ∀ j : Fin (n + 1),
      (X * Umat c (n + 1)) 0 j = if j = 0 then a0 else 0 := by
    intro j
    rw [mul_Umat_apply]
    by_cases hj : j.val = 0
    · have hj0 : j = 0 := Fin.ext hj
      subst hj0; simp [X]
    · have hj0 : j ≠ 0 := fun h => hj (by simp [h])
      rw [dif_neg hj, if_neg hj0]
      simp only [X, Matrix.of_apply, Fin.val_zero, ↓reduceIte]
      have hp : (-c) ^ j.val = (-c) * (-c) ^ (j.val - 1) := by
        cases h : j.val with
        | zero => omega
        | succ k => simp [pow_succ']
      rw [hp]; ring
  have hsum : (∑ j : Fin (n + 1), (-1 : α) ^ j.val * (X * Umat c (n + 1)) 0 j *
      ((X * Umat c (n + 1)).submatrix Fin.succ j.succAbove).det) =
      a0 * ((X * Umat c (n + 1)).submatrix Fin.succ Fin.succ).det := by
    have hterm : ∀ j : Fin (n + 1),
        (-1 : α) ^ j.val * (X * Umat c (n + 1)) 0 j *
          ((X * Umat c (n + 1)).submatrix Fin.succ j.succAbove).det =
        if j = 0 then a0 * ((X * Umat c (n + 1)).submatrix Fin.succ Fin.succ).det else 0 := by
      intro j
      rw [hrow0]
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq' Finset.univ 0]
    simp
  rw [hsum]
  congr 2
  ext i j
  simp only [Matrix.submatrix_apply, Hmat, Matrix.of_apply]
  rw [mul_Umat_apply]
  have hjne : ¬ (j.succ.val = 0) := by simp
  rw [dif_neg hjne]
  simp only [X, Matrix.of_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
    Nat.add_assoc]

-- Bordered matrices M_n (det = h_n) and N_n (det = u_n)
private def Mmat (r s : α) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) α :=
  Matrix.of fun i j => if i.val = 0 then (-(1 - r - s)) ^ j.val else qPad r s (i.val - 1 + j.val)

private def Nmat (r s : α) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) α :=
  Matrix.of fun i j => if i.val = 0 then (-(1 - r - s)) ^ j.val else qSeq r s (i.val - 1 + j.val)

private lemma Mmat_det (r s : α) (n : ℕ) : (Mmat r s n).det = hDet r s n := by
  have h := det_bordered_eq (n := n) (1 : α) (1 - r - s) (qPad r s)
  have hM : Mmat r s n = Matrix.of fun i j : Fin (n + 1) =>
      if i.val = 0 then 1 * (-(1 - r - s)) ^ j.val else qPad r s (i.val - 1 + j.val) := by
    ext i j; simp [Mmat]
  rw [hM, h, one_mul]
  unfold hDet Hmat
  congr 2
  ext i j
  exact qPad_add_c r s (i.val + j.val)

private lemma Nmat_det (r s : α) (n : ℕ) : (Nmat r s n).det = uDet r s n := by
  have h := det_bordered_eq (n := n) (1 : α) (1 - r - s) (qSeq r s)
  have hN : Nmat r s n = Matrix.of fun i j : Fin (n + 1) =>
      if i.val = 0 then 1 * (-(1 - r - s)) ^ j.val else qSeq r s (i.val - 1 + j.val) := by
    ext i j; simp [Nmat]
  rw [hN, h, one_mul]
  unfold uDet Hmat
  congr 2
  ext i j
  have := qPad_add_c r s (i.val + j.val + 1)
  simpa [qPad] using this

-- The 4 fundamental Desnanot-Jacobi equations over ANY CommRing α!

private lemma eq1_ring (r s : α) (n : ℕ) (hn : 1 ≤ n) :
    s ^ (n - 1) * (hDet r s (n + 1) * hDet r s (n - 1) -
      s * hDet r s n ^ 2 + (1 - r - s) * uDet r s n * uDet r s (n - 1)) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hdj := desnanot_jacobi (Mmat r s (m + 2))
  have hfull : (Mmat r s (m + 2)).det = hDet r s (m + 2) := Mmat_det r s (m + 2)
  have hboth : ((Mmat r s (m + 2)).submatrix (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)).det =
      s ^ m * hDet r s m := by
    rw [← hCDet_eq r s m]
    congr 1
  have h00 : ((Mmat r s (m + 2)).submatrix Fin.succ Fin.succ).det = s ^ (m + 1) * hDet r s (m + 1) := by
    rw [← hCDet_eq r s (m + 1)]
    congr 1
  have hLL : ((Mmat r s (m + 2)).submatrix Fin.castSucc Fin.castSucc).det = hDet r s (m + 1) := by
    rw [← Mmat_det r s (m + 1)]
    congr 1
  have h0L : ((Mmat r s (m + 2)).submatrix Fin.succ Fin.castSucc).det = -(s ^ m * uDet r s m) := by
    rw [← hCpadDet_eq r s m]
    congr 1
  have hL0 : ((Mmat r s (m + 2)).submatrix Fin.castSucc Fin.succ).det =
      -(1 - r - s) * uDet r s (m + 1) := by
    have hb := det_bordered_eq (n := m + 1) (-(1 - r - s)) (1 - r - s) (qSeq r s)
    have hmat : (Mmat r s (m + 2)).submatrix Fin.castSucc Fin.succ =
        Matrix.of fun i j : Fin (m + 2) =>
          if i.val = 0 then (-(1 - r - s)) * (-(1 - r - s)) ^ j.val else qSeq r s (i.val - 1 + j.val) := by
      ext i j
      simp only [Matrix.submatrix_apply, Mmat, Matrix.of_apply, Fin.val_castSucc, Fin.val_succ]
      split_ifs with hi
      · rw [pow_succ']
      · have : i.val - 1 + (j.val + 1) = (i.val - 1 + j.val) + 1 := by omega
        rw [this, qPad]
    rw [hmat, hb]
    congr 2; ext i j
    have := qPad_add_c r s (i.val + j.val + 1)
    simpa [Hmat, qPad] using this
  rw [hfull, hboth, h00, hLL, h0L, hL0] at hdj
  simp only [Nat.add_sub_cancel]
  rw [pow_succ] at hdj
  linear_combination hdj

private lemma eq2_ring (r s : α) (n : ℕ) (hn : 1 ≤ n) :
    uCDet r s (n + 1) * (s ^ (n - 1) * uDet r s (n - 1)) =
      (s ^ n * uDet r s n) * uCDet r s n - (s ^ n * hDet r s n) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hdj := desnanot_jacobi (Kmat r s (m + 2))
  have hfull : (Kmat r s (m + 2)).det = uCDet r s (m + 2) := Kmat_det r s (m + 2)
  have hLL : ((Kmat r s (m + 2)).submatrix Fin.castSucc Fin.castSucc).det = uCDet r s (m + 1) := by
    rw [← Kmat_det r s (m + 1)]
    congr 1
  have h00 : ((Kmat r s (m + 2)).submatrix Fin.succ Fin.succ).det = s ^ (m + 1) * uDet r s (m + 1) := by
    have hsm : (Kmat r s (m + 2)).submatrix Fin.succ Fin.succ =
        s • Hmat (fun k => bSeq r s (k + 1)) (m + 1) := by
      ext i j
      simp only [Matrix.submatrix_apply, Kmat, Matrix.smul_apply, Hmat, Matrix.of_apply,
        Fin.val_succ, smul_eq_mul]
      have hidx : i.val + 1 + (j.val + 1) + 1 = (i.val + j.val + 1) + 2 := by omega
      rw [hidx, pSeq]; ring
    rw [hsm, Matrix.det_smul, Fintype.card_fin]; rfl
  have hboth : ((Kmat r s (m + 2)).submatrix (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)).det =
      s ^ m * uDet r s m := by
    have hsm : (Kmat r s (m + 2)).submatrix (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc) =
        s • Hmat (fun k => bSeq r s (k + 1)) m := by
      ext i j
      simp only [Matrix.submatrix_apply, Function.comp_apply, Kmat, Matrix.smul_apply, Hmat,
        Matrix.of_apply, Fin.val_succ, Fin.val_castSucc, smul_eq_mul]
      have hidx : i.val + 1 + (j.val + 1) + 1 = (i.val + j.val + 1) + 2 := by omega
      rw [hidx, pSeq]; ring
    rw [hsm, Matrix.det_smul, Fintype.card_fin]; rfl
  have h0L : ((Kmat r s (m + 2)).submatrix Fin.succ Fin.castSucc).det = s ^ (m + 1) * hDet r s (m + 1) := by
    have hsm : (Kmat r s (m + 2)).submatrix Fin.succ Fin.castSucc = s • Hmat (bSeq r s) (m + 1) := by
      ext i j
      simp only [Matrix.submatrix_apply, Kmat, Matrix.smul_apply, Hmat, Matrix.of_apply,
        Fin.val_succ, Fin.val_castSucc, smul_eq_mul]
      have hidx : i.val + 1 + j.val + 1 = (i.val + j.val) + 2 := by omega
      rw [hidx, pSeq]; ring
    rw [hsm, Matrix.det_smul, Fintype.card_fin]; rfl
  have hL0 : ((Kmat r s (m + 2)).submatrix Fin.castSucc Fin.succ).det = s ^ (m + 1) * hDet r s (m + 1) := by
    have hsm : (Kmat r s (m + 2)).submatrix Fin.castSucc Fin.succ = s • Hmat (bSeq r s) (m + 1) := by
      ext i j
      simp only [Matrix.submatrix_apply, Kmat, Matrix.smul_apply, Hmat, Matrix.of_apply,
        Fin.val_succ, Fin.val_castSucc, smul_eq_mul]
      have hidx : i.val + (j.val + 1) + 1 = (i.val + j.val) + 2 := by omega
      rw [hidx, pSeq]; ring
    rw [hsm, Matrix.det_smul, Fintype.card_fin]; rfl
  rw [hfull, hboth, h00, hLL, h0L, hL0] at hdj
  simp only [Nat.add_sub_cancel]
  linear_combination hdj

private lemma eq3_ring (r s : α) (n : ℕ) (hn : 1 ≤ n) :
    uDet r s (n + 1) * uCDet r s n =
      uCDet r s (n + 1) * uDet r s n + (1 - r - s) * s ^ n * hDet r s n * vDet r s n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hdj := desnanot_jacobi (Nmat r s (m + 2))
  have hfull : (Nmat r s (m + 2)).det = uDet r s (m + 2) := Nmat_det r s (m + 2)
  have hboth : ((Nmat r s (m + 2)).submatrix (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)).det =
      uCDet r s (m + 1) := by
    congr 1
  have h00 : ((Nmat r s (m + 2)).submatrix Fin.succ Fin.succ).det = uCDet r s (m + 2) := by
    congr 1
  have hLL : ((Nmat r s (m + 2)).submatrix Fin.castSucc Fin.castSucc).det = uDet r s (m + 1) := by
    rw [← Nmat_det r s (m + 1)]
    congr 1
  have h0L : ((Nmat r s (m + 2)).submatrix Fin.succ Fin.castSucc).det = s ^ (m + 1) * hDet r s (m + 1) := by
    rw [← hCDet_eq r s (m + 1)]
    congr 1
  have hL0 : ((Nmat r s (m + 2)).submatrix Fin.castSucc Fin.succ).det =
      -(1 - r - s) * vDet r s (m + 1) := by
    have hb := det_bordered_eq (n := m + 1) (-(1 - r - s)) (1 - r - s) (fun k => qSeq r s (k + 1))
    have hmat : (Nmat r s (m + 2)).submatrix Fin.castSucc Fin.succ =
        Matrix.of fun i j : Fin (m + 2) =>
          if i.val = 0 then (-(1 - r - s)) * (-(1 - r - s)) ^ j.val
          else qSeq r s (i.val - 1 + j.val + 1) := by
      ext i j
      simp only [Matrix.submatrix_apply, Nmat, Matrix.of_apply, Fin.val_castSucc, Fin.val_succ]
      split_ifs with hi
      · rw [pow_succ']
      · rfl
    rw [hmat, hb]
    congr 2; ext i j
    have := qPad_add_c r s (i.val + j.val + 2)
    simpa [Hmat, qPad, Nat.add_assoc] using this
  rw [hfull, hboth, h00, hLL, h0L, hL0] at hdj
  linear_combination hdj

private lemma eq4_ring (r s : α) (n : ℕ) (hn : 1 ≤ n) :
    hDet r s (n + 1) * vDet r s (n - 1) = hDet r s n * vDet r s n - uDet r s n ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hdj := desnanot_jacobi (Hmat (bSeq r s) (m + 2))
  have hfull : (Hmat (bSeq r s) (m + 2)).det = hDet r s (m + 2) := rfl
  have hboth : ((Hmat (bSeq r s) (m + 2)).submatrix (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)).det =
      vDet r s m := by
    congr 1; ext i j; simp [Hmat]; congr 1; omega
  have h00 : ((Hmat (bSeq r s) (m + 2)).submatrix Fin.succ Fin.succ).det = vDet r s (m + 1) := by
    congr 1; ext i j; simp [Hmat]; congr 1; omega
  have hLL : ((Hmat (bSeq r s) (m + 2)).submatrix Fin.castSucc Fin.castSucc).det = hDet r s (m + 1) := by
    congr 1
  have h0L : ((Hmat (bSeq r s) (m + 2)).submatrix Fin.succ Fin.castSucc).det = uDet r s (m + 1) := by
    congr 1; ext i j; simp [Hmat]; congr 1; omega
  have hL0 : ((Hmat (bSeq r s) (m + 2)).submatrix Fin.castSucc Fin.succ).det = uDet r s (m + 1) := by
    congr 1
  rw [hfull, hboth, h00, hLL, h0L, hL0] at hdj
  simp only [Nat.add_sub_cancel]
  linear_combination hdj

-- RingHom transport of hDet, uDet, uCDet
private lemma map_qSeq {β : Type*} [CommRing β] (φ : α →+* β) (r s : α) (n : ℕ) :
    φ (qSeq r s n) = qSeq (φ r) (φ s) n := by
  induction n with
  | zero => simp [qSeq]
  | succ n ih =>
    simp only [qSeq, map_sub, map_mul, map_one, ih, bSeq, map_genR]

private lemma map_hDet {β : Type*} [CommRing β] (φ : α →+* β) (r s : α) (n : ℕ) :
    φ (hDet r s n) = hDet (φ r) (φ s) n := by
  unfold hDet
  rw [RingHom.map_det]
  congr 1; ext i j
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, Hmat, bSeq, map_genR]

private lemma map_uDet {β : Type*} [CommRing β] (φ : α →+* β) (r s : α) (n : ℕ) :
    φ (uDet r s n) = uDet (φ r) (φ s) n := by
  unfold uDet
  rw [RingHom.map_det]
  congr 1; ext i j
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, Hmat, bSeq, map_genR]

private lemma map_uCDet {β : Type*} [CommRing β] (φ : α →+* β) (r s : α) (n : ℕ) :
    φ (uCDet r s n) = uCDet (φ r) (φ s) n := by
  unfold uCDet
  rw [RingHom.map_det]
  congr 1; ext i j
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, Hmat, map_qSeq]

-- Base values h0, h1, h2, u0, u1, u2
private lemma hDet_zero (r s : α) : hDet r s 0 = 1 := by simp [hDet]
private lemma hDet_one (r s : α) : hDet r s 1 = 1 := by simp [hDet, Hmat, bSeq_zero]
private lemma uDet_zero (r s : α) : uDet r s 0 = 1 := by simp [uDet]
private lemma uDet_one (r s : α) : uDet r s 1 = 1 := by simp [uDet, Hmat, bSeq_one]

private lemma bSeq_two (r s : α) : bSeq r s 2 = r + 2 * s := by
  have h := bSeq_succ_succ r s 0
  rw [Finset.range_one, Finset.sum_singleton] at h
  simp only [zero_add, Nat.sub_zero, bSeq_zero, bSeq_one] at h
  linear_combination h

private lemma bSeq_three (r s : α) : bSeq r s 3 = (r + s) * (r + 2 * s) + 2 * s := by
  have h := bSeq_succ_succ r s 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.sub_zero, Nat.sub_self, bSeq_zero, bSeq_one] at h
  change bSeq r s 3 = (r + s) * bSeq r s 2 + s * (1 * 1 + 1 * 1) at h
  rw [bSeq_two] at h
  linear_combination h

private lemma hDet_two (r s : α) : hDet r s 2 = r + 2 * s - 1 := by
  unfold hDet
  rw [Matrix.det_fin_two]
  simp only [Hmat, Matrix.of_apply, Fin.val_zero, Fin.val_one]
  change bSeq r s 0 * bSeq r s 2 - bSeq r s 1 * bSeq r s 1 = r + 2 * s - 1
  rw [bSeq_zero, bSeq_one, bSeq_two]
  ring

private lemma uDet_two (r s : α) : uDet r s 2 = s * (2 - r - 2 * s) := by
  unfold uDet
  rw [Matrix.det_fin_two]
  simp only [Hmat, Matrix.of_apply, Fin.val_zero, Fin.val_one]
  change bSeq r s 1 * bSeq r s 3 - bSeq r s 2 * bSeq r s 2 = s * (2 - r - 2 * s)
  rw [bSeq_one, bSeq_two, bSeq_three]
  ring

end RingHankel

-- Part 3: Nonvanishing at (2, -1) in ℤ

private def fibZ : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => fibZ (n + 1) + fibZ n

private lemma fibZ_pos (n : ℕ) : 0 < fibZ (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [fibZ]
    | 1 => simp [fibZ]
    | n + 2 =>
      have hrec : fibZ (n + 2 + 1) = fibZ (n + 2) + fibZ (n + 1) := rfl
      rw [hrec]
      have h1 : 0 < fibZ (n + 2) := ih (n + 1) (by omega)
      have h2 : 0 < fibZ (n + 1) := ih n (by omega)
      omega

private lemma fibZ_cassini (n : ℕ) :
    fibZ (n + 2) * fibZ n - fibZ (n + 1) ^ 2 = (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero => simp [fibZ]
  | succ n ih =>
    have hrec1 : fibZ (n + 3) = fibZ (n + 2) + fibZ (n + 1) := rfl
    have hrec2 : fibZ (n + 2) = fibZ (n + 1) + fibZ n := rfl
    rw [hrec1, pow_succ]
    linear_combination -ih - fibZ (n + 2) * hrec2

private def triSign (n : ℕ) : ℤ := (-1 : ℤ) ^ (n * (n - 1) / 2)

private lemma triSign_sq (n : ℕ) : triSign n ^ 2 = 1 := by
  unfold triSign
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma triSign_step (n : ℕ) (hn : 1 ≤ n) :
    triSign (n + 1) * triSign (n - 1) = -1 := by
  unfold triSign
  rw [← pow_add]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hodd : (m + 2) * (m + 1) / 2 + m * (m - 1) / 2 = 2 * ((m * m + m) / 2) + 1 := by
    cases m with
    | zero => simp
    | succ k =>
      have h1 : 2 ∣ (k + 3) * (k + 2) := by
        rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨(2 * t + 3) * (t + 1), by ring⟩
        · exact ⟨(t + 2) * (2 * t + 3), by ring⟩
      have h2 : 2 ∣ (k + 1) * k := by
        rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨(2 * t + 1) * t, by ring⟩
        · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
      have h3 : 2 ∣ (k + 1) * (k + 1) + (k + 1) := by
        rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨2 * t * t + 3 * t + 1, by ring⟩
        · exact ⟨2 * t * t + 5 * t + 3, by ring⟩
      have ha : (k + 3) * (k + 2) / 2 * 2 = (k + 3) * (k + 2) := Nat.div_mul_cancel h1
      have hb : (k + 1) * k / 2 * 2 = (k + 1) * k := Nat.div_mul_cancel h2
      have hc : ((k + 1) * (k + 1) + (k + 1)) / 2 * 2 = (k + 1) * (k + 1) + (k + 1) :=
        Nat.div_mul_cancel h3
      have heq1 : k + 1 + 2 = k + 3 := by omega
      have heq2 : k + 1 + 1 = k + 2 := by omega
      have heq3 : k + 1 - 1 = k := by omega
      rw [heq1, heq2, heq3]
      have hlin : (k + 3) * (k + 2) + (k + 1) * k = 2 * ((k + 1) * (k + 1) + (k + 1)) + 2 := by ring
      omega
  rw [hodd, pow_succ, pow_mul]
  norm_num

private lemma hDet_spec_eq (n : ℕ) : hDet (2 : ℤ) (-1 : ℤ) n = triSign n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [hDet_zero, triSign]
    | 1 => simp [hDet_one, triSign]
    | n + 2 =>
      have h1 := eq1_ring (2 : ℤ) (-1 : ℤ) (n + 1) (by omega)
      have hc : (1 - (2 : ℤ) - (-1 : ℤ)) = 0 := by norm_num
      rw [hc] at h1
      simp only [zero_mul, add_zero, Nat.add_sub_cancel] at h1
      have hne : ((-1 : ℤ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      have h0 : hDet 2 (-1) (n + 2) * hDet 2 (-1) n - (-1) * hDet 2 (-1) (n + 1) ^ 2 = 0 :=
        (mul_eq_zero.mp h1).resolve_left hne
      rw [ih n (by omega), ih (n + 1) (by omega), triSign_sq] at h0
      have hmul : hDet 2 (-1) (n + 2) * triSign n = triSign (n + 2) * triSign n := by
        have hstep := triSign_step (n + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hstep
        linarith
      have htn : triSign n ≠ 0 := by
        intro hz; have := triSign_sq n; rw [hz] at this; norm_num at this
      exact mul_right_cancel₀ htn hmul

private lemma qSeq_spec_eq (n : ℕ) : qSeq (2 : ℤ) (-1 : ℤ) n = bSeq (2 : ℤ) (-1 : ℤ) n := by
  cases n with
  | zero => simp [qSeq, bSeq_zero]
  | succ n => simp [qSeq]

private lemma uCDet_spec_eq (n : ℕ) : uCDet (2 : ℤ) (-1 : ℤ) n = uDet (2 : ℤ) (-1 : ℤ) n := by
  unfold uCDet uDet
  congr 1; ext i j
  simp [Hmat, qSeq_spec_eq]

private lemma uDet_spec_eq (n : ℕ) : uDet (2 : ℤ) (-1 : ℤ) n = triSign n * fibZ (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [uDet_zero, triSign, fibZ]
    | 1 => simp [uDet_one, triSign, fibZ]
    | n + 2 =>
      have h2 := eq2_ring (2 : ℤ) (-1 : ℤ) (n + 1) (by omega)
      rw [uCDet_spec_eq, uCDet_spec_eq, hDet_spec_eq, Nat.add_sub_cancel] at h2
      have hsq : ((-1 : ℤ) ^ (n + 1) * triSign (n + 1)) ^ 2 = 1 := by
        rw [mul_pow, triSign_sq, mul_one, ← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hsq] at h2
      have hmul : uDet 2 (-1) (n + 2) * uDet 2 (-1) n =
          (-1 : ℤ) ^ (n + 1) - uDet 2 (-1) (n + 1) ^ 2 := by
        have hp : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have hp1 : (-1 : ℤ) ^ n * (-1 : ℤ) ^ (n + 1) = -1 := by
          rw [pow_succ, ← mul_assoc, hp, one_mul]
        have h2' := congrArg (fun z => (-1 : ℤ) ^ n * z) h2
        calc uDet 2 (-1) (n + 2) * uDet 2 (-1) n
            = ((-1 : ℤ) ^ n * (-1 : ℤ) ^ n) * (uDet 2 (-1) (n + 2) * uDet 2 (-1) n) := by rw [hp, one_mul]
          _ = (-1 : ℤ) ^ n * (uDet 2 (-1) (n + 2) * ((-1 : ℤ) ^ n * uDet 2 (-1) n)) := by ring
          _ = (-1 : ℤ) ^ n * ((-1 : ℤ) ^ (n + 1) * uDet 2 (-1) (n + 1) * uDet 2 (-1) (n + 1) - 1) := h2'
          _ = ((-1 : ℤ) ^ n * (-1 : ℤ) ^ (n + 1)) * uDet 2 (-1) (n + 1) ^ 2 - (-1 : ℤ) ^ n := by ring
          _ = (-1 : ℤ) ^ (n + 1) - uDet 2 (-1) (n + 1) ^ 2 := by rw [hp1, pow_succ]; ring
      rw [ih n (by omega), ih (n + 1) (by omega)] at hmul
      have hcas := fibZ_cassini (n + 1)
      have hstep := triSign_step (n + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hstep
      have htarget : (triSign (n + 2) * fibZ (n + 3)) * (triSign n * fibZ (n + 1)) =
          (-1 : ℤ) ^ (n + 1) - (triSign (n + 1) * fibZ (n + 2)) ^ 2 := by
        rw [mul_pow, triSign_sq, one_mul]
        calc (triSign (n + 2) * fibZ (n + 3)) * (triSign n * fibZ (n + 1))
            = (triSign (n + 2) * triSign n) * (fibZ (n + 3) * fibZ (n + 1)) := by ring
          _ = -(fibZ (n + 3) * fibZ (n + 1)) := by rw [hstep]; ring
          _ = (-1 : ℤ) ^ (n + 1) - fibZ (n + 2) ^ 2 := by
              rw [pow_succ] at hcas; linear_combination -hcas
      have hun_ne : triSign n * fibZ (n + 1) ≠ 0 := by
        apply mul_ne_zero
        · intro hz; have := triSign_sq n; rw [hz] at this; norm_num at this
        · exact ne_of_gt (fibZ_pos n)
      exact mul_right_cancel₀ hun_ne (hmul.trans htarget.symm)

-- Part 4: Generic field conservation laws in FractionRing (Polynomial (Polynomial ℤ))

private abbrev BaseRing := Polynomial (Polynomial ℤ)
private noncomputable abbrev BaseField := FractionRing BaseRing

private noncomputable def R_ring : BaseRing := Polynomial.C Polynomial.X
private noncomputable def S_ring : BaseRing := Polynomial.X

private noncomputable def evBase (r s : ℤ) : BaseRing →+* ℤ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom r) s

private lemma evBase_R (r s : ℤ) : evBase r s R_ring = r := by
  simp [evBase, R_ring]

private lemma evBase_S (r s : ℤ) : evBase r s S_ring = s := by
  simp [evBase, S_ring]

private noncomputable def toBF : BaseRing →+* BaseField :=
  algebraMap BaseRing BaseField

private noncomputable def R_f : BaseField := toBF R_ring
private noncomputable def S_f : BaseField := toBF S_ring

private lemma toBF_ne_zero_of_ev {x : BaseRing} (h : evBase 2 (-1) x ≠ 0) : toBF x ≠ 0 := by
  intro h0
  have hx : x = 0 := IsFractionRing.injective BaseRing BaseField (h0.trans (map_zero toBF).symm)
  rw [hx, map_zero] at h
  exact h rfl

private lemma S_f_ne : S_f ≠ 0 :=
  toBF_ne_zero_of_ev (by rw [evBase_S]; norm_num)

private lemma hDet_f_ne (n : ℕ) : hDet R_f S_f n ≠ 0 := by
  rw [show hDet R_f S_f n = toBF (hDet R_ring S_ring n) from (map_hDet toBF R_ring S_ring n).symm]
  apply toBF_ne_zero_of_ev
  rw [map_hDet, evBase_R, evBase_S, hDet_spec_eq]
  intro hz; have := triSign_sq n; rw [hz] at this; norm_num at this

private lemma uDet_f_ne (n : ℕ) : uDet R_f S_f n ≠ 0 := by
  rw [show uDet R_f S_f n = toBF (uDet R_ring S_ring n) from (map_uDet toBF R_ring S_ring n).symm]
  apply toBF_ne_zero_of_ev
  rw [map_uDet, evBase_R, evBase_S, uDet_spec_eq]
  apply mul_ne_zero
  · intro hz; have := triSign_sq n; rw [hz] at this; norm_num at this
  · exact ne_of_gt (fibZ_pos n)

private lemma uCDet_f_ne (n : ℕ) : uCDet R_f S_f n ≠ 0 := by
  rw [show uCDet R_f S_f n = toBF (uCDet R_ring S_ring n) from (map_uCDet toBF R_ring S_ring n).symm]
  apply toBF_ne_zero_of_ev
  rw [map_uCDet, evBase_R, evBase_S, uCDet_spec_eq, uDet_spec_eq]
  apply mul_ne_zero
  · intro hz; have := triSign_sq n; rw [hz] at this; norm_num at this
  · exact ne_of_gt (fibZ_pos n)

private noncomputable def wF (n : ℕ) : BaseField :=
  uCDet R_f S_f n / S_f ^ (n - 1)

private lemma wF_ne (n : ℕ) : wF n ≠ 0 :=
  div_ne_zero (uCDet_f_ne n) (pow_ne_zero _ S_f_ne)

private lemma eq1_f (n : ℕ) (hn : 1 ≤ n) :
    hDet R_f S_f (n + 1) * hDet R_f S_f (n - 1) =
      S_f * hDet R_f S_f n ^ 2 - (1 - R_f - S_f) * uDet R_f S_f n * uDet R_f S_f (n - 1) := by
  have h := eq1_ring R_f S_f n hn
  have h0 := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ S_f_ne)
  linear_combination h0

private lemma eq2_f (n : ℕ) (hn : 1 ≤ n) :
    wF (n + 1) * uDet R_f S_f (n - 1) = wF n * uDet R_f S_f n - S_f * hDet R_f S_f n ^ 2 := by
  have h := eq2_ring R_f S_f n hn
  unfold wF
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  have hs : S_f ≠ 0 := S_f_ne
  have hm : S_f ^ m ≠ 0 := pow_ne_zero m hs
  rw [pow_succ] at h ⊢
  field_simp [hs, hm]
  apply mul_left_cancel₀ hm
  linear_combination h

private lemma eq3_f (n : ℕ) (hn : 1 ≤ n) :
    uDet R_f S_f (n + 1) * wF n =
      S_f * wF (n + 1) * uDet R_f S_f n + (1 - R_f - S_f) * S_f * hDet R_f S_f n * vDet R_f S_f n := by
  have h := eq3_ring R_f S_f n hn
  unfold wF
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hs : S_f ≠ 0 := S_f_ne
  have hm : S_f ^ m ≠ 0 := pow_ne_zero m hs
  rw [pow_succ] at h ⊢
  field_simp [hs, hm]
  linear_combination h

private lemma eq4_f (n : ℕ) (hn : 1 ≤ n) :
    hDet R_f S_f (n + 1) * vDet R_f S_f (n - 1) =
      hDet R_f S_f n * vDet R_f S_f n - uDet R_f S_f n ^ 2 :=
  eq4_ring R_f S_f n hn

-- Conservation law 1: K_n = S_f, i.e., h(n-1) u(n+1) + S h(n+1) u(n-1) = S h(n) u(n)
private noncomputable def Kval (n : ℕ) : BaseField :=
  (hDet R_f S_f (n - 1) * uDet R_f S_f (n + 1) + S_f * hDet R_f S_f (n + 1) * uDet R_f S_f (n - 1)) /
    (hDet R_f S_f n * uDet R_f S_f n)

private lemma Kval_step (n : ℕ) (hn : 1 ≤ n) : Kval (n + 1) = Kval n := by
  set s := S_f
  set c := 1 - R_f - S_f
  set hm1 := hDet R_f S_f (n - 1)
  set hn0 := hDet R_f S_f n
  set hp1 := hDet R_f S_f (n + 1)
  set hp2 := hDet R_f S_f (n + 2)
  set um1 := uDet R_f S_f (n - 1)
  set un0 := uDet R_f S_f n
  set up1 := uDet R_f S_f (n + 1)
  set up2 := uDet R_f S_f (n + 2)
  set vn0 := vDet R_f S_f n
  set vp1 := vDet R_f S_f (n + 1)
  set wn0 := wF n
  set wp1 := wF (n + 1)
  set wp2 := wF (n + 2)
  have e1n : hp1 * hm1 = s * hn0 ^ 2 - c * un0 * um1 := eq1_f n hn
  have e1p : hp2 * hn0 = s * hp1 ^ 2 - c * up1 * un0 := by
    simpa [Nat.add_sub_cancel] using eq1_f (n + 1) (by omega)
  have e2n : wp1 * um1 = wn0 * un0 - s * hn0 ^ 2 := eq2_f n hn
  have e2p : wp2 * un0 = wp1 * up1 - s * hp1 ^ 2 := by
    simpa [Nat.add_sub_cancel] using eq2_f (n + 1) (by omega)
  have e3n : up1 * wn0 = s * wp1 * un0 + c * s * hn0 * vn0 := eq3_f n hn
  have e3p : up2 * wp1 = s * wp2 * up1 + c * s * hp1 * vp1 := eq3_f (n + 1) (by omega)
  have e4p : hp2 * vn0 = hp1 * vp1 - up1 ^ 2 := by
    simpa [Nat.add_sub_cancel] using eq4_f (n + 1) (by omega)
  set M := s * hn0 ^ 2 * wp2 + c * s * hn0 ^ 2 * up1 + s * hp1 ^ 2 * wn0 - c * wn0 * un0 * up1
  have hL : Kval n * (hn0 * hp1 * wp1) = M := by
    have h1 : (hm1 * up1 + s * hp1 * um1) * (hp1 * wp1) = un0 * M := by
      linear_combination (up1 * wp1) * e1n + (s * hp1 ^ 2 - c * un0 * up1) * e2n - (s * hn0 ^ 2) * e2p
    have hhn : hn0 ≠ 0 := hDet_f_ne n
    have hun : un0 ≠ 0 := uDet_f_ne n
    change (hm1 * up1 + s * hp1 * um1) / (hn0 * un0) * (hn0 * hp1 * wp1) = M
    field_simp [hhn, hun]
    linear_combination h1
  have hR : Kval (n + 1) * (hn0 * hp1 * wp1) = M := by
    have h2 : (hn0 * up2 + s * hp2 * un0) * (hn0 * wp1) = up1 * M := by
      linear_combination hn0 ^ 2 * e3p - (c * s * hn0 ^ 2) * e4p +
        (s * un0 * wp1 + c * s * hn0 * vn0) * e1p - (s * hp1 ^ 2 - c * un0 * up1) * e3n
    have hhp1 : hp1 ≠ 0 := hDet_f_ne (n + 1)
    have hup1 : up1 ≠ 0 := uDet_f_ne (n + 1)
    have hK : Kval (n + 1) = (hn0 * up2 + s * hp2 * un0) / (hp1 * up1) := by
      unfold Kval; simp only [Nat.add_sub_cancel]; rfl
    rw [hK]
    field_simp [hhp1, hup1]
    linear_combination h2
  have hne : hn0 * hp1 * wp1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hDet_f_ne n) (hDet_f_ne (n + 1))) (wF_ne (n + 1))
  exact mul_right_cancel₀ hne (hR.trans hL.symm)

private lemma Kval_one : Kval 1 = S_f := by
  unfold Kval
  simp only [Nat.sub_self, show (1 + 1 : ℕ) = 2 from rfl,
    hDet_zero, hDet_one, uDet_zero, uDet_one, hDet_two, uDet_two]
  ring

private lemma eqB_f (n : ℕ) (hn : 1 ≤ n) :
    hDet R_f S_f (n - 1) * uDet R_f S_f (n + 1) + S_f * hDet R_f S_f (n + 1) * uDet R_f S_f (n - 1) =
      S_f * hDet R_f S_f n * uDet R_f S_f n := by
  have hK : Kval n = S_f := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    clear hn
    induction m with
    | zero => exact Kval_one
    | succ m ih => rw [Kval_step (m + 1) (by omega), ih]
  unfold Kval at hK
  have hne : hDet R_f S_f n * uDet R_f S_f n ≠ 0 := mul_ne_zero (hDet_f_ne n) (uDet_f_ne n)
  have := (div_eq_iff hne).mp hK
  linear_combination this

-- Derived identity (C_n): h(n+2) h(n-1) - S^2 h(n+1) h(n) = -c * S * u(n)^2
private lemma eqC_f (n : ℕ) (hn : 1 ≤ n) :
    hDet R_f S_f (n + 2) * hDet R_f S_f (n - 1) - S_f ^ 2 * hDet R_f S_f (n + 1) * hDet R_f S_f n =
      -(1 - R_f - S_f) * S_f * uDet R_f S_f n ^ 2 := by
  have e1n := eq1_f n hn
  have e1p : hDet R_f S_f (n + 2) * hDet R_f S_f n =
      S_f * hDet R_f S_f (n + 1) ^ 2 - (1 - R_f - S_f) * uDet R_f S_f (n + 1) * uDet R_f S_f n := by
    simpa [Nat.add_sub_cancel] using eq1_f (n + 1) (by omega)
  have eBn := eqB_f n hn
  have hmul : hDet R_f S_f n *
      (hDet R_f S_f (n + 2) * hDet R_f S_f (n - 1) - S_f ^ 2 * hDet R_f S_f (n + 1) * hDet R_f S_f n) =
      hDet R_f S_f n * (-(1 - R_f - S_f) * S_f * uDet R_f S_f n ^ 2) := by
    linear_combination hDet R_f S_f (n - 1) * e1p + (S_f * hDet R_f S_f (n + 1)) * e1n -
      ((1 - R_f - S_f) * uDet R_f S_f n) * eBn
  exact mul_left_cancel₀ (hDet_f_ne n) hmul

-- Conservation law 2: J_n = S^3 * (2 * S + R - 2)
private noncomputable def Jval (n : ℕ) : BaseField :=
  (hDet R_f S_f (n + 2) * hDet R_f S_f (n - 2) - S_f ^ 2 * hDet R_f S_f (n + 1) * hDet R_f S_f (n - 1)) /
    hDet R_f S_f n ^ 2

private lemma Jval_formula (n : ℕ) (hn : 2 ≤ n) :
    Jval n * (hDet R_f S_f n * hDet R_f S_f (n + 1) * hDet R_f S_f (n - 1)) =
      S_f ^ 4 * hDet R_f S_f n ^ 3 +
      S_f ^ 3 * (S_f - 2) * hDet R_f S_f (n + 1) * hDet R_f S_f (n - 1) * hDet R_f S_f n -
      (1 - R_f - S_f) * S_f ^ 3 *
        (hDet R_f S_f (n + 1) * uDet R_f S_f (n - 1) ^ 2 + hDet R_f S_f (n - 1) * uDet R_f S_f n ^ 2) := by
  set s := S_f
  set c := 1 - R_f - S_f
  set hm2 := hDet R_f S_f (n - 2)
  set hm1 := hDet R_f S_f (n - 1)
  set hn0 := hDet R_f S_f n
  set hp1 := hDet R_f S_f (n + 1)
  set hp2 := hDet R_f S_f (n + 2)
  set um1 := uDet R_f S_f (n - 1)
  set un0 := uDet R_f S_f n
  have eCn : hp2 * hm1 - s ^ 2 * hp1 * hn0 = -c * s * un0 ^ 2 := eqC_f n (by omega)
  have eCm : hp1 * hm2 - s ^ 2 * hn0 * hm1 = -c * s * um1 ^ 2 := by
    have h := eqC_f (n - 1) (by omega)
    have h1 : n - 1 + 2 = n + 1 := by omega
    have h2 : n - 1 - 1 = n - 2 := by omega
    have h3 : n - 1 + 1 = n := by omega
    rwa [h1, h2, h3] at h
  have e1n : hp1 * hm1 = s * hn0 ^ 2 - c * un0 * um1 := eq1_f n (by omega)
  have hmul : hn0 * ((hp2 * hm1) * (hp1 * hm2) - s ^ 2 * (hp1 * hm1) ^ 2) =
      hn0 * (hn0 * (s ^ 4 * hn0 ^ 3 + s ^ 3 * (s - 2) * hp1 * hm1 * hn0 -
        c * s ^ 3 * (hp1 * um1 ^ 2 + hm1 * un0 ^ 2))) := by
    have hprod : (hp2 * hm1 - s ^ 2 * hp1 * hn0) * (hp1 * hm2 - s ^ 2 * hn0 * hm1) =
        (-c * s * un0 ^ 2) * (-c * s * um1 ^ 2) := by rw [eCn, eCm]
    have hsq : (c * un0 * um1) ^ 2 = (s * hn0 ^ 2 - hp1 * hm1) ^ 2 := by
      have : c * un0 * um1 = s * hn0 ^ 2 - hp1 * hm1 := by linear_combination e1n
      rw [this]
    linear_combination hn0 * hprod + (s ^ 2 * hn0 * hp1 * hn0) * eCm +
      (s ^ 2 * hn0 * hm1 * hn0) * eCn + (s ^ 2 * hn0) * hsq
  have hhn : hn0 ≠ 0 := hDet_f_ne n
  have hne : hp1 * hm1 ≠ 0 := mul_ne_zero (hDet_f_ne (n + 1)) (hDet_f_ne (n - 1))
  have hdiv : hp2 * hm2 - s ^ 2 * hp1 * hm1 =
      hn0 * (s ^ 4 * hn0 ^ 3 + s ^ 3 * (s - 2) * hp1 * hm1 * hn0 -
        c * s ^ 3 * (hp1 * um1 ^ 2 + hm1 * un0 ^ 2)) / (hp1 * hm1) := by
    rw [eq_div_iff hne]
    have := mul_left_cancel₀ hhn hmul
    linear_combination this
  have hhp1 : hp1 ≠ 0 := hDet_f_ne (n + 1)
  have hhm1 : hm1 ≠ 0 := hDet_f_ne (n - 1)
  change (hp2 * hm2 - s ^ 2 * hp1 * hm1) / hn0 ^ 2 * (hn0 * hp1 * hm1) = _
  rw [hdiv]
  field_simp [hhn, hhp1, hhm1]

private lemma Jval_step (n : ℕ) (hn : 2 ≤ n) : Jval (n + 1) = Jval n := by
  set s := S_f
  set c := 1 - R_f - S_f
  set hm1 := hDet R_f S_f (n - 1)
  set hn0 := hDet R_f S_f n
  set hp1 := hDet R_f S_f (n + 1)
  set hp2 := hDet R_f S_f (n + 2)
  set um1 := uDet R_f S_f (n - 1)
  set un0 := uDet R_f S_f n
  set up1 := uDet R_f S_f (n + 1)
  have hf1 := Jval_formula n hn
  have hf2 : Jval (n + 1) * (hp1 * hp2 * hn0) =
      s ^ 4 * hp1 ^ 3 + s ^ 3 * (s - 2) * hp2 * hn0 * hp1 -
      c * s ^ 3 * (hp2 * un0 ^ 2 + hn0 * up1 ^ 2) := by
    simpa [Nat.add_sub_cancel] using Jval_formula (n + 1) (by omega)
  have e1n : hp1 * hm1 = s * hn0 ^ 2 - c * un0 * um1 := eq1_f n (by omega)
  have e1p : hp2 * hn0 = s * hp1 ^ 2 - c * up1 * un0 := by
    simpa [Nat.add_sub_cancel] using eq1_f (n + 1) (by omega)
  have eBn : hm1 * up1 + s * hp1 * um1 = s * hn0 * un0 := eqB_f n (by omega)
  have hhm1 : hm1 ≠ 0 := hDet_f_ne (n - 1)
  have hhn0 : hn0 ≠ 0 := hDet_f_ne n
  have hhp1 : hp1 ≠ 0 := hDet_f_ne (n + 1)
  have hhp2 : hp2 ≠ 0 := hDet_f_ne (n + 2)
  have hcross : (s ^ 4 * hn0 ^ 3 + s ^ 3 * (s - 2) * hp1 * hm1 * hn0 -
        c * s ^ 3 * (hp1 * um1 ^ 2 + hm1 * un0 ^ 2)) * (hp2 * hn0) =
      (s ^ 4 * hp1 ^ 3 + s ^ 3 * (s - 2) * hp2 * hn0 * hp1 -
        c * s ^ 3 * (hp2 * un0 ^ 2 + hn0 * up1 ^ 2)) * (hm1 * hn0) := by
    have h_hp2 : hp2 = (s * hp1 ^ 2 - c * up1 * un0) / hn0 := eq_div_of_mul_eq hhn0 e1p
    have h_up1 : up1 = (s * hn0 * un0 - s * hp1 * um1) / hm1 := by
      apply eq_div_of_mul_eq hhm1; linear_combination eBn
    have h_hm1 : hm1 = (s * hn0 ^ 2 - c * un0 * um1) / hp1 := by
      apply eq_div_of_mul_eq hhp1; linear_combination e1n
    rw [h_hp2, h_up1]
    field_simp [hhn0, hhm1]
    rw [h_hm1]
    field_simp [hhp1]
    ring
  have heq : Jval (n + 1) * (hn0 * hp1 * hm1 * hp2 * hn0) =
      Jval n * (hn0 * hp1 * hm1 * hp2 * hn0) := by
    calc Jval (n + 1) * (hn0 * hp1 * hm1 * hp2 * hn0)
        = (Jval (n + 1) * (hp1 * hp2 * hn0)) * (hm1 * hn0) := by ring
      _ = (s ^ 4 * hp1 ^ 3 + s ^ 3 * (s - 2) * hp2 * hn0 * hp1 -
            c * s ^ 3 * (hp2 * un0 ^ 2 + hn0 * up1 ^ 2)) * (hm1 * hn0) := by rw [hf2]
      _ = (s ^ 4 * hn0 ^ 3 + s ^ 3 * (s - 2) * hp1 * hm1 * hn0 -
            c * s ^ 3 * (hp1 * um1 ^ 2 + hm1 * un0 ^ 2)) * (hp2 * hn0) := hcross.symm
      _ = (Jval n * (hn0 * hp1 * hm1)) * (hp2 * hn0) := by rw [hf1]
      _ = Jval n * (hn0 * hp1 * hm1 * hp2 * hn0) := by ring
  have hne : hn0 * hp1 * hm1 * hp2 * hn0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hhn0 hhp1) hhm1) hhp2) hhn0
  exact mul_right_cancel₀ hne heq

private lemma Jval_two : Jval 2 = S_f ^ 3 * (2 * S_f + R_f - 2) := by
  have h0 : hDet R_f S_f 0 = 1 := hDet_zero R_f S_f
  have h1 : hDet R_f S_f 1 = 1 := hDet_one R_f S_f
  have h2 : hDet R_f S_f 2 = R_f + 2 * S_f - 1 := hDet_two R_f S_f
  have u1 : uDet R_f S_f 1 = 1 := uDet_one R_f S_f
  have u2 : uDet R_f S_f 2 = S_f * (2 - R_f - 2 * S_f) := uDet_two R_f S_f
  have eC1 : hDet R_f S_f 3 * hDet R_f S_f 0 - S_f ^ 2 * hDet R_f S_f 2 * hDet R_f S_f 1 =
      -(1 - R_f - S_f) * S_f * uDet R_f S_f 1 ^ 2 := eqC_f 1 le_rfl
  have eC2 : hDet R_f S_f 4 * hDet R_f S_f 1 - S_f ^ 2 * hDet R_f S_f 3 * hDet R_f S_f 2 =
      -(1 - R_f - S_f) * S_f * uDet R_f S_f 2 ^ 2 := eqC_f 2 (by omega)
  rw [h0, h1, h2, u1] at eC1
  rw [h1, h2, u2] at eC2
  have h3 : hDet R_f S_f 3 = S_f ^ 2 * (R_f + 2 * S_f - 1) - (1 - R_f - S_f) * S_f := by
    linear_combination eC1
  have h4 : hDet R_f S_f 4 = S_f ^ 2 * hDet R_f S_f 3 * (R_f + 2 * S_f - 1) -
      (1 - R_f - S_f) * S_f * (S_f * (2 - R_f - 2 * S_f)) ^ 2 := by
    linear_combination eC2
  unfold Jval
  have h2ne : hDet R_f S_f 2 ≠ 0 := hDet_f_ne 2
  rw [div_eq_iff (pow_ne_zero 2 h2ne)]
  simp only [Nat.sub_self, show 2 - 1 = 1 from rfl, h0, h1, h2, h4, h3]
  ring

private lemma somos4_baseField (n : ℕ) (hn : 2 ≤ n) :
    hDet R_f S_f (n + 2) * hDet R_f S_f (n - 2) =
      S_f ^ 2 * hDet R_f S_f (n + 1) * hDet R_f S_f (n - 1) +
      S_f ^ 3 * (2 * S_f + R_f - 2) * hDet R_f S_f n ^ 2 := by
  have hJ : Jval n = S_f ^ 3 * (2 * S_f + R_f - 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    clear hn
    induction m with
    | zero => exact Jval_two
    | succ m ih => rw [Jval_step (m + 2) (by omega), ih]
  unfold Jval at hJ
  have hne : hDet R_f S_f n ^ 2 ≠ 0 := pow_ne_zero 2 (hDet_f_ne n)
  have := (div_eq_iff hne).mp hJ
  linear_combination this

lemma main_proof :
    ∀ r s : ℤ, ∀ n ≥ 4, hankel r s n * hankel r s (n - 4) =
      s ^ 2 * hankel r s (n - 1) * hankel r s (n - 3) +
        s ^ 3 * (2 * s + r - 2) * hankel r s (n - 2) ^ 2 := by
  intro r s n hn
  have hbf := somos4_baseField (n - 1) (by omega)
  have hring :
      hDet R_ring S_ring (n - 1 + 2) * hDet R_ring S_ring (n - 1 - 2) =
        S_ring ^ 2 * hDet R_ring S_ring (n - 1 + 1) * hDet R_ring S_ring (n - 1 - 1) +
        S_ring ^ 3 * (2 * S_ring + R_ring - 2) * hDet R_ring S_ring (n - 1) ^ 2 := by
    apply IsFractionRing.injective BaseRing BaseField
    change toBF _ = toBF _
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_hDet, R_f, S_f] using hbf
  have hev := congrArg (evBase r s) hring
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_hDet, evBase_R, evBase_S] at hev
  have hEq : ∀ k : ℕ, hankel r s k = hDet r s (k + 1) := by
    intro k
    unfold hankel hDet Hmat bSeq
    congr 1; ext i j
    exact (genR_int r s (i.val + j.val + 1)).symm
  rw [hEq n, hEq (n - 4), hEq (n - 1), hEq (n - 3), hEq (n - 2)]
  have h1 : n - 1 + 2 = n + 1 := by omega
  have h2 : n - 1 - 2 = n - 4 + 1 := by omega
  have h3 : n - 2 + 1 + 1 = n - 1 + 1 := by omega
  have h4 : n - 1 - 1 = n - 3 + 1 := by omega
  have h5 : n - 1 = n - 2 + 1 := by omega
  rw [h1, h2, h4, h5, h3] at hev
  exact hev

end OMA.P_oeis_a160702

theorem OMA.solution : type_of% @OMA.S_oeis_a160702.main :=
  OMA.P_oeis_a160702.main_proof
