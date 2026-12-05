import FormalConjectures.OEIS.«228552»

-- Reduction OeisA228552.conjecture.R3
-- Credit: @perturbedmuffin

/-!
# Short recurrences in the two odd-prime moment sequences

The parity blocks of the prime-sum matrix are controlled by Hankel matrices
of the odd-prime indicator and its one-term shift. In each family, the
invertible block at the preceding size supplies a monic recurrence for the
current prefix. Any singularity would then give a nonzero connection
polynomial of lower degree on that same prefix. The two hypotheses exclude
these shorter recurrences separately. The size-eight blocks are evaluated
directly.
-/

namespace OMA.R_OeisA228552_conjecture_R3

open scoped BigOperators Matrix

private def moments (s j : ℕ) : ℚ := if Nat.Prime (2 * j + 3 + 2 * s) then 1 else 0

private def hankel (f : ℕ → ℚ) (m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun (i j : Fin m) => f (i.val + j.val)

/-- A nonzero connection polynomial of degree below m annihilates the
first 2*m-1 moments wherever its nonzero coefficients fit. -/
private def ShortFit (f : ℕ → ℚ) (m : ℕ) : Prop :=
  ∃ c : Fin m → ℚ, c ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin m, c j ≠ 0 → t + j.val < 2 * m - 1) →
      ∑ j : Fin m, c j * f (t + j.val) = 0

/-- The odd-prime indicator admits no short rational recurrence in its
prefix of length 2*m-1. -/
def H1 : Prop :=
  ∀ m : ℕ, 8 < m →
    ¬ ∃ c : Fin m → ℚ, c ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, c j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, c j * (if Nat.Prime (2 * (t + j.val) + 3) then 1 else 0) = 0

/-- The one-term shift admits no short rational recurrence in its
prefix of length 2*m-1. -/
def H2 : Prop :=
  ∀ m : ℕ, 8 < m →
    ¬ ∃ c : Fin m → ℚ, c ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, c j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, c j * (if Nat.Prime (2 * (t + j.val) + 5) then 1 else 0) = 0

/-- An order-m recurrence propagates the initial m zero convolutions
of a singular Hankel matrix to every window in the prefix. -/
theorem shortFit_of_singular (f : ℕ → ℚ) (m : ℕ)
    (r : Fin m → ℚ)
    (hr : ∀ t : ℕ, t + m < 2 * m - 1 →
      f (t + m) = ∑ j : Fin m, r j * f (t + j.val))
    (hd : (hankel f m).det = 0) : ShortFit f m := by
  obtain ⟨c, hc, hker⟩ := (hankel f m).exists_mulVec_eq_zero_iff.mpr hd
  refine ⟨c, hc, ?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro hwindow
    by_cases ht : t < m
    · have hrow := congrFun hker (⟨t, ht⟩ : Fin m)
      simpa [hankel, Matrix.mulVec, dotProduct, mul_comm] using hrow
    · calc
        (∑ j : Fin m, c j * f (t + j.val)) =
            ∑ j : Fin m, ∑ i : Fin m, r i * (c j * f ((t - m + i.val) + j.val)) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : c j = 0
          · simp [hj]
          · have hprefix : t - m + j.val + m < 2 * m - 1 := by
              have := hwindow j hj
              omega
            have heq : t + j.val = (t - m + j.val) + m := by omega
            rw [heq, hr (t - m + j.val) hprefix, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            have harg : t - m + j.val + i.val = t - m + i.val + j.val := by omega
            rw [harg]
            ring
        _ = ∑ i : Fin m, r i * (∑ j : Fin m, c j * f ((t - m + i.val) + j.val)) := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
        _ = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          have hi : t - m + i.val < t := by have := i.isLt; omega
          rw [ih _ hi, mul_zero]
          intro j hj
          have := hwindow j hj
          omega

/-- Invertibility at order p supplies the first p coefficients of an
order-(p+1) recurrence for its length-(2*p+1) prefix. -/
theorem extend_hankel (f : ℕ → ℚ) (p : ℕ)
    (hp : (hankel f p).det ≠ 0) (hfit : ¬ ShortFit f (p + 1)) :
    (hankel f (p + 1)).det ≠ 0 := by
  have hsurj : Function.Surjective (hankel f p).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hp))
  obtain ⟨r, hr⟩ := hsurj (fun i : Fin p => f (i.val + (p + 1)))
  let a : Fin (p + 1) → ℚ := Fin.lastCases 0 r
  intro hzero
  apply hfit (shortFit_of_singular f (p + 1) a ?_ hzero)
  intro t ht
  have htp : t < p := by omega
  have hrow := congrFun hr (⟨t, htp⟩ : Fin p)
  rw [Fin.sum_univ_castSucc]
  simpa [a, hankel, Matrix.mulVec, dotProduct, mul_comm] using hrow.symm


theorem parity_base_0 : (hankel (moments 0) 8).det ≠ 0 := by
  have h : hankel (moments 0) 8 =
    !![1, 1, 1, 0, 1, 1, 0, 1;
    1, 1, 0, 1, 1, 0, 1, 1;
    1, 0, 1, 1, 0, 1, 1, 0;
    0, 1, 1, 0, 1, 1, 0, 1;
    1, 1, 0, 1, 1, 0, 1, 0;
    1, 0, 1, 1, 0, 1, 0, 0;
    0, 1, 1, 0, 1, 0, 0, 1;
    1, 1, 0, 1, 0, 0, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [hankel, moments, Matrix.of_apply]
  rw [h]
  eval_det
  norm_num

theorem parity_base_1 : (hankel (moments 1) 8).det ≠ 0 := by
  have h : hankel (moments 1) 8 =
    !![1, 1, 0, 1, 1, 0, 1, 1;
    1, 0, 1, 1, 0, 1, 1, 0;
    0, 1, 1, 0, 1, 1, 0, 1;
    1, 1, 0, 1, 1, 0, 1, 0;
    1, 0, 1, 1, 0, 1, 0, 0;
    0, 1, 1, 0, 1, 0, 0, 1;
    1, 1, 0, 1, 0, 0, 1, 1;
    1, 0, 1, 0, 0, 1, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [hankel, moments, Matrix.of_apply]
  rw [h]
  eval_det
  norm_num

-- Parity reindexing adapted from @mattdorman’s proof in PR #37429.
private theorem not_prime_two_mul_ge_two {m : Nat} (hm : 2 ≤ m) : ¬ Nat.Prime (2 * m) := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 m) with h | h <;> omega

theorem parity_even (k : Nat)
    (hA : (hankel (moments 0) k).det ≠ 0) :
    (OeisA69191.primeMatrix ℚ (2 * k)).det ≠ 0 := by
  let A := hankel (moments 0) k
  let M := OeisA69191.primeMatrix ℚ (2 * k)
  let e1 : Fin k ⊕ Fin k ≃ Fin (2 * k) := {
    toFun
      | Sum.inl r => ⟨2 * r.1, by omega⟩
      | Sum.inr r => ⟨2 * r.1 + 1, by omega⟩
    invFun i :=
      if i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩
      else Sum.inr ⟨i.1 / 2, by omega⟩
    left_inv x := by
      rcases x with r | r
      · simp only [Nat.mul_mod_right, ↓reduceIte]; congr 1; ext; dsimp; omega
      · simp only [show (2 * r.1 + 1) % 2 ≠ 0 by omega, ↓reduceIte]; congr 1; ext; dsimp; omega
    right_inv i := by
      ext
      dsimp only []
      split_ifs <;> dsimp <;> omega
  }
  let e2 := (Equiv.sumComm (Fin k) (Fin k)).trans e1
  let B := Matrix.of fun (r c : Fin k) => M (e1 (Sum.inl r)) (e2 (Sum.inr c))
  have hsub : M.submatrix e1 e2 = Matrix.fromBlocks A.transpose B 0 A := by
    ext x y
    rcases x with r | r <;> rcases y with c | c
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.transpose_apply,
        M, A, e1, e2, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumComm_apply,
        Sum.swap_inl, OeisA69191.primeMatrix, hankel, moments, Matrix.of_apply]
      have hidx : 2 * r.1 + (2 * c.1 + 1) + 2 = 2 * (c.1 + r.1) + 3 + 2 * 0 := by omega
      simp only [hidx]
    · simp [B]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        M, e1, e2, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumComm_apply,
        Sum.swap_inl, OeisA69191.primeMatrix]
      have hnp : ¬ Nat.Prime (2 * r.1 + 1 + (2 * c.1 + 1) + 2) := by
        have hidx : 2 * r.1 + 1 + (2 * c.1 + 1) + 2 = 2 * (r.1 + c.1 + 2) := by omega
        rw [hidx]
        exact not_prime_two_mul_ge_two (by omega)
      simp [hnp]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
        M, A, e1, e2, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumComm_apply,
        Sum.swap_inr, OeisA69191.primeMatrix, hankel, moments, Matrix.of_apply]
      have hidx : 2 * r.1 + 1 + 2 * c.1 + 2 = 2 * (r.1 + c.1) + 3 + 2 * 0 := by omega
      simp only [hidx]
  have hdet_sub : (M.submatrix e1 e2).det ≠ 0 := by
    rw [hsub, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose]
    exact mul_ne_zero hA hA
  have hperm : M.submatrix e1 e2 = (M.submatrix e1 e1).submatrix id (Equiv.sumComm (Fin k) (Fin k)) := by
    ext x y; rfl
  rw [hperm, Matrix.det_permute', Matrix.det_submatrix_equiv_self] at hdet_sub
  exact right_ne_zero_of_mul hdet_sub

theorem parity_odd (k : Nat)
    (hC : (hankel (moments 1) k).det ≠ 0) :
    (OeisA69191.primeMatrix ℚ (2 * k + 1)).det ≠ 0 := by
  let C := hankel (moments 1) k
  let M := OeisA69191.primeMatrix ℚ (2 * k + 1)
  let e1 : (Unit ⊕ Fin k) ⊕ Fin k ≃ Fin (2 * k + 1) := {
    toFun
      | Sum.inl (Sum.inl ()) => ⟨0, by omega⟩
      | Sum.inl (Sum.inr r) => ⟨2 * r.1 + 1, by omega⟩
      | Sum.inr r => ⟨2 * r.1 + 2, by omega⟩
    invFun i :=
      if h1 : i.1 = 0 then Sum.inl (Sum.inl ())
      else if h2 : i.1 % 2 = 1 then Sum.inl (Sum.inr ⟨i.1 / 2, by have := i.isLt; omega⟩)
      else Sum.inr ⟨i.1 / 2 - 1, by have := i.isLt; omega⟩
    left_inv x := by
      rcases x with ⟨⟨⟩ | r⟩ | r
      · simp
      · dsimp only []
        rw [dif_neg (by omega), dif_pos (by omega)]
        congr 2; ext; dsimp; omega
      · dsimp only []
        rw [dif_neg (by omega), dif_neg (by omega)]
        congr 1; ext; dsimp; omega
    right_inv i := by
      ext
      dsimp only []
      split_ifs <;> dsimp <;> omega
  }
  let swapTail : (Unit ⊕ Fin k) ⊕ Fin k ≃ (Unit ⊕ Fin k) ⊕ Fin k := {
    toFun
      | Sum.inl (Sum.inl ()) => Sum.inl (Sum.inl ())
      | Sum.inl (Sum.inr r) => Sum.inr r
      | Sum.inr r => Sum.inl (Sum.inr r)
    invFun
      | Sum.inl (Sum.inl ()) => Sum.inl (Sum.inl ())
      | Sum.inl (Sum.inr r) => Sum.inr r
      | Sum.inr r => Sum.inl (Sum.inr r)
    left_inv x := by rcases x with ⟨⟨⟩ | r⟩ | r <;> rfl
    right_inv x := by rcases x with ⟨⟨⟩ | r⟩ | r <;> rfl
  }
  let e2 := swapTail.trans e1
  let v : Matrix (Fin k) Unit ℚ := Matrix.of fun r _ => M (e1 (Sum.inl (Sum.inr r))) (e2 (Sum.inl (Sum.inl ())))
  let TL : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℚ := Matrix.fromBlocks 1 0 v C
  let TR : Matrix (Unit ⊕ Fin k) (Fin k) ℚ := Matrix.of fun x c => M (e1 (Sum.inl x)) (e2 (Sum.inr c))
  have hsub : M.submatrix e1 e2 = Matrix.fromBlocks TL TR 0 C.transpose := by
    ext x y
    rcases x with ⟨⟨⟩ | r⟩ | r <;> rcases y with ⟨⟨⟩ | c⟩ | c
    · simp [TL, M, e1, e2, swapTail, OeisA69191.primeMatrix, Nat.prime_two]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, TL, M, e1, e2, swapTail, Equiv.trans_apply, Equiv.coe_fn_mk,
        OeisA69191.primeMatrix]
      have hnp : ¬ Nat.Prime (0 + (2 * c.1 + 2) + 2) := by
        have hidx : 0 + (2 * c.1 + 2) + 2 = 2 * (c.1 + 2) := by omega
        rw [hidx]
        exact not_prime_two_mul_ge_two (by omega)
      simpa using hnp
    · simp [TR]
    · simp [TL, v]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
        TL, M, C, e1, e2, swapTail, Equiv.trans_apply, Equiv.coe_fn_mk,
        OeisA69191.primeMatrix, hankel, moments, Matrix.of_apply]
      have hidx : 2 * r.1 + 1 + (2 * c.1 + 2) + 2 = 2 * (r.1 + c.1) + 3 + 2 * 1 := by omega
      simp only [hidx]
    · simp [TR]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        M, e1, e2, swapTail, Equiv.trans_apply, Equiv.coe_fn_mk,
        OeisA69191.primeMatrix]
      have hnp : ¬ Nat.Prime (2 * r.1 + 2 + 0 + 2) := by
        have hidx : 2 * r.1 + 2 + 0 + 2 = 2 * (r.1 + 2) := by omega
        rw [hidx]
        exact not_prime_two_mul_ge_two (by omega)
      simpa using hnp
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        M, e1, e2, swapTail, Equiv.trans_apply, Equiv.coe_fn_mk,
        OeisA69191.primeMatrix]
      have hnp : ¬ Nat.Prime (2 * r.1 + 2 + (2 * c.1 + 2) + 2) := by
        have hidx : 2 * r.1 + 2 + (2 * c.1 + 2) + 2 = 2 * (r.1 + c.1 + 3) := by omega
        rw [hidx]
        exact not_prime_two_mul_ge_two (by omega)
      simp [hnp]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
        M, C, e1, e2, swapTail, Equiv.trans_apply, Equiv.coe_fn_mk,
        OeisA69191.primeMatrix, hankel, moments, Matrix.of_apply]
      have hidx : 2 * r.1 + 2 + (2 * c.1 + 1) + 2 = 2 * (c.1 + r.1) + 3 + 2 * 1 := by omega
      simp only [hidx]
  have hdet_tl : TL.det = C.det := by
    simp only [TL, Matrix.det_fromBlocks_zero₁₂]
    have h1 : (1 : Matrix Unit Unit ℚ).det = 1 := by simp
    rw [h1, one_mul]
  have hdet_sub : (M.submatrix e1 e2).det ≠ 0 := by
    rw [hsub, Matrix.det_fromBlocks_zero₂₁, hdet_tl, Matrix.det_transpose]
    exact mul_ne_zero hC hC
  have hperm : M.submatrix e1 e2 = (M.submatrix e1 e1).submatrix id swapTail := by
    ext x y; rfl
  rw [hperm, Matrix.det_permute', Matrix.det_submatrix_equiv_self] at hdet_sub
  exact right_ne_zero_of_mul hdet_sub

theorem a_pos_of_det_rat_ne_zero (n : Nat)
    (hdet : (OeisA69191.primeMatrix ℚ n).det ≠ 0) :
    OeisA228552.a n > 0 := by
  have hmap : OeisA69191.primeMatrix ℚ n =
      (Int.castRingHom ℚ).mapMatrix (OeisA69191.primeMatrix ℤ n) := by
    ext i j
    simp only [OeisA69191.primeMatrix, RingHom.mapMatrix_apply, Matrix.map_apply]
    split_ifs <;> simp
  rw [hmap, ← RingHom.map_det] at hdet
  have hne : OeisA69191.a n ≠ 0 := by
    intro h0
    apply hdet
    rw [OeisA69191.a] at h0
    rw [h0, map_zero]
  rw [OeisA228552.a]
  exact Nat.sqrt_pos.mpr (Int.natAbs_pos.mpr hne)

theorem hankel_from_eight (f : ℕ → ℚ) (hbase : (hankel f 8).det ≠ 0)
    (htail : ∀ m : ℕ, 8 < m → ¬ ShortFit f m) (m : ℕ) (hm : 8 ≤ m) :
    (hankel f m).det ≠ 0 := by
  induction m, hm using Nat.le_induction with
  | base => exact hbase
  | succ p hp ih => exact extend_hankel f p ih (htail (p + 1) (by omega))

theorem main : H1 → H2 → type_of% @OeisA228552.conjecture := by
  intro h1 h2 n hn
  let m := n / 2
  have hm : 8 ≤ m := by dsimp [m]; omega
  by_cases he : n % 2 = 0
  · have hn' : 2 * m = n := by dsimp [m]; omega
    rw [← hn']
    exact a_pos_of_det_rat_ne_zero _ (parity_even m
      (hankel_from_eight (moments 0) parity_base_0 h1 m hm))
  · have hn' : 2 * m + 1 = n := by dsimp [m]; omega
    rw [← hn']
    exact a_pos_of_det_rat_ne_zero _ (parity_odd m
      (hankel_from_eight (moments 1) parity_base_1 h2 m hm))

end OMA.R_OeisA228552_conjecture_R3
