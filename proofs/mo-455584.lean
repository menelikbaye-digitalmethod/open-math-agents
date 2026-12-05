import OMAStatements.S_mo_455584

open scoped BigOperators
open Matrix

namespace OMA.S_mo_455584

section Field

variable {K : Type*} [Field K]
variable {n k : ℕ}

private theorem lower_tail {L : Mat K (n+1) (n+1)} (h : unitLower L) :
    unitLower (tail L) :=
  ⟨fun i => h.1 i.succ, fun i j hij => h.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)⟩

private theorem upper_tail {U : Mat K (n+1) (n+1)} (h : upper U) :
    upper (tail U) :=
  fun i j hij => h i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)

private theorem lower_extend (col : Fin n → K) {L : Mat K n n} (h : unitLower L) :
    unitLower (lowerExtend col L) := by
  constructor
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · exact h.1 i
  · intro i j
    refine Fin.cases ?_ (fun _i => ?_) i <;>
      refine Fin.cases ?_ (fun _j => ?_) j
    · simp
    · intro _
      rfl
    · simp
    · exact fun hij => h.2 _ _ (Fin.succ_lt_succ_iff.mp hij)

private theorem upper_extend (row : Fin (n+1) → K) {U : Mat K n n} (h : upper U) :
    upper (upperExtend row U) := by
  intro i j
  refine Fin.cases ?_ (fun _i => ?_) i
  · simp
  · refine Fin.cases ?_ (fun _j => ?_) j
    · intro _
      rfl
    · exact fun hij => h _ _ (Fin.succ_lt_succ_iff.mp hij)

private theorem diag_extend (row : Fin (n+1) → K) {U : Mat K n n}
    (hd : row 0 ≠ 0) (h : ∀ i, U i i ≠ 0) :
    ∀ i, upperExtend row U i i ≠ 0 := by
  intro i
  exact Fin.cases hd h i

private theorem product_top {L U : Mat K (n+1) (n+1)} (hL : unitLower L)
    (j : Fin (n+1)) : (L * U) 0 j = U 0 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ, hL.1 0, one_mul]
  have hs : (∑ a : Fin n, L 0 a.succ * U a.succ j) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [hL.2 _ _ (Fin.succ_pos _), zero_mul]
  rw [hs, add_zero]

private theorem product_left {L U : Mat K (n+1) (n+1)} (hU : upper U)
    (i : Fin n) : (L * U) i.succ 0 = L i.succ 0 * U 0 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  have hs : (∑ a : Fin n, L i.succ a.succ * U a.succ 0) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [hU _ _ (Fin.succ_pos _), mul_zero]
  rw [hs, add_zero]

private theorem product_tail (L U : Mat K (n+1) (n+1)) (i j : Fin n) :
    (L * U) i.succ j.succ = L i.succ 0 * U 0 j.succ + (tail L * tail U) i j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, tail, of_apply]

variable (L U : Mat K (n+1) (n+1)) (P : Mat K (n+1) k) (Q : Mat K k (n+1))

private theorem top_update (hL : unitLower L) (j : Fin (n+1)) :
    (L * U + P * Q) 0 j = pivotRow U P Q j := by
  rw [Matrix.add_apply, product_top hL, pivotRow, Matrix.mul_apply]

private theorem tailP_mul (i : Fin n) (j : Fin (n+1)) :
    (tailP L P * Q) i j = (P * Q) i.succ j - L i.succ 0 * (P * Q) 0 j := by
  simp only [Matrix.mul_apply, tailP, of_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem left_update (hU : upper U) (hd : pivotRow U P Q 0 ≠ 0) (i : Fin n) :
    (L * U + P * Q) i.succ 0 =
      lowerCol L (tailP L P) Q (pivotRow U P Q 0) i * pivotRow U P Q 0 := by
  rw [Matrix.add_apply, product_left hU]
  change _ = (L i.succ 0 + (tailP L P * Q) i 0 / pivotRow U P Q 0) * pivotRow U P Q 0
  rw [add_mul, div_mul_cancel₀ _ hd, tailP_mul]
  change _ = L i.succ 0 * (U 0 0 + (P * Q) 0 0) + _
  ring

private theorem trailing_update (i j : Fin n) :
    (L * U + P * Q) i.succ j.succ =
      lowerCol L (tailP L P) Q (pivotRow U P Q 0) i * pivotRow U P Q j.succ +
      (tail L * tail U + tailP L P * tailQ (pivotRow U P Q) Q) i j := by
  let row := pivotRow U P Q
  have he :
      (tailP L P * tailQ row Q) i j = (tailP L P * Q) i j.succ -
        (tailP L P * Q) i 0 * (row j.succ / row 0) := by
    simp only [Matrix.mul_apply, tailQ, of_apply, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    ring
  change _ = (L i.succ 0 + (tailP L P * Q) i 0 / row 0) * row j.succ +
    (tail L * tail U + tailP L P * tailQ row Q) i j
  rw [Matrix.add_apply, Matrix.add_apply, product_tail, he, tailP_mul L P Q i j.succ]
  have hr : row j.succ = U 0 j.succ + (P * Q) 0 j.succ := rfl
  rw [hr]
  simp only [div_eq_mul_inv]
  ring

private theorem extend_product (hL : unitLower L) (hU : upper U)
    (hd : pivotRow U P Q 0 ≠ 0) (F G : Mat K n n)
    (hF : unitLower F) (hG : upper G)
    (hprod : F * G = tail L * tail U + tailP L P * tailQ (pivotRow U P Q) Q) :
    lowerExtend (lowerCol L (tailP L P) Q (pivotRow U P Q 0)) F *
      upperExtend (pivotRow U P Q) G = L * U + P * Q := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [product_top (lower_extend _ hF), top_update L U P Q hL]
    rfl
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [product_left (upper_extend _ hG), left_update L U P Q hU hd]
      rfl
    · rw [product_tail, trailing_update]
      have htF : tail (lowerExtend (lowerCol L (tailP L P) Q (pivotRow U P Q 0)) F) = F := rfl
      have htG : tail (upperExtend (pivotRow U P Q) G) = G := rfl
      rw [htF, htG, hprod]
      rfl

private theorem tail_valid (hL : unitLower L) (hU : upper U)
    (F G : Mat K (n+1) (n+1)) (h : valid (L * U + P * Q) (F, G)) :
    pivotRow U P Q 0 ≠ 0 ∧
      valid (tail L * tail U + tailP L P * tailQ (pivotRow U P Q) Q) (tail F, tail G) := by
  obtain ⟨hF, hG, hdiag, hprod⟩ := h
  change unitLower F at hF
  change upper G at hG
  change ∀ i, G i i ≠ 0 at hdiag
  change F * G = L * U + P * Q at hprod
  have hr (j : Fin (n+1)) : G 0 j = pivotRow U P Q j := by
    rw [← product_top (U := G) hF, hprod, top_update L U P Q hL]
  have hd : pivotRow U P Q 0 ≠ 0 := hr 0 ▸ hdiag 0
  refine ⟨hd, lower_tail hF, upper_tail hG, fun i => hdiag i.succ, ?_⟩
  have hcol (i : Fin n) : F i.succ 0 = lowerCol L (tailP L P) Q (pivotRow U P Q 0) i := by
    apply mul_right_cancel₀ hd
    calc
      _ = F i.succ 0 * G 0 0 := by rw [hr]
      _ = (F * G) i.succ 0 := (product_left hG i).symm
      _ = _ := by rw [hprod, left_update L U P Q hU hd]
  ext i j
  have e := congrArg (fun M : Mat K (n+1) (n+1) => M i.succ j.succ) hprod
  simp only [product_tail F G, trailing_update L U P Q i j, hr, hcol] at e
  exact add_left_cancel e

end Field

section Algorithm

variable {K : Type*} [Field K] [DecidableEq K]

private theorem update_correct (k : ℕ) : ∀ n (L U : Mat K n n) (P : Mat K n k) (Q : Mat K k n),
    unitLower L → upper U →
    (∀ pair, update k n L U P Q = some pair → valid (L * U + P * Q) pair) ∧
    ((∃ pair, valid (L * U + P * Q) pair) ↔
      (∃ pair, update k n L U P Q = some pair)) := by
  intro n
  induction n with
  | zero =>
    intro L U P Q _ _
    have hv (pair : Mat K 0 0 × Mat K 0 0) : valid (L * U + P * Q) pair :=
      ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, Matrix.ext fun i => Fin.elim0 i⟩
    exact ⟨fun pair _ => hv pair, ⟨fun _ => ⟨(0,0), rfl⟩, fun ⟨p,_⟩ => ⟨p,hv p⟩⟩⟩
  | succ n ih =>
    intro L U P Q hL hU
    let row := pivotRow U P Q
    let P' := tailP L P
    let Q' := tailQ row Q
    let col := lowerCol L P' Q (row 0)
    have hrec := ih (tail L) (tail U) P' Q' (lower_tail hL) (upper_tail hU)
    have sound (pair) (hp : update k (n + 1) L U P Q = some pair) :
        valid (L * U + P * Q) pair := by
      by_cases hd : row 0 = 0
      · simp [update, row, hd] at hp
      · change (if row 0 = 0 then none else (update k n (tail L) (tail U) P' Q').map
            (fun p => (lowerExtend col p.1, upperExtend row p.2))) = some pair at hp
        rw [if_neg hd] at hp
        cases hE : update k n (tail L) (tail U) P' Q' with
        | none => simp [hE] at hp
        | some sub =>
          obtain ⟨F, G⟩ := sub
          simp only [hE, Option.map_some, Option.some.injEq] at hp
          subst pair
          obtain ⟨hF, hG, hD, hproduct⟩ := hrec.1 (F,G) hE
          exact ⟨lower_extend col hF, upper_extend row hG, diag_extend row hd hD,
            extend_product L U P Q hL hU hd F G hF hG hproduct⟩
    refine ⟨sound, ?_⟩
    constructor
    · rintro ⟨⟨F,G⟩, hv⟩
      obtain ⟨hd, ht⟩ := tail_valid L U P Q hL hU F G hv
      obtain ⟨sub, hs⟩ := hrec.2.mp ⟨(tail F,tail G), ht⟩
      refine ⟨(lowerExtend col sub.1, upperExtend row sub.2), ?_⟩
      change (if row 0 = 0 then none else (update k n (tail L) (tail U) P' Q').map
          (fun p => (lowerExtend col p.1, upperExtend row p.2))) = _
      rw [if_neg hd, hs]
      rfl
    · rintro ⟨pair, hp⟩
      exact ⟨pair, sound pair hp⟩

end Algorithm

private theorem arithmetic_bound (n k : ℕ) : arithmetic k n ≤ (8 * k + 4) * n ^ 2 := by
  induction n with
  | zero => simp [arithmetic]
  | succ n ih =>
    have h : (2 * k + 1) * (n + 1) + (6 * k + 3) * n ≤ (8 * k + 4) * (n + 1) := by
      nlinarith
    have hs : n ^ 2 + (n + 1) ≤ (n + 1) ^ 2 := by nlinarith
    rw [arithmetic, add_assoc]
    exact (Nat.add_le_add ih h).trans (by rw [← Nat.mul_add]; gcongr)

end OMA.S_mo_455584

open OMA.S_mo_455584
private theorem OMA.S_mo_455584.counterexampleLU :
    ∃ (L U : Mat ℚ 2 2) (P : Mat ℚ 2 1) (Q : Mat ℚ 1 2),
      unitLower L ∧ upper U ∧ (∀ i, U i i ≠ 0) ∧ IsUnit (L * U + P * Q) ∧
      ¬ ∃ (L' U' : Mat ℚ 2 2), unitLower L' ∧ upper U' ∧ L' * U' = L * U + P * Q := by
  let L : Mat ℚ 2 2 := 1
  let U : Mat ℚ 2 2 := 1
  let P : Mat ℚ 2 1 := !![-1; 1]
  let Q : Mat ℚ 1 2 := !![1, 1]
  refine ⟨L, U, P, Q, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i
      simp [L]
    · intro i j h
      simp [L, Matrix.one_apply_ne h.ne]
  · intro i j h
    simp [U, Matrix.one_apply_ne h.ne']
  · intro i
    simp [U]
  · rw [Matrix.isUnit_iff_isUnit_det]
    apply isUnit_iff_ne_zero.mpr
    norm_num [L, U, P, Q, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_succ]
  · rintro ⟨F, G, hF, hG, hp⟩
    have h0 := congrArg (fun M : Mat ℚ 2 2 => M 0 0) hp
    rw [product_top hF] at h0
    have hu : G 0 0 = 0 := by
      convert h0 using 1
      norm_num [L, U, P, Q, Matrix.mul_apply, Fin.sum_univ_succ]
    have h1 := congrArg (fun M : Mat ℚ 2 2 => M 1 0) hp
    change (F * G) (Fin.succ 0) 0 = _ at h1
    rw [product_left hG, hu, mul_zero] at h1
    norm_num [L, U, P, Q, Matrix.mul_apply, Fin.sum_univ_succ] at h1


theorem OMA.solution : type_of% @OMA.S_mo_455584.main := by
  exact ⟨fun _ _ _ n k => update_correct k n, arithmetic_bound, counterexampleLU⟩
