import OMAStatements.S_mo_444875
import Mathlib

/-! Proof. Write `v = W (bit ∘ z)` and `y_i = bit (y i) = ±1`. For each `z` the best feasible
choice is `S i = (0 < y_i v_i)`, `T i = (0 ≤ y_i v_i)`, and coordinatewise
`[0 < y_i v_i] + 3 [0 ≤ y_i v_i] = 4 - (sign0 v_i - y_i)^2` (check the six sign cases). Hence the
best feasible score for `z` is `4 n - loss z`, and every feasible `(U, V)` for `z` scores at most
that. So `x` minimizes the loss iff its best pair maximizes the feasible score. -/

open OMA.S_mo_444875 in
theorem OMA.solution : type_of% @OMA.S_mo_444875.main := by
  intro n W y x
  let bS : (Fin n → Bool) → Fin n → Bool :=
    fun z i => decide (0 < bit (y i) * W.mulVec (bit ∘ z) i)
  let bT : (Fin n → Bool) → Fin n → Bool :=
    fun z i => decide (0 ≤ bit (y i) * W.mulVec (bit ∘ z) i)
  have hfeas : ∀ z, feasible W y z (bS z) (bT z) := fun z i =>
    ⟨fun h => of_decide_eq_true h, fun h => of_decide_eq_true h⟩
  have hpt : ∀ (b : Bool) (v : ℝ),
      ((if decide (0 < bit b * v) = true then (1 : ℝ) else 0) +
        (if decide (0 ≤ bit b * v) = true then 3 else 0)) = 4 - (sign0 v - bit b) ^ 2 := by
    intro b v
    cases b <;> simp only [bit, sign0, Bool.false_eq_true, if_true, if_false, decide_eq_true_eq] <;>
      split_ifs <;> first | (exfalso; linarith) | norm_num
  have hscore : ∀ z, score (bS z) (bT z) = 4 * n - loss W y z := by
    intro z
    unfold score loss
    have h4 : (4 : ℝ) * n = ∑ _i : Fin n, (4 : ℝ) := by simp [mul_comm]
    rw [h4, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact hpt _ _
  have hbound : ∀ z U V, feasible W y z U V → score U V ≤ score (bS z) (bT z) := by
    intro z U V hf
    unfold score
    apply Finset.sum_le_sum
    intro i _
    have e1 : (if U i = true then (1 : ℝ) else 0) ≤ (if bS z i = true then 1 else 0) := by
      by_cases hU : U i = true
      · rw [if_pos hU, if_pos (decide_eq_true ((hf i).1 hU))]
      · rw [if_neg hU]; split_ifs <;> norm_num
    have e2 : (if V i = true then (3 : ℝ) else 0) ≤ (if bT z i = true then 3 else 0) := by
      by_cases hV : V i = true
      · rw [if_pos hV, if_pos (decide_eq_true ((hf i).2 hV))]
      · rw [if_neg hV]; split_ifs <;> norm_num
    linarith
  constructor
  · intro hmin
    refine ⟨bS x, bT x, hfeas x, fun z U V hf => ?_⟩
    have h1 := hbound z U V hf
    rw [hscore] at h1
    rw [hscore]
    linarith [hmin z]
  · rintro ⟨S, T, hf, hmax⟩ z
    have h1 := hmax z (bS z) (bT z) (hfeas z)
    have h2 := hbound x S T hf
    rw [hscore] at h1 h2
    linarith
