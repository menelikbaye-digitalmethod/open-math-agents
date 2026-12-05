import OMAStatements.S_mo_402016
import Mathlib

namespace OMA.S_mo_402016
private theorem blockDot {n k} (a : Fin (n+1)) (v : Fin k → ℝ) (c : Col n k → ℝ) : dotProduct (block a v) c = ∑ j, c (a,j) * v j := by
  simp [dotProduct, Fintype.sum_prod_type, block, Finset.sum_ite_irrel, mul_comm]

private theorem jet {n k} (f : Fin (n+1) → Fin k → ℝ → ℝ) (c : Col n k → ℝ) (a : Fin (n+1)) (d : ℕ) (s : Set ℝ) (z : ℝ) (hz : z ∈ s) (hs : UniqueDiffOn ℝ s) (hf : ∀ j, ContDiffWithinAt ℝ d (f a j) s z) : iteratedDerivWithin d (piece f c a) s z = ∑ j, c (a,j) * iteratedDerivWithin d (f a j) s z := by
  unfold piece
  rw [iteratedDerivWithin_sum hz hs (fun j _ => contDiffWithinAt_const.mul (hf j))]
  exact Finset.sum_congr rfl (fun j _ => iteratedDerivWithin_const_mul hz hs _ (hf j))
end OMA.S_mo_402016

open OMA.S_mo_402016 in
theorem OMA.solution : type_of% @OMA.S_mo_402016.main := by
  intro n k hk x y hx f r hf c
  have hval (i : Fin (n+1)) (b : Bool) : (matrix x f r).mulVec c (.inl (i,b)) = piece f c i (x (endpoint i b)) := by
    simp [Matrix.mulVec, matrix, blockDot, piece, Finset.sum_apply]
  have hder (i : Fin n) (d : Fin (r i+1)) : (matrix x f r).mulVec c (.inr ⟨i,d⟩) = iteratedDerivWithin d.val (piece f c i.castSucc) (seg x i.castSucc) (x i.succ.castSucc) - iteratedDerivWithin d.val (piece f c i.succ) (seg x i.succ) (x i.succ.castSucc) := by
    have hl (a : Fin (n+1)) : x a.castSucc < x a.succ := hx Fin.castSucc_lt_succ
    have hL : x i.succ.castSucc ∈ seg x i.castSucc := ⟨(hl i.castSucc).le, le_rfl⟩
    have hR : x i.succ.castSucc ∈ seg x i.succ := ⟨le_rfl, (hl i.succ).le⟩
    let v (a : Fin (n+1)) (j : Fin k) := iteratedDerivWithin d.val (f a j) (seg x a) (x i.succ.castSucc)
    change dotProduct (block i.castSucc (v i.castSucc) - block i.succ (v i.succ)) c = _
    rw [sub_dotProduct, blockDot, blockDot, jet f c _ _ _ _ hL (uniqueDiffOn_Icc (hl _)) (hf i d _ (Or.inl rfl)), jet f c _ _ _ _ hR (uniqueDiffOn_Icc (hl _)) (hf i d _ (Or.inr rfl))]
  constructor
  · intro h
    constructor
    · intro i b
      exact (hval i b).symm.trans (congrFun h (.inl (i,b)))
    · intro i d
      apply sub_eq_zero.mp
      exact (hder i d).symm.trans (congrFun h (.inr ⟨i,d⟩))
  · rintro ⟨hv,hd⟩
    funext q
    rcases q with ⟨i,b⟩ | ⟨i,d⟩
    · exact (hval i b).trans (hv i b)
    · rw [hder, hd, sub_self]
      rfl
