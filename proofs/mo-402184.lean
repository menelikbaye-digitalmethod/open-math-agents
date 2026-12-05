import OMAStatements.S_mo_402184
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402184.main := by
  intro A V g _ _ _ _ w H D C i L j K hsub hD hi hC hj hK hDD hii hL hjj
  dsimp only
  have square (X : g) (a : A) : (D - i X) ((D - i X) a) = -L X a := by
    simp only [LinearMap.sub_apply, map_sub, hDD, hii, hL]
    abel
  have rule (X : g) (p : ℕ) (a : A) (v : V) (ha : H p a) :
      (C - j X) (w a v) = w ((D - i X) a) v + (-1 : ℂ)^p • w a ((C - j X) v) := by
    simp only [LinearMap.sub_apply, hC p a v ha, hj X p a v ha, map_sub, smul_sub]
    abel
  refine ⟨fun α X => square X (α X), ?_, ?_, ?_, ?_⟩
  · intro α h
    funext X
    rw [square, h X, neg_zero]
    rfl
  · intro θ X
    simp only [LinearMap.sub_apply, map_sub, hjj]
    abel
  · intro p α θ hα
    funext X
    exact rule X p (α X) (θ X) (hα X)
  · intro p α θ hα
    funext X
    change (C - j X) ((C - j X) (w (α X) (θ X))) + K X (w (α X) (θ X)) =
      w (α X) ((C - j X) ((C - j X) (θ X)) + K X (θ X))
    have hb : H (p+1) ((D - i X) (α X)) :=
      hsub _ _ _ (hD _ _ (hα X)) (hi X _ _ (hα X))
    rw [rule X p _ _ (hα X), map_add, map_smul, rule X (p+1) _ _ hb,
      rule X p _ _ (hα X), square, hK, map_add, smul_add, map_neg, LinearMap.neg_apply,
      pow_succ, mul_comm ((-1 : ℂ)^p) (-1), mul_smul, neg_one_smul,
      smul_smul, ← pow_add]
    have he : (-1 : ℂ) ^ (p + p) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [he, one_smul]
    abel
