import OMAStatements.S_mo_202628
import Mathlib
open OMA.S_mo_202628
namespace OMA.S_mo_202628
variable {H K L : Type} [Group H] [Group K] [Group L]
private theorem comp_res (f : K →* H) (g : L →* K) (x : B H) : res g (res f x) = res (f.comp g) x := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp only [map_zero]
  | of a => rfl
  | neg a h => simp only [map_neg,h]
  | add x y hx hy => simp only [map_add,hx,hy]
private theorem id_res (x : B H) : res (MonoidHom.id H) x = x := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp only [map_zero]
  | of a => rfl
  | neg a h => simp only [map_neg,h]
  | add x y hx hy => simp only [map_add,hx,hy]
variable (G : Type) [Group G]
private def drop (n : ℕ) : P G (n+1) →* P G n where
  toFun x i := x i.succ
  map_one' := rfl
  map_mul' _ _ := rfl
private theorem first (n : ℕ) (x : B (P G n)) : res (ins G (0 : Fin (n+2))) (res (drop G n) x) = x := by
  rw [comp_res]
  have he : (drop G n).comp (ins G 0) = MonoidHom.id _ := by
    apply MonoidHom.ext
    intro a
    funext j
    change (Fin.insertNth (α := fun _ => G) 0 1 a) j.succ = a j
    rw [Fin.insertNth_zero', Fin.cons_succ]
  rw [he, id_res]
private theorem shift (n : ℕ) (i : Fin (n+1)) (x : B (P G (n+1))) : res (ins G i.succ.castSucc) (res (drop G (n+1)) x) = res (drop G n) (res (ins G i.castSucc) x) := by
  rw [comp_res, comp_res]
  have he : (drop G (n+1)).comp (ins G i.succ.castSucc) = (ins G i.castSucc).comp (drop G n) := by
    apply MonoidHom.ext
    intro a
    funext j
    change (Fin.insertNth (α := fun _ => G) i.castSucc.succ 1 a) j.succ = (Fin.insertNth (α := fun _ => G) i.castSucc 1 (Fin.tail a)) j
    nth_rw 1 [← Fin.cons_self_tail a]
    rw [Fin.insertNth_succ_cons, Fin.cons_succ]
  rw [he]
end OMA.S_mo_202628

theorem OMA.solution : type_of% @OMA.S_mo_202628.main := by
  intro G _ _
  constructor
  · intro x
    refine ⟨res (drop G 0) x, ?_⟩
    simpa [d] using first G 0 x
  · intro n x hx
    refine ⟨res (drop G (n+1)) x, ?_⟩
    unfold d
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.castSucc_zero, first, Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul, shift, Finset.sum_neg_distrib]
    have h := congrArg (res (drop G n)) hx
    simp only [d, map_sum, map_zsmul, map_zero] at h
    rw [h, neg_zero, add_zero]
