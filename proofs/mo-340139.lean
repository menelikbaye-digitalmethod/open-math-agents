import OMAStatements.S_mo_340139
import Mathlib

namespace MO340139
open OMA.S_mo_340139

/-- an order-6 matrix in `SL₂(ℤ)` with `A - 1` invertible -/
def A : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 1, 0]

lemma A_pow_six : A ^ 6 = 1 := by
  simp only [A, pow_succ, pow_zero, Matrix.one_fin_two, Matrix.mul_fin_two]
  norm_num

lemma A_pow_mod (m : ℕ) : A ^ (m % 6) = A ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m 6, pow_add, pow_mul, A_pow_six, one_pow, mul_one]

abbrev G := Multiplicative (ZMod 6)
abbrev L := Fin 2 → ℤ

instance act : DistribMulAction G L where
  smul g v := (A ^ (Multiplicative.toAdd g).val).mulVec v
  one_smul v := by
    show (A ^ (Multiplicative.toAdd (1 : G)).val).mulVec v = v
    simp
  mul_smul g h v := by
    show (A ^ (Multiplicative.toAdd (g * h)).val).mulVec v =
      (A ^ (Multiplicative.toAdd g).val).mulVec ((A ^ (Multiplicative.toAdd h).val).mulVec v)
    rw [Matrix.mulVec_mulVec, toAdd_mul, ZMod.val_add, A_pow_mod, pow_add]
  smul_zero g := Matrix.mulVec_zero _
  smul_add g v w := Matrix.mulVec_add _ v w

lemma smul_def (g : G) (v : L) : g • v = (A ^ (Multiplicative.toAdd g).val).mulVec v := rfl

theorem solution : type_of% @OMA.S_mo_340139.main := by
  refine ⟨G, inferInstance, inferInstance, L, inferInstance, act, inferInstance, inferInstance,
    inferInstance, ?_⟩
  rw [eq_top_iff]
  intro v _
  apply AddSubgroup.subset_closure
  refine ⟨Multiplicative.ofAdd 1, ![-v 0 + v 1, -v 0], ?_⟩
  rw [smul_def]
  have h1 : (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 6))).val = 1 := rfl
  rw [h1, pow_one]
  ext i
  fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

end MO340139

theorem OMA.solution : type_of% @OMA.S_mo_340139.main := MO340139.solution
