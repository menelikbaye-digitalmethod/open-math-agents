import OMAStatements.S_mo_495981
import Mathlib

namespace OMA.W204

instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

def W : Type := Fin 5 → ZMod 5

instance : AddCommGroup W := inferInstanceAs (AddCommGroup (Fin 5 → ZMod 5))
instance : Module (ZMod 5) W := inferInstanceAs (Module (ZMod 5) (Fin 5 → ZMod 5))

def br (x y : Fin 5 → ZMod 5) : Fin 5 → ZMod 5 :=
  ![x 0 * y 1 - x 1 * y 0,
    2 * (x 0 * y 2 - x 2 * y 0),
    3 * (x 0 * y 3 - x 3 * y 0) + (x 1 * y 2 - x 2 * y 1),
    4 * (x 0 * y 4 - x 4 * y 0) + 2 * (x 1 * y 3 - x 3 * y 1),
    3 * (x 1 * y 4 - x 4 * y 1) + (x 2 * y 3 - x 3 * y 2)]

@[simp] lemma wadd (x y : W) (i : Fin 5) : (x + y) i = x i + y i := rfl
@[simp] lemma wsmul (t : ZMod 5) (x : W) (i : Fin 5) : (t • x) i = t * x i := rfl
@[simp] lemma wzero (i : Fin 5) : (0 : W) i = 0 := rfl

instance : Bracket W W := ⟨fun x y => br x y⟩

lemma br_apply (x y : W) : (⁅x, y⁆ : W) = br x y := rfl

instance : LieRing W where
  add_lie x y z := by
    show br (x + y) z = br x z + br y z
    funext i; fin_cases i <;> simp [br] <;> ring
  lie_add x y z := by
    show br x (y + z) = br x y + br x z
    funext i; fin_cases i <;> simp [br] <;> ring
  lie_self x := by
    show br x x = 0
    funext i; fin_cases i <;> simp [br, mul_comm]
  leibniz_lie x y z := by
    show br x (br y z) = br (br x y) z + br y (br x z)
    funext i; fin_cases i <;> simp [br] <;> rw [← sub_eq_zero] <;> ring_nf <;> reduce_mod_char

instance : LieAlgebra (ZMod 5) W where
  lie_smul t x y := by
    show br x (t • y) = t • br x y
    funext i; fin_cases i <;> simp [br] <;> ring

instance : FiniteDimensional (ZMod 5) W :=
  inferInstanceAs (FiniteDimensional (ZMod 5) (Fin 5 → ZMod 5))

noncomputable def bW : Module.Basis (Fin 5) (ZMod 5) W := Pi.basisFun (ZMod 5) (Fin 5)

lemma trW (f : W →ₗ[ZMod 5] W) :
    LinearMap.trace (ZMod 5) W f = ∑ i : Fin 5, f (Pi.single i 1) i := by
  rw [LinearMap.trace_eq_matrix_trace (ZMod 5) bW]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (bW i : W) = Pi.single i 1 := Pi.basisFun_apply (ZMod 5) (Fin 5) i
  rw [h1]
  exact Pi.basisFun_repr (ZMod 5) (Fin 5) _ i

lemma kill : killingForm (ZMod 5) W = 0 := by
  ext x y
  rw [_root_.killingForm_apply_apply, trW]
  show ∑ i : Fin 5, br x (br y (Pi.single i 1)) i = 0
  simp only [Fin.sum_univ_five]
  simp [br, Pi.single_apply]
  rw [← sub_eq_zero]
  ring_nf
  reduce_mod_char

def E (i : Fin 5) : W := Pi.single i 1

lemma perfect (z : W) :
    z ∈ ⁅(⊤ : LieIdeal (ZMod 5) W), (⊤ : LieIdeal (ZMod 5) W)⁆ := by
  have hz : z = ⁅(show W from ![0, 1, 0, 0, 0]), (show W from ![-z 0, 0, z 2, 3 * z 3, 2 * z 4])⁆
      + ⁅(show W from ![3 * z 1, 0, 0, 0, 0]), (show W from ![0, 0, 1, 0, 0])⁆ := by
    funext i
    show z i = br _ _ i + br _ _ i
    fin_cases i <;> simp [br] <;> ring_nf <;> reduce_mod_char
  rw [hz]
  exact add_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))
    (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))

lemma dtop (k : ℕ) : LieAlgebra.derivedSeries (ZMod 5) W k = ⊤ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      ← LieAlgebra.derivedSeries_def, ih, eq_top_iff]
    intro z _
    exact perfect z

lemma notSolv : ¬ LieAlgebra.IsSolvable W := by
  intro hs
  obtain ⟨k, hk⟩ := (LieAlgebra.isSolvable_iff (ZMod 5) W).mp hs
  rw [dtop] at hk
  have h1 : E 0 ∈ (⊤ : LieIdeal (ZMod 5) W) := LieSubmodule.mem_top _
  rw [hk, LieSubmodule.mem_bot] at h1
  have h2 := congrFun h1 0
  simp [E] at h2

end OMA.W204

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495981.main) := by
  intro H
  have h5 : ringChar (ZMod 5) = 5 := ZMod.ringChar_zmod_n 5
  exact OMA.W204.notSolv (H (ZMod 5) (by rw [h5]; norm_num) (by rw [h5]; norm_num)
    (by rw [h5]; norm_num) OMA.W204.W OMA.W204.kill)

