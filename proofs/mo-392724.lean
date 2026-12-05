import OMAStatements.S_mo_392724
import Mathlib
open OMA.S_mo_392724
private noncomputable def eqv {V E : Type} (s t : E → V) :
    LinearMap.ker (cob s t) ≃ₗ[ℚ] (Components s t → ℚ) where
  toFun f := Quot.lift f.val (by
    rintro x y ⟨e,rfl,rfl⟩
    have h := congrFun (LinearMap.mem_ker.mp f.property) e
    exact (sub_eq_zero.mp h).symm)
  invFun f := ⟨fun v => f (Quot.mk _ v), by
    apply LinearMap.mem_ker.mpr
    ext e
    exact sub_eq_zero.mpr (congrArg f (Quot.sound ⟨e,rfl,rfl⟩)).symm⟩
  left_inv _ := rfl
  right_inv f := by ext q; induction q using Quot.ind; rfl
  map_add' f g := by ext q; induction q using Quot.ind; rfl
  map_smul' r f := by ext q; induction q using Quot.ind; rfl
private theorem mulS (x y : ℚ) : shear x * shear y = shear (x+y) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shear, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
theorem OMA.solution : type_of% @OMA.S_mo_392724.main := by
  intro V E _ _ s t
  classical
  constructor
  · intro a b
    rw [eq_comm, Submodule.Quotient.eq]
    constructor
    · rintro ⟨g,h⟩
      refine ⟨g,?_⟩
      ext e
      have k := h e
      rw [mulS,mulS] at k
      have l := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ => m 0 1) k
      change g (t e) + a e = b e + g (s e) at l
      change g (t e) - g (s e) = b e - a e
      linarith
    · rintro ⟨g,h⟩
      refine ⟨g,fun e => ?_⟩
      rw [mulS,mulS]
      congr 1
      have k := congrFun h e
      change g (t e) - g (s e) = b e - a e at k
      linarith
  · letI := Fintype.ofFinite (Components s t)
    have h := (eqv s t).finrank_eq
    have a := LinearMap.finrank_range_add_finrank_ker (cob s t)
    have b := Submodule.finrank_quotient_add_finrank (LinearMap.range (cob s t))
    rw [Nat.card_eq_fintype_card]
    simp only [Module.finrank_pi] at h a b
    unfold HOne
    omega
