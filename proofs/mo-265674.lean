import OMAStatements.S_mo_265674
import Mathlib

/-!
Proof of mo-265674: an equality constraint `C x + D y = γ` is the pair of inequalities
`C x + D y ≤ γ` and `-C x - D y ≤ -γ`, so stacking `A; C; -C`, `B; D; -D` and `b; γ; -γ`
describes the same feasible set with inequalities only.
-/

open OMA.S_mo_265674 in
theorem OMA.solution : type_of% @OMA.S_mo_265674.main := by
  intro n m p q A B b C D γ
  refine ⟨Matrix.of (Fin.append (Fin.append (fun r => A r) (fun r => C r)) (fun r => -C r)),
    Matrix.of (Fin.append (Fin.append (fun r => B r) (fun r => D r)) (fun r => -D r)),
    Fin.append (Fin.append b γ) (-γ), ?_⟩
  have hneg : ∀ {k : ℕ} (u : Fin k → ℝ) (v : Fin k → ℝ), (fun j => -u j) ⬝ᵥ v = -(u ⬝ᵥ v) :=
    fun u v => by simp [dotProduct, Finset.sum_neg_distrib]
  ext z
  simp only [feas, Set.mem_setOf_eq, Pi.le_def, Fin.forall_fin_add, Pi.add_apply,
    Matrix.mulVec, Matrix.of_apply, Fin.append_left, Fin.append_right, Pi.neg_apply, neg_dotProduct]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun i => ?_⟩, fun i => ?_⟩
    · have := congrFun h2 i; simp only [Pi.add_apply, Matrix.mulVec] at this; linarith
    · have := congrFun h2 i; simp only [Pi.add_apply, Matrix.mulVec] at this
      rw [hneg, hneg]; linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, funext fun i => ?_⟩
    have a := h2 i
    have c := h3 i
    rw [hneg, hneg] at c
    simp only [Pi.add_apply, Matrix.mulVec]
    linarith
