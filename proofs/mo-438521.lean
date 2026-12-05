import OMAStatements.S_mo_438521
import Mathlib

open OMA.S_mo_438521
open Algebra.GrothendieckAddGroup

private lemma lift_on {M G : Type} [AddCommMonoid M] [AddCommGroup G]
    (f : M →+ G) (m : M) : lift f (of m) = f m :=
  DFunLike.congr_fun (lift.symm_apply_apply f) m

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_438521.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _
    let ρ : R → Matrix (Fin 2) (Fin 2) R := fun t => !![1, t; 0, 1]
    refine ⟨ρ, ?_, ?_, ?_, ?_⟩
    · intro s t h
      have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) h
      simpa [ρ] using hh
    · intro s t
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ρ, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    · intro t
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ρ, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    · intro M
      constructor
      · rintro ⟨t, ht, rfl⟩
        simpa [ρ] using ht
      · rintro ⟨h00, h10, h11, ht⟩
        refine ⟨M 0 1, ht, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [ρ, h00, h10, h11]
  · intro E
    refine ⟨E.dim 0, ⟨E.tr 0, E.cocycle 0⟩, ?_⟩
    rintro n ⟨b, -⟩
    simpa [V] using (b 0).finrank_eq
  · let d₀ : (k → ℕ) →+ ℤ :=
      { toFun := fun f => f 0, map_zero' := rfl, map_add' := by intros; simp }
    let d₁ : (k → ℕ) →+ ℤ :=
      { toFun := fun f => f 1, map_zero' := rfl, map_add' := by intros; simp }
    have he : (lift d₀).comp restriction = (lift d₁).comp restriction := by
      apply lift.symm.injective
      apply AddMonoidHom.ext
      intro n
      change lift d₀ (lift _ (of n)) = lift d₁ (lift _ (of n))
      simp only [lift_on, AddMonoidHom.comp_apply]
      rfl
    intro hs
    let e : k → ℕ := fun i => if i = 0 then 1 else 0
    obtain ⟨a, ha⟩ := hs (of e)
    have hh := DFunLike.congr_fun he a
    change lift d₀ (restriction a) = lift d₁ (restriction a) at hh
    rw [ha, lift_on, lift_on] at hh
    simpa [d₀, d₁, e, show (1 : k) ≠ 0 by decide] using hh
