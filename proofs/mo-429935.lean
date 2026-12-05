import OMAStatements.S_mo_429935
import Mathlib
open OMA.S_mo_429935

theorem OMA.solution : type_of% @OMA.S_mo_429935.main := by
  constructor
  · intro u
    constructor
    · intro h
      have A := h (1,0,0)
      have B := h (0,0,1)
      have C := h (0,1,0)
      simp [form,delta,alpha] at A B C
      exact Prod.ext (by linear_combination A / 2) (Prod.ext B C)
    · rintro rfl v
      simp [form,delta,alpha]
      ring
  constructor
  · intro u
    constructor
    · intro h
      have A := h (1,0,0)
      have B := h (0,0,1)
      have C := h (0,1,0)
      simp [form,alpha] at A B C
      exact Prod.ext A (Prod.ext B C)
    · rintro rfl v
      simp [form,alpha]
  constructor
  · intro k w hk
    have e : ((-1,1,0) : Cartan) = (0,1,0) - (1,0,0) := by norm_num
    rw [e,map_sub,hk]
    refine ⟨rfl, ?_⟩
    constructor
    · rintro ⟨⟨n,hn⟩,⟨j,hj⟩⟩
      rw [hj] at hn
      have hh : (k : ℂ) = n + j := by linear_combination hn
      have hn' : k = n + j := by exact_mod_cast hh
      exact ⟨⟨j,by omega⟩,hj⟩
    · rintro ⟨j,hj⟩
      rw [hj]
      exact ⟨⟨k-j.val, (Nat.cast_sub (by omega : j.val ≤ k)).symm⟩,⟨j.val,rfl⟩⟩
  · intro k j q
    let w : Cartan →ₗ[ℂ] ℂ :=
      { toFun := fun v => j.val*v.1 + k*v.2.1 + q*v.2.2
        map_add' := by intro x y; simp; ring
        map_smul' := by intro a x; simp; ring }
    exact ⟨w, by simp [w]⟩
