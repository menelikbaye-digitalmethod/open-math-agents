import OMAStatements.S_mo_368947
import Mathlib
open LinearMap Module OMA.S_mo_368947
theorem OMA.solution : type_of% @OMA.S_mo_368947.main := by
  intro m n Z A B T S H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d₃ d₂ d₁ inj ex comp emb hz ha hb ht
  dsimp only
  let f := (fst ℂ T S).comp d₂
  have hk : ker f = ker d₂ := by
    ext x
    change (d₂ x).1 = 0 ↔ d₂ x = 0
    constructor
    · intro h
      have hcomp := DFunLike.congr_fun comp x
      change d₁ (d₂ x) = 0 at hcomp
      have he : d₂ x = (0,(d₂ x).2) := Prod.ext h rfl
      rw [he] at hcomp
      have e : (d₂ x).2 = 0 := emb (hcomp.trans d₁.map_zero.symm)
      exact Prod.ext h e
    · intro h; rw [h]; rfl
  have hkdim : finrank ℂ (ker f) = part m n 2 1 := by
    rw [hk, ← ex, ← (LinearEquiv.ofInjective d₃ inj).finrank_eq, hz]
  have hsum := f.finrank_range_add_finrank_ker
  rw [hkdim, Module.finrank_prod, ha,hb] at hsum
  have hc := Submodule.finrank_quotient_add_finrank (range f)
  rw [ht] at hc
  exact ⟨hkdim, by change finrank ℂ (range f) = _; omega, by change finrank ℂ (T ⧸ range f) = _; omega⟩
