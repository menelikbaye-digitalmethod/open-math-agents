import OMAStatements.S_mo_273402
import Mathlib
open OMA.S_mo_273402
theorem OMA.solution : type_of% @OMA.S_mo_273402.main := by
  constructor
  · intro n F q hF hs
    let D := fderiv ℝ F (q,0)
    have hd : HasFDerivAt (fun u : V n => F (u,0)) (D.comp (ContinuousLinearMap.inl ℝ (V n) (V n))) q := hF.hasFDerivAt.comp q (ContinuousLinearMap.inl ℝ (V n) (V n)).hasFDerivAt
    rw [hd.fderiv]
    constructor
    · intro h y
      obtain ⟨x,hx⟩ := hs y
      have hm : x ∈ LinearMap.range (LinearMap.inl ℝ (V n) (V n)) ⊔ LinearMap.ker D.toLinearMap := by rw [show LinearMap.range (LinearMap.inl ℝ (V n) (V n)) ⊔ LinearMap.ker D.toLinearMap = ⊤ from h]; trivial
      obtain ⟨a,⟨u,rfl⟩,b,hb,hab⟩ := Submodule.mem_sup.mp hm
      refine ⟨u, ?_⟩
      change D _ = y
      change D b = 0 at hb
      change D x = y at hx
      rw [← hab, map_add, hb, add_zero] at hx
      exact hx
    · intro h
      apply top_unique
      intro x _
      obtain ⟨u,hu⟩ := h (D x)
      apply Submodule.mem_sup.mpr
      refine ⟨(u,0), ⟨u,rfl⟩, x-(u,0), ?_, by abel⟩
      change D (x-(u,0)) = 0
      rw [map_sub, sub_eq_zero]
      exact hu.symm
  · refine ⟨Prod.snd, contDiff_snd, ?_, ?_, ?_⟩
    · intro x y
      exact ⟨(0,y), by change fderiv ℝ Prod.snd x (0,y) = y; rw [fderiv_snd]; rfl⟩
    · ext x
      constructor
      · intro hx
        exact ⟨x.1, Prod.ext rfl (show 0 = x.2 from Eq.symm hx)⟩
      · rintro ⟨q,rfl⟩
        rfl
    · intro q h
      obtain ⟨a,ha⟩ := h 1
      change deriv (fun _ : ℝ => (0:ℝ)) q * a = 1 at ha
      simpa using ha
