import OMAStatements.S_mo_306090
import Mathlib
open OMA.S_mo_306090
private theorem full : irreducibleOn special := by
  intro W H
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have d := H Complex.I 0 (by simp [special]) v hv
  have e := W.add_mem hv (W.smul_mem (-Complex.I) d)
  have hx : (2*v.1,0) ∈ W := by
    convert e using 1 <;> ext <;> simp [act, ← mul_assoc] <;> ring
  have swap (z : V) (hz : z ∈ W) : (z.2,-z.1) ∈ W := by simpa [act] using H 0 1 (by simp [special]) z hz
  have axis : ((1:ℂ),(0:ℂ)) ∈ W := by
    by_cases hh : v.1 = 0
    · have hy : v.2 ≠ 0 := by intro hy; exact hn (Prod.ext hh hy)
      simpa [hh,hy] using W.smul_mem v.2⁻¹ (swap v hv)
    · have hh' : 2*v.1 ≠ 0 := mul_ne_zero (by norm_num) hh
      have q := W.smul_mem (2*v.1)⁻¹ hx
      change ((2*v.1)⁻¹ * (2*v.1), (2*v.1)⁻¹ * 0) ∈ W at q
      rwa [inv_mul_cancel₀ hh', mul_zero] at q
  apply top_unique
  intro z _
  simpa using W.add_mem (W.smul_mem z.1 axis) (W.smul_mem (-z.2) (swap _ axis))
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306090.main) := by
  intro h
  let W : Submodule ℂ V := LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)
  have mem (v : V) : v ∈ W ↔ v.2 = 0 := Iff.rfl
  rcases h full W (by intro a b hb v hv; apply (mem _).2; simp [act,hb.2,(mem _).1 hv]) with h0 | h1
  · have t := (mem (1,0)).2 rfl
    simp [h0] at t
  · have t : ((0:ℂ),(1:ℂ)) ∈ W := by rw [h1]; trivial
    simpa using (mem _).1 t
