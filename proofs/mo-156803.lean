import OMAStatements.S_mo_156803
import Mathlib
open OMA.S_mo_156803
theorem OMA.solution : type_of% @OMA.S_mo_156803.main := by
  have h : IsUnit (5:R) := by
    by_contra hn
    have hm : (5:R) ∈ IsLocalRing.maximalIdeal R := hn
    rw [← PadicInt.ker_toZMod] at hm
    change PadicInt.toZMod (5:R) = 0 at hm
    rw [map_ofNat] at hm
    exact (by decide : (5:ZMod 2) ≠ 0) hm
  refine ⟨h.unit, 1, ?_, ?_⟩
  · funext x
    have hm : PadicInt.toZModPow (p:=2) 2 (5:R) = 1 := by rw [map_ofNat]; decide
    simp [discr, hm]
  · rintro ⟨e, he⟩
    have hh := he 1
    have hz : (2:R) ≠ 0 := by norm_num
    have hs : (5:R) = (e 1)^2 := by
      apply mul_left_cancel₀ hz
      simpa [h.unit_spec] using hh
    have ht := congrArg (PadicInt.toZModPow (p:=2) 3) hs
    simp only [map_ofNat,map_pow] at ht
    have hn : ∀ t : ZMod 8, (5:ZMod 8) ≠ t^2 := by decide
    exact hn _ ht
