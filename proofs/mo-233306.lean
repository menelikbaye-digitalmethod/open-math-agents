import OMAStatements.S_mo_233306
import Mathlib
open OMA.S_mo_233306
theorem OMA.solution : type_of% @OMA.S_mo_233306.main := by
  intro r hr A H K _ _ _ _ _ hodd e β square hex hs x hx hz
  obtain ⟨y, rfl⟩ := (hex x).mp ((hs x).symm.trans hz)
  apply hx
  ext h
  obtain ⟨⟨v,a⟩, rfl⟩ := e.symm.surjective h
  let g := y.comp e.symm.toAddMonoidHom
  let f := red.comp g
  change f (v,a) = 0
  have ht : g (v,0) + g (v,0) = 0 := by
    have hv : (v, (0 : A)) + (v,0) = 0 := by
      apply Prod.ext
      · funext i
        change v i + v i = 0
        exact (show ∀ z : ZMod 2, z + z = 0 by decide) _
      · simp
    simpa only [map_add, map_zero] using congrArg g hv
  have h1 : f (v,0) = 0 := by
    have q : ∀ z : ZMod 4, z + z = 0 → red z = 0 := by decide
    exact q _ ht
  have ha : Fintype.card A • ((0 : Fin r → ZMod 2), a) = 0 := by
    apply Prod.ext
    · simp
    · exact card_nsmul_eq_zero
  have hh := congrArg f ha
  rw [map_nsmul, map_zero] at hh
  obtain ⟨k,hk⟩ := hodd
  have hc : Fintype.card A = 2*k + 1 := by omega
  rw [hc, add_nsmul, mul_nsmul, one_nsmul] at hh
  have hh' : f (0,a) = 0 := by
    have q : ∀ k : ℕ, ∀ z : ZMod 2, k • (2 • z) + z = 0 → z = 0 := by
      intro k z q
      have hz2 : 2 • z = 0 := by
        exact (show ∀ w : ZMod 2, 2 • w = 0 by decide) z
      rw [hz2, nsmul_zero, zero_add] at q
      exact q
    exact q k _ hh
  calc
    f (v,a) = f ((v,0) + (0,a)) := by congr 1 <;> simp
    _ = f (v,0) + f (0,a) := map_add f _ _
    _ = 0 := by rw [h1, hh', add_zero]
