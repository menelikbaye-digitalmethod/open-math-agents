import OMAStatements.S_mo_497796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_497796.main := by
  intro K P M W H BC U V
  intro _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _
  intro conjDim q hq D L boundary i π pure liftable
  let f := L.range.mkQ.comp D
  have hf : q.ker ≤ f.ker := by
    intro p hp
    exact (Submodule.Quotient.mk_eq_zero _).mpr (boundary hp)
  let δ := (q.ker.liftQ f hf).comp (q.quotKerEquivOfSurjective hq).symm.toLinearMap
  have hδ (p : P) : δ (q p) = L.range.mkQ (D p) := by simp [δ, f]
  have hk : δ.ker = π.range := by
    ext y
    rw [liftable]
    constructor
    · obtain ⟨p, rfl⟩ := hq y
      intro h
      exact ⟨p, rfl, (Submodule.Quotient.mk_eq_zero _).mp ((hδ p).symm.trans h)⟩
    · rintro ⟨p, rfl, hp⟩
      exact (hδ p).trans ((Submodule.Quotient.mk_eq_zero _).mpr hp)
  refine ⟨⟨δ, hδ, hk⟩, ?_⟩
  have full : π.range = ⊤ ↔ D.range ≤ L.range := by
    constructor
    · intro ht w hw
      obtain ⟨p, rfl⟩ := hw
      have h : q p ∈ δ.ker := by rw [hk, ht]; trivial
      exact (Submodule.Quotient.mk_eq_zero _).mp ((hδ p).symm.trans h)
    · intro h
      apply top_unique
      intro y _
      obtain ⟨p, rfl⟩ := hq y
      exact (liftable _).mpr ⟨p, rfl, h ⟨p, rfl⟩⟩
  have hw : Module.finrank K (U × V) = 2 * Module.finrank K V := by rw [Module.finrank_prod, conjDim]; omega
  have hr := π.finrank_range_add_finrank_ker
  have hi := i.finrank_range_add_finrank_ker
  rw [pure] at hi
  have le := π.range.finrank_le
  rw [hw] at le
  have eqr : Module.finrank K π.range = 2 * Module.finrank K V ↔ D.range ≤ L.range := by
    rw [← full, ← hw]
    exact ⟨Submodule.eq_top_of_finrank_eq, fun h => by rw [h]; simp⟩
  have eqi : Module.finrank K i.ker = 0 ↔ Function.Injective i := Submodule.finrank_eq_zero.trans LinearMap.ker_eq_bot
  constructor
  · omega
  constructor
  · rw [← eqr]; omega
  constructor
  · omega
  · rw [← eqr, ← eqi]; omega
