import OMAStatements.S_mo_92751
import Mathlib

theorem OMA.mo92751_trans {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (P Q : Submodule K V)
    (h : Module.finrank K P = Module.finrank K Q) :
    ∃ g : V ≃ₗ[K] V, P.map g.toLinearMap = Q := by
  obtain ⟨P', hP⟩ := exists_isCompl P
  obtain ⟨Q', hQ⟩ := exists_isCompl Q
  have h1 := Submodule.finrank_add_eq_of_isCompl hP
  have h2 := Submodule.finrank_add_eq_of_isCompl hQ
  have h' : Module.finrank K P' = Module.finrank K Q' := by omega
  let e1 : P ≃ₗ[K] Q := LinearEquiv.ofFinrankEq P Q h
  let e2 : P' ≃ₗ[K] Q' := LinearEquiv.ofFinrankEq P' Q' h'
  let g : V ≃ₗ[K] V := ((Submodule.prodEquivOfIsCompl P P' hP).symm.trans
    (e1.prodCongr e2)).trans (Submodule.prodEquivOfIsCompl Q Q' hQ)
  refine ⟨g, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have : g x = (e1 ⟨x, hx⟩ : V) := by
      simp only [g, LinearEquiv.trans_apply]
      have hs := Submodule.prodEquivOfIsCompl_symm_apply_left P P' hP ⟨x, hx⟩
      simp only at hs
      rw [hs]
      simp
    show g x ∈ Q
    rw [this]; exact (e1 ⟨x, hx⟩).2
  · rw [LinearEquiv.finrank_map_eq]; exact h

theorem OMA.solution : type_of% @OMA.S_mo_92751.main := by
  intro K _ _ n k P hP
  let G := (Fin n → K) ≃ₗ[K] (Fin n → K)
  have hiff : ∀ Q : Submodule K (Fin n → K),
      Module.finrank K Q = k ↔ Q ∈ MulAction.orbit G P := by
    intro Q
    constructor
    · intro hQ
      obtain ⟨g, hg⟩ := OMA.mo92751_trans P Q (hP.trans hQ.symm)
      exact ⟨g, hg⟩
    · rintro ⟨g, rfl⟩
      show Module.finrank K (P.map g.toLinearMap) = k
      rw [LinearEquiv.finrank_map_eq]; exact hP
  exact ⟨(Equiv.subtypeEquivRight hiff).trans (MulAction.orbitEquivQuotientStabilizer G P)⟩

