import OMAStatements.S_mo_142316
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_142316.main := by
  classical
  intro k hk
  let S := {T : Fin k × Fin k ≃ Fin (k * k) // Monotone T}
  have hsw : Monotone (Equiv.prodComm (Fin k) (Fin k)) := by
    intro a b hab
    exact ⟨hab.2, hab.1⟩
  let f : S → S := fun T => ⟨(Equiv.prodComm (Fin k) (Fin k)).trans T.1, T.2.comp hsw⟩
  have hf : Function.Involutive f := by
    intro T
    apply Subtype.ext
    ext x
    rfl
  let σ : Equiv.Perm S := hf.toPerm f
  have hσ : σ ^ 2 = 1 := by
    ext T : 1
    simp [sq, σ, hf T]
  have h2 := Equiv.Perm.two_dvd_card_support hσ
  have hsupp : σ.support = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro T
    rw [Equiv.Perm.mem_support]
    intro hT
    have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
      intro h; simp [Fin.ext_iff] at h
    have := congrArg (fun U : S => U.1 (⟨0, by omega⟩, ⟨1, by omega⟩)) hT
    simp only [σ, Function.Involutive.coe_toPerm, f, Equiv.trans_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk] at this
    have := T.1.injective this
    simp [Prod.ext_iff] at this
  rw [hsupp, Finset.card_univ] at h2
  rw [Nat.card_eq_fintype_card]
  exact even_iff_two_dvd.mpr h2
