import OMAReductions.R_mo_108404_R1
import Mathlib
-- Credit: @LordMike

/-! Commutative `H`: each element acts by an `H`-linear map with an eigenvalue; its eigenspace is a
nonzero submodule, so all of `V`. Hence `H` acts by scalars and `V` is a line. -/

theorem OMA.solution : OMA.R_mo_108404_R1.H1 := by
  intro k _ _ _ H _ _ _ _ V _ _ _ _ hc hV
  have hnt : Nontrivial V := IsSimpleModule.nontrivial H V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hspan : Submodule.span H {v} = ⊤ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top (Submodule.span H {v}) with h | h
    · exact absurd (Submodule.span_singleton_eq_bot.1 h) hv
    · exact h
  have hgen : ∀ w : V, ∃ a : H, a • v = w := fun w =>
    Submodule.mem_span_singleton.1 (hspan ▸ Submodule.mem_top)
  let f : H →ₗ[k] V :=
    { toFun := fun a => a • v
      map_add' := fun a b => add_smul a b v
      map_smul' := fun c a => smul_assoc c a v }
  have hfs : Function.Surjective f := fun w => hgen w
  have hfin : FiniteDimensional k V := Module.Finite.of_surjective f hfs
  have hscal : ∀ a : H, ∃ c : k, a • v = c • v := by
    intro a
    let T : Module.End k V :=
      { toFun := fun w => a • w
        map_add' := fun w w' => smul_add a w w'
        map_smul' := fun c w => smul_comm a c w }
    obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue T
    obtain ⟨w, hw⟩ := hc'.exists_hasEigenvector
    have hTw : a • w = c • w := Module.End.mem_eigenspace_iff.1 hw.1
    let W : Submodule H V :=
      { carrier := {u | a • u = c • u}
        add_mem' := fun {x y} hx hy => by
          simp only [Set.mem_ofPred_eq] at hx hy ⊢
          rw [smul_add, smul_add, hx, hy]
        zero_mem' := by simp
        smul_mem' := fun g u hu => by
          simp only [Set.mem_ofPred_eq] at hu ⊢
          rw [smul_smul, hc a g, ← smul_smul, hu, smul_comm g c u] }
    have hW : W = ⊤ := by
      rcases IsSimpleOrder.eq_bot_or_eq_top W with h | h
      · exfalso
        have : w ∈ W := hTw
        rw [h, Submodule.mem_bot] at this
        exact hw.2 this
      · exact h
    exact ⟨c, (hW ▸ Submodule.mem_top : v ∈ W)⟩
  have hk : Submodule.span k {v} = ⊤ := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨a, rfl⟩ := hgen w
    obtain ⟨c, hc'⟩ := hscal a
    rw [hc']
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  have h1 : Module.finrank k V = 1 := by
    have := finrank_span_singleton (K := k) hv
    rw [hk, finrank_top] at this
    exact this
  rw [h1]
  exact one_dvd _
