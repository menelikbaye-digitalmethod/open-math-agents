import OMAStatements.S_mo_315973
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315973.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have hpos := hp.pos
  have avoid : ∀ (N : ℕ) (g : Fin N → ZMod p), N < p → ∃ z : ZMod p, ∀ j, z ≠ g j := by
    intro N g hN
    by_contra hcon
    have hs : Function.Surjective g := fun z => by
      by_contra h
      exact hcon ⟨z, fun j hj => h ⟨j, hj.symm⟩⟩
    have := Fintype.card_le_of_surjective g hs
    rw [ZMod.card, Fintype.card_fin] at this
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro n hn f
    have : ∀ i : Fin n, ∃ z : ZMod p, ∀ c : Fin (p - 1), z ≠ f (finProdFinEquiv (c, i)) :=
      fun i => avoid (p - 1) _ (by omega)
    choose z hz using this
    refine ⟨z, fun j => ?_⟩
    have h1 := hz (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1
    have h2 : (∑ i : Fin n, OMA.S_mo_315973.basisFamily p n j i * z i)
        = z (finProdFinEquiv.symm j).2 := by
      unfold OMA.S_mo_315973.basisFamily
      simp [Pi.single_apply]
    rw [h2]
    have h3 : finProdFinEquiv ((finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2) = j :=
      finProdFinEquiv.apply_symm_apply j
    rw [h3] at h1
    exact h1
  · refine ⟨fun _ _ => 1, ?_⟩
    intro f
    obtain ⟨z0, hz0⟩ := avoid (p - 1) f (by omega)
    refine ⟨fun _ => z0, fun j => ?_⟩
    simpa using hz0 j
  · intro N hN v hstar
    obtain ⟨z, hz⟩ := hstar (fun j => v j 0 * ((j : ℕ) : ZMod p))
    have hlt : (z 0).val < N := lt_of_lt_of_le (ZMod.val_lt _) hN
    apply hz ⟨(z 0).val, hlt⟩
    simp
