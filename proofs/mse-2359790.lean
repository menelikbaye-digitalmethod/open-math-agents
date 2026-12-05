import OMAStatements.S_mse_2359790
import Mathlib

open OMA.S_mse_2359790 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2359790.main) := fun h => by
  let t : Finset ℤ := {1, 7, 11, 13, 17, 19, 23}
  have ⟨r, hr⟩ := (h t 30 ⟨5, by decide⟩ (by decide)).1
    ⟨0, fun x hx => by
      rw [add_zero]
      exact isUnit_iff_exists_inv.2 ⟨(x : ZMod 30) ^ 3, (by decide : ∀ x ∈ t, (x : ZMod 30) * (x : ZMod 30) ^ 3 = 1) x hx⟩⟩
    7 (by decide)
  have ⟨x, hx, he⟩ := (by decide : ∀ r : ZMod 7, ∃ x ∈ t, (x : ZMod 7) = r) r
  exact hr x hx he
