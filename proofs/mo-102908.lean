import OMAStatements.S_mo_102908
import Mathlib

open OMA.S_mo_102908

private abbrev WG := DihedralGroup 15 × Multiplicative (ZMod 5)

private def π : WG →* DihedralGroup 3 where
  toFun g := match g.1 with
    | .r i => .r (ZMod.castHom (by decide : 3 ∣ 15) (ZMod 3) i)
    | .sr i => .sr (ZMod.castHom (by decide : 3 ∣ 15) (ZMod 3) i)
  map_one' := rfl
  map_mul' := by
    rintro ⟨i | i, _⟩ ⟨j | j, _⟩ <;> simp [map_add, map_sub]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_102908.main) := by
  intro h
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcP : Nat.card π.ker = 25 := by
    let (g : WG) : Decidable (g ∈ π.ker) := inferInstanceAs (Decidable (π g = 1))
    rw [Nat.card_eq_fintype_card]; decide
  have hcG : Nat.card WG = 150 := by rw [Nat.card_eq_fintype_card]; decide
  have hp : IsPGroup 5 π.ker := IsPGroup.of_card (show Nat.card π.ker = 5 ^ 2 from hcP)
  have hi : π.ker.index = 6 := by have := π.ker.card_mul_index; rw [hcP, hcG] at this; omega
  let P : Sylow 5 WG := hp.toSylow (by rw [hi]; decide)
  exact (by decide : ¬ (elementCount (G := WG) 5 ∣ elementCount (G := WG) (2 * 5)))
    (@h WG _ _ _ 5 _ P (by decide) π.normal_ker hcP (by decide) (by decide))
