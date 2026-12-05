import OMAStatements.S_mo_356664
import Mathlib

open OMA.S_mo_356664

def a6 : Fin 6 → Fin 6 := ![0, 0, 0, 1, 2, 4]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356664.main) := by
  intro h
  obtain ⟨e⟩ := h 6 3 a6 (by unfold C; decide) (by unfold IsRNilpotent IsZero; decide)
  have hS : {a6 ∘ (fun _ => 0) ∘ a6, a6 ∘ id ∘ a6, a6 ∘ ![0, 0, 0, 0, 3, 3] ∘ a6} ⊆ sandwich a6 := by
    rintro f (rfl | rfl | rfl)
    exacts [⟨fun _ => 0, by unfold C; decide, rfl⟩, ⟨id, by unfold C; decide, rfl⟩,
      ⟨![0, 0, 0, 0, 3, 3], by unfold C; decide, rfl⟩]
  have hN : N 3 ⊆ {![0, 0, 0], ![0, 0, 1]} := by
    rintro α ⟨⟨-, hd⟩, k, hk⟩
    have (x : Fin 3) (hx : α x = x) : x = 0 := Fin.ext (by simpa [Function.iterate_fixed hx] using hk x)
    have h1 := this 1
    have h2 := this 2
    clear this hk
    revert α
    decide
  have := Nat.card_congr e
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at this
  have h1 := Set.ncard_le_ncard hS
  have h2 := Set.ncard_le_ncard hN
  rw [Set.ncard_pair (by decide)] at h2
  rw [Set.ncard_eq_three.2 ⟨_, _, _, by decide, by decide, by decide, rfl⟩] at h1
  omega

