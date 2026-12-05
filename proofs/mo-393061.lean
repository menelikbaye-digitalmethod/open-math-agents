import OMAStatements.S_mo_393061
import Mathlib
open OMA.S_mo_393061

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393061.main) := by
  intro h
  have hw (i : Fin 1) : weight 2 1 i = 1 := by
    fin_cases i
    norm_num [weight, Nat.nth_prime_zero_eq_two]
  have hc : AddSubgroup.closure (Set.range (@weight 2 1 1)) = ⊤ := by
    apply top_unique
    intro x hx
    have ho : (1 : ZMod 2) ∈ AddSubgroup.closure (Set.range (@weight 2 1 1)) := AddSubgroup.subset_closure ⟨0,hw 0⟩
    fin_cases x <;> first | exact ho | exact zero_mem _
  have hh := h 2 1 1 (by decide) (by decide) (by decide) (by decide) hc (fun _ => 8) (by intro i; rw [hw]; decide)
  unfold secondary low invariant at hh
  simp only [hw, Fin.sum_univ_one] at hh
  revert hh
  simp only [Nat.card_eq_fintype_card]
  decide
