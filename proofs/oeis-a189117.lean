import OMAStatements.S_oeis_a189117
import Mathlib

open OMA.S_oeis_a189117 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a189117.main) := by
  intro h
  have inj : Function.Injective (fun n : ℕ => (n+1)^2) :=
    fun _ _ e => Nat.add_right_cancel (Nat.pow_left_injective (by decide : 2 ≠ 0) e)
  apply Set.infinite_range_of_injective inj
  refine (h 0).subset ?_
  rintro _ ⟨n,rfl⟩
  have p : isPerfectPower ((n+1)^2) := ⟨n+1,2,by omega,le_rfl,rfl⟩
  exact ⟨p,p,by omega⟩
