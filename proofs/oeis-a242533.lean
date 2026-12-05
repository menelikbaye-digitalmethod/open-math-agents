import OMAStatements.S_oeis_a242533
import Mathlib

open OMA.S_oeis_a242533 in
theorem OMA.solution : type_of% @OMA.S_oeis_a242533.main := by
  rintro m ⟨k, rfl⟩
  simp [NPC, Finset.univ_eq_empty_iff, isEmpty_subtype]
  intro σ h
  have a : ∀ i j, Fin.val j = (i.1+1)%(2*k+1) → ((σ i).1 + (σ j).1) % 2 = 1 := by
    rintro i ⟨j, _⟩ rfl
    have := @Nat.eq_one_of_dvd_coprimes _ _ 2 (h i)
    omega
  have w : ∀ i : Fin _, ((σ i).1 + i) % 2 = (σ 0).1 % 2 := Fin.induction rfl fun i _ => by
    have := a i.castSucc i.succ (by simp [Nat.mod_eq_of_lt])
    simp_all
    omega
  have := a (Fin.last _) 0 (by simp)
  have := w (Fin.last _)
  simp_all
  omega
