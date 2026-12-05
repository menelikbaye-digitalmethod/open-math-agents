import OMAStatements.S_mo_150490
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

namespace OMA.MutualInverseCounterexample

open OMA.S_mo_150490

private abbrev End3 := Function.End (Fin 3)

private def f : End3 := fun x => if x = 0 then 1 else 0
private def g : End3 := fun x => if x = 1 then 0 else 2

private def generators : Set End3 := {f, g}
private def carrier := Submonoid.closure generators

private def a (_ : Fin 1) : carrier :=
  ⟨f, Submonoid.subset_closure (by simp [generators])⟩

private def b (_ : Fin 1) : carrier :=
  ⟨g, Submonoid.subset_closure (by simp [generators])⟩

private theorem generated :
    Submonoid.closure (Set.range a ∪ Set.range b) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨u, hu⟩ -
  refine Submonoid.closure_induction
    (motive := fun v hv => (⟨v, hv⟩ : carrier) ∈
      Submonoid.closure (Set.range a ∪ Set.range b)) ?_ ?_ ?_ hu
  · intro v hv
    simp only [generators, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact Submonoid.subset_closure (Or.inl ⟨0, rfl⟩)
    · exact Submonoid.subset_closure (Or.inr ⟨0, rfl⟩)
  · exact (Submonoid.closure (Set.range a ∪ Set.range b)).one_mem
  · intro v w hv hw hv' hw'
    exact (Submonoid.closure (Set.range a ∪ Set.range b)).mul_mem hv' hw'

private theorem no_commute (i : Fin 1) : ¬ Commute (a i) (b i) := by
  intro h
  have bad := congrArg (fun z : carrier => z.val 1) h.eq
  exact (by decide : (1 : Fin 3) ≠ 2) bad

private theorem no_identity (i : Fin 1) : a i * b i ≠ 1 ∧ b i * a i ≠ 1 := by
  constructor
  · intro h
    exact (by decide : (0 : Fin 3) ≠ 2) (congrArg (fun z : carrier => z.val 2) h)
  · intro h
    exact (by decide : (2 : Fin 3) ≠ 1) (congrArg (fun z : carrier => z.val 1) h)

private theorem inverse_pair (i : Fin 1) : MutualInverse (a i) (b i) := by
  constructor <;> apply Subtype.ext <;> funext x <;> fin_cases x <;> rfl

end OMA.MutualInverseCounterexample

open OMA.MutualInverseCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_150490.main) := by
  intro h
  have hword := (h (↥carrier) 1 (by decide) a b
    (fun _ _ => Commute.refl _) (fun _ _ => Commute.refl _)
    no_commute no_identity inverse_pair generated).2 [0, 0]
  exact (by decide : (1 : Fin 3) ≠ 0) (congrArg (fun z : carrier => z.val 0) hword.1)
