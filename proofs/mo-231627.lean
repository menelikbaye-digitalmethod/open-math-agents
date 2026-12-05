import OMAStatements.S_mo_231627
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231627.main) := by
  intro h
  let f : ℕ → OMA.S_mo_231627.Mode := fun n => ![n, n, 0, 0]
  have hf : ∀ n : ℕ, f n ∈ {m : OMA.S_mo_231627.Mode |
      OMA.S_mo_231627.lorentzEigenvalue m = 0} := by
    intro n
    change OMA.S_mo_231627.lorentzEigenvalue (f n) = 0
    simp [f, OMA.S_mo_231627.lorentzEigenvalue]
  have hsub : Set.range f ⊆ {m : OMA.S_mo_231627.Mode |
      OMA.S_mo_231627.lorentzEigenvalue m = 0} := by
    rintro x ⟨n, rfl⟩
    exact hf n
  have hrange : (Set.range f).Finite := (h 0).subset hsub
  have hinj : Function.Injective f := by
    intro a b hab
    have hab0 := congrFun hab 0
    simpa [f] using hab0
  exact (Set.infinite_range_of_injective hinj) hrange
