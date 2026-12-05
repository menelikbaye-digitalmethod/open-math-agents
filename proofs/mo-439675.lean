import OMAStatements.S_mo_439675

namespace OMA.S_mo_439675

instance (S : Finset ℕ) : Decidable (CoprimeFree S) := by
  unfold CoprimeFree; infer_instance

theorem proof : type_of% @OMA.S_mo_439675.main := by
  intro S
  refine ⟨by decide, by decide, by decide, ?_⟩
  have h : ∀ p : ℕ, p ≤ 15 →
      ({6, 10, 12, 15} : Finset ℕ) ≠ (Finset.Icc 1 15).filter (fun m => p ∣ m) := by decide
  intro p _ hp15
  exact h p hp15

end OMA.S_mo_439675

theorem OMA.solution : type_of% @OMA.S_mo_439675.main :=
  OMA.S_mo_439675.proof
