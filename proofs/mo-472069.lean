import OMAStatements.S_mo_472069
import Mathlib

open scoped Pointwise
open DihedralGroup OMA.S_mo_472069 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472069.main) := fun h => by
  let G := DihedralGroup 5
  let A : Finset G := {r 1, r 4, sr 1, sr 4}
  let H : Subgroup G :=
    { carrier := {g | g = 1 ∨ g = sr 0}, one_mem' := Or.inl rfl,
      mul_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> decide,
      inv_mem' := by rintro _ (rfl | rfl) <;> decide }
  have hn := h G A H (top_unique fun x _ => by
      rcases (by decide +kernel : ∀ g : G, g ∈ A ∨ g ∈ A * A) x with hx | hx
      · exact Subgroup.subset_closure hx
      · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 hx
        exact Subgroup.mul_mem _ (Subgroup.subset_closure ha) (Subgroup.subset_closure hb))
    (by decide +kernel : ∀ x : G, x ∈ A * A → ∀ y : G, (y = 1 ∨ y = sr 0) → x * y ∈ A * A)
    (fun K _ hK y hy => (by decide +kernel : ∀ y : G, (∀ x : G, x ∈ A * A → x * y ∈ A * A) → y = 1 ∨ y = sr 0) y fun x hx => hK x hx y hy)
    (by decide +kernel)
  exact (by decide : ¬((r 1 : G) * sr 0 * (r 1)⁻¹ = 1 ∨ (r 1 : G) * sr 0 * (r 1)⁻¹ = sr 0)) (hn.conj_mem (sr 0) (Or.inr rfl) (r 1))
