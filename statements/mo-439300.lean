import Mathlib

namespace OMA.S_mo_439300

noncomputable def blockPerm {n m : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n × Fin m) :=
  Equiv.prodCongr σ (Equiv.refl (Fin m))

noncomputable def charInnerProduct {G : Type*} [Fintype G] [DecidableEq G]
    (f g : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x : G, f x * star (g x)

/-- Title: Young diagrams for the block matrices. Source: https://mathoverflow.net/questions/439300 -/
theorem main : ∀ {n m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (χY : Equiv.Perm (Fin n × Fin m) → ℂ)
    (χ : ι → Equiv.Perm (Fin n) → ℂ)
    (mult : ι → ℂ),
    (∀ x, χY (blockPerm x) = ∑ a : ι, mult a * χ a x) →
    (∀ a b, charInnerProduct (χ a) (χ b) = if a = b then 1 else 0) →
    (∀ k, mult k = charInnerProduct (fun x => χY (blockPerm x)) (χ k)) := by sorry

end OMA.S_mo_439300
