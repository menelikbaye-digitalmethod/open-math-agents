import Mathlib

/-!
# On Serre's "Local fields"
Source: https://mathoverflow.net/questions/379909

Answer to the well-definedness question: in mixed characteristic the residue
field cannot be a module over K, so the displayed tensor product over K is
not defined. The first assertion gives the general characteristic obstruction
(without requiring completeness or unramifiedness); the second instantiates
it for every p-adic field and its actual residue field. This concerns the
literal formula over K, not the corrected formula over its residue field.
-/
namespace OMA.S_mo_379909

theorem main :
    (∀ (K k : Type) [Field K] [Field k] [CharZero K]
      (p : ℕ) [CharP k p], p ≠ 0 →
      (¬ Nonempty (K →+* k)) ∧ (¬ Nonempty (Module K k))) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      (¬ Nonempty (Padic p →+* IsLocalRing.ResidueField (PadicInt p))) ∧
      (¬ Nonempty (Module (Padic p) (IsLocalRing.ResidueField (PadicInt p))))) := by
  sorry

end OMA.S_mo_379909
