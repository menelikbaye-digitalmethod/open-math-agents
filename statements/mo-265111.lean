import Mathlib

/-! Source: https://mathoverflow.net/questions/265111 -/

namespace OMA.S_mo_265111

/-- Each of the r integers carries the labels of the sets that contain it.
The multiplication specifies the frequency exactly, also enforcing divisibility. -/
abbrev Pattern (p q r : ℕ) := {s : Finset (Fin p) // s.card * r = p * q}

def family (p q r : ℕ) : Prop :=
  ∃ u : Fin r → Pattern p q r,
    (∀ i, (Finset.univ.filter (fun x => i ∈ (u x).val)).card = q) ∧
    ∀ i j : Fin p, i ≠ j → ∃ x, i ∈ (u x).val ∧ j ∈ (u x).val

theorem main : ∀ p q r : ℕ, 0 < r → (family p q r ↔
    ∃ c : Pattern p q r → ℕ, (∑ s, c s) = r ∧
    (∀ i, (∑ s ∈ Finset.univ.filter (fun s : Pattern p q r => i ∈ s.val), c s) = q) ∧
    ∀ i j : Fin p, i ≠ j →
      0 < ∑ s ∈ Finset.univ.filter (fun s : Pattern p q r => i ∈ s.val ∧ j ∈ s.val), c s) := by sorry

end OMA.S_mo_265111
