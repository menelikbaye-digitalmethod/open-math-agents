import Mathlib

namespace OMA.S_mo_275186

abbrev Mask (w : ℕ) := Finset (Fin w)
abbrev Rows (w h : ℕ) := Fin h → Mask w × Mask w

def rowOK {w : ℕ} (above horizontal below : Mask w) : Prop :=
  Disjoint above below ∧ ∀ i ∈ horizontal, i ∉ above ∧ i ∉ below ∧
    ∃ j : Fin w, j.val = i.val + 1 ∧ j ∉ above ∧ j ∉ below ∧ j ∉ horizontal

def independent {w : ℕ} : (h : ℕ) → Mask w → Rows w h → Prop
  | 0, above, _ => above = ∅
  | h+1, above, f => rowOK above (f 0).1 (f 0).2 ∧
      independent h (f 0).2 (Fin.tail f)

noncomputable def transfer (w : ℕ) : Matrix (Mask w) (Mask w) ℕ :=
  fun a b => Nat.card {s : Mask w // rowOK a s b}

theorem main : (∀ w h : ℕ,
    Nat.card {f : Rows w h // independent h ∅ f} = (transfer w ^ h) ∅ ∅) ∧
    Nat.card {f : Rows 4 6 // independent 6 ∅ f} = 1453535 := by
  sorry

end OMA.S_mo_275186
