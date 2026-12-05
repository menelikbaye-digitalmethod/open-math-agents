import Mathlib

/-!
# Incompatible span extensions of a finite matroid

Source: https://mathoverflow.net/questions/267604

There need not be a common extension containing the extra points spanned in
two finite extensions of the same matroid. The example extends the rank-three
uniform matroid on six elements by a point on the lines 01 and 23. One extension
puts that point on the line 45 as well, and the other keeps it off that line.
-/

namespace OMA.S_mo_267604

def ground (side : Bool) : Finset (Fin 8) :=
  if side then {0, 1, 2, 3, 4, 5, 7} else {0, 1, 2, 3, 4, 5, 6}

def forbidden (side : Bool) : Finset (Finset (Fin 8)) :=
  if side then {{0, 1, 7}, {2, 3, 7}} else {{0, 1, 6}, {2, 3, 6}, {4, 5, 6}}

def extensionIndep (side : Bool) (I : Finset (Fin 8)) : Prop :=
  I ⊆ ground side ∧ I.card ≤ 3 ∧ I ∉ forbidden side

theorem main : ∃ L R : Matroid (Fin 8),
    L.E = (ground false : Set (Fin 8)) ∧
    R.E = (ground true : Set (Fin 8)) ∧
    (∀ I : Finset (Fin 8), L.Indep I ↔ extensionIndep false I) ∧
    (∀ I : Finset (Fin 8), R.Indep I ↔ extensionIndep true I) ∧
    ¬ ∃ P : Matroid (Fin 8),
      P.restrict (ground false : Set (Fin 8)) = L ∧
      P.restrict (ground true : Set (Fin 8)) = R := by
  sorry

end OMA.S_mo_267604
