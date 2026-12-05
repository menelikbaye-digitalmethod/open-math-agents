import Mathlib

/-! Source: https://mathoverflow.net/questions/489738 -/

namespace OMA.S_mo_489738

abbrev Grid (n m : ℕ) := Fin n × Fin m

/-- Both coordinates of a seed are uniform. A row shift uses the second and a column
shift the first, so each possible offset for the chosen line has equal probability. -/
def shift {n m : ℕ} [NeZero n] [NeZero m] (line : Fin n ⊕ Fin m) (s : Grid n m) :
    Equiv.Perm (Grid n m) :=
  match line with
  | .inl i => Equiv.prodCongrRight (fun r => if r = i then Equiv.addRight s.2 else Equiv.refl _)
  | .inr j => (Equiv.prodComm _ _).trans ((Equiv.prodCongrRight
      (fun c => if c = j then Equiv.addRight s.1 else Equiv.refl _)).trans (Equiv.prodComm _ _))

def shuffle {n m t : ℕ} [NeZero n] [NeZero m] (lines : Fin t → Fin n ⊕ Fin m)
    (s : Fin t → Grid n m) : Equiv.Perm (Grid n m) :=
  (List.finRange t).foldl (fun π i => π.trans (shift (lines i) (s i))) (Equiv.refl _)

open Classical in
noncomputable def hits {n m t : ℕ} [NeZero n] [NeZero m] (lines : Fin t → Fin n ⊕ Fin m)
    (S : Finset (Grid n m)) : ℕ :=
  ∑ s : Fin t → Grid n m, if ∀ a ∈ S, ∀ b ∈ S,
    (shuffle lines s a).2 = (shuffle lines s b).2 then 1 else 0

theorem main : ∀ (n m : ℕ) [NeZero n] [NeZero m],
    ∃ (t : ℕ) (lines : Fin t → Fin n ⊕ Fin m),
      ∀ S T : Finset (Grid n m), S.card = n → T.card = n → hits lines S = hits lines T := by sorry

end OMA.S_mo_489738
