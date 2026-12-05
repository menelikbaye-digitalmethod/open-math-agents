import Mathlib

/-! Source: https://mathoverflow.net/questions/378744, the combinatorial question. -/

namespace OMA.S_mo_378744

/-- Encode each coordinate by two bits. The four bits specify membership at
positions 1 through 4, and position 0 is filled to make the size even. -/
def encode (p : Fin 4 × Fin 4) : Finset (Fin 5) :=
  let bits := (![p.1.val % 2, p.1.val / 2, p.2.val % 2, p.2.val / 2] : Fin 4 → ℕ)
  let s : Finset (Fin 5) := Finset.univ.filter
    (fun i => ∃ j : Fin 4, i = j.succ ∧ bits j = 1)
  if s.card % 2 = 0 then s else insert 0 s

theorem main : (∀ p, Even (encode p).card) ∧ Function.Injective encode ∧
    ∀ s : Finset (Fin 5), Even s.card → ∃ p, encode p = s := by sorry

end OMA.S_mo_378744
