import OMAStatements.S_mo_471801

open OMA.S_mo_471801

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471801.main) := by
  intro h
  obtain ⟨⟨a,b⟩, h, hx, _⟩ := h 3 le_rfl
  let c := b^2 - a^2
  have hc : c = b^2 - a^2 := rfl
  have ha : c^2 - b^2 = a := congrArg Prod.fst h
  have hb : a^2 - c^2 = b := by rw [← ha]; exact congrArg Prod.snd h
  have hs : a + b + c = 0 := by linear_combination -ha - hb + hc
  have fa : a * (b-c-1) = 0 := by linear_combination (b-c)*hs + ha
  have fb : b * (c-a-1) = 0 := by linear_combination (c-a)*hs + hb
  have fc : c * (a-b-1) = 0 := by linear_combination (a-b)*hs - hc
  apply hx
  simp only [excluded, Prod.mk.injEq]
  rcases mul_eq_zero.mp fa with h | h <;> rcases mul_eq_zero.mp fb with h' | h' <;>
    rcases mul_eq_zero.mp fc with h'' | h'' <;> grind
