import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3

/-!
Shorter proof (the first solve keeps its credit). Every element of `S` is an odd prime, so a
child `y ∣ 1 + x` with `x, y ∈ S` is at most `1 + x` and differs from it by parity: `y ≤ x`.
Walking along sole child-edges therefore never increases the prime.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3.H2 := by
  intro c _ _ a S b u _ _ hsub hp edge sole t ht htd q _ hpath
  have h3 : ∀ x ∈ S, 3 ≤ x := fun x hx => (Finset.mem_Icc.mp (hsub hx)).1
  have ho : ∀ x ∈ S, Odd x := fun x hx => (hp x hx).1.odd_of_ne_two (by have := h3 x hx; omega)
  have key : ∀ {r}, Relation.ReflTransGen sole t r → r ∈ S ∧ r ≤ t := fun h => by
    induction h with
    | refl => exact ⟨ht, le_rfl⟩
    | @tail m r _ hs ih =>
      obtain ⟨⟨hy, hd⟩, -⟩ := hs
      obtain ⟨hm, hle⟩ := ih
      obtain ⟨k, hk⟩ := ho r hy
      obtain ⟨l, hl⟩ := ho m hm
      exact ⟨hy, by have := Nat.le_of_dvd (by omega) hd; omega⟩
  obtain ⟨hq, hqt⟩ := key hpath
  exact ⟨h3 q hq, hqt, Nat.le_of_dvd (by positivity) htd⟩
