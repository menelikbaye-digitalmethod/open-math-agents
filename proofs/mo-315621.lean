import OMAStatements.S_mo_315621
import Mathlib

private theorem build (n : ℕ) : ∃ (d a b : ℤ) (s : Finset (ℤ × ℤ)), d ≠ 0 ∧ Odd a ∧ Odd b ∧ b^2 = a^3-d ∧ (∀ p ∈ s, p.2^2 = p.1^3-d) ∧ n ≤ s.card := by
  induction n with
  | zero => exact ⟨2,3,5,∅,by decide,by decide,by decide,by decide,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨d,a,b,s,hd,ha,hb,he,hs,hc⟩ := ih
    obtain ⟨j,hj⟩ := hb
    have hb0 : b ≠ 0 := by omega
    let k := 2*b
    have hk : k ≠ 0 := mul_ne_zero (by decide) hb0
    let A := 9*a^4-8*a*b^2
    let C := 3*a^2*(4*a*b^2-A)-8*b^4
    have hA : Odd A := by
      exact ((by decide : Odd (9:ℤ)).mul ha.pow).sub_even (((by decide : Even (8:ℤ)).mul_right a).mul_right (b^2))
    have hC : Odd C := by
      exact (((by decide : Odd (3:ℤ)).mul ha.pow).mul ((((by decide : Even (4:ℤ)).mul_right a).mul_right (b^2)).sub_odd hA)).sub_even ((by decide : Even (8:ℤ)).mul_right (b^4))
    have eqn : C^2 = A^3-d*k^6 := by
      dsimp [C,A,k]; linear_combination (64*b^6)*he
    let f : (ℤ × ℤ) ↪ (ℤ × ℤ) := ⟨fun p => (k^2*p.1,k^3*p.2), by
      intro p q h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (mul_left_cancel₀ (pow_ne_zero 2 hk) h1) (mul_left_cancel₀ (pow_ne_zero 3 hk) h2)⟩
    have fresh : (A,C) ∉ s.map f := by
      intro h
      obtain ⟨p,_,hp⟩ := Finset.mem_map.mp h
      have hx : k^2*p.1 = A := congrArg Prod.fst hp
      obtain ⟨t,ht⟩ := hA
      have : k^2*p.1 = 2*(2*b^2*p.1) := by dsimp [k]; ring
      omega
    refine ⟨d*k^6,A,C,insert (A,C) (s.map f),mul_ne_zero hd (pow_ne_zero _ hk),hA,hC,eqn,?_,?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | h
      · exact eqn
      · obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp h
        change (k^3*q.2)^2 = (k^2*q.1)^3-d*k^6
        linear_combination k^6 * hs q hq
    · rw [Finset.card_insert_of_notMem fresh, Finset.card_map]; omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315621.main) := by
  rintro ⟨B,h⟩
  obtain ⟨d,_,_,s,hd,_,_,_,hs,hc⟩ := build (B+1)
  have := h d hd s hs
  omega
