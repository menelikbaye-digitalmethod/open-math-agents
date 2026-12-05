import OMAStatements.S_oeis_a268694

open OMA.S_oeis_a268694

theorem OMA.solution : type_of% @OMA.S_oeis_a268694.main := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rintro hyp n ⟨ho, hnd, hdist⟩ hn
  by_cases hsmall : n ≤ 5
  · rw [Nat.odd_iff] at ho
    rcases (by omega : n = 3 ∨ n = 5) with rfl|rfl
    · exact ⟨2, 0, by decide, by decide⟩
    · exact ⟨3, 1, by decide, by decide⟩
  · have hrep : ∃ p a b : ℕ, p.Prime ∧ 0 < a ∧ 0 < b ∧ n = p + 2^a + 2^b := by
      by_contra h
      exact hnd (hyp n ⟨ho, h⟩ (by omega))
    obtain ⟨p, a, b, hp, ha, hb, he⟩ := hrep
    rcases lt_trichotomy a b with hl|rfl|hg
    · exact (hdist ⟨p,a,b,hp,ha,hl,he⟩).elim
    · refine ⟨p,a+1,hp,?_⟩
      rw [pow_succ, he]
      omega
    · exact (hdist ⟨p,b,a,hp,hb,hg,by omega⟩).elim
