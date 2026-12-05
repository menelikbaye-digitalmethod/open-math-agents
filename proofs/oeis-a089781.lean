import OMAStatements.S_oeis_a089781

namespace OMA.ProofA089781

open Finset S_oeis_a089781

noncomputable def chosen (i : ℕ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ Nat.Coprime d (state i).1 ∧ d ∉ (state i).2}

lemma state_succ (i : ℕ) :
    state (i + 1) = ((state i).1 + chosen i, insert (chosen i) (state i).2) := rfl

lemma choose (i d : ℕ) (hpos : 0 < d) (hcop : Nat.Coprime d (state i).1)
    (hfresh : d ∉ (state i).2)
    (hblocked : ∀ j, 0 < j → j < d → ¬Nat.Coprime j (state i).1 ∨ j ∈ (state i).2) :
    chosen i = d := by
  have hd : d ∈ {j : ℕ | 0 < j ∧ Nat.Coprime j (state i).1 ∧ j ∉ (state i).2} :=
    ⟨hpos, hcop, hfresh⟩
  have hle : chosen i ≤ d := Nat.sInf_le hd
  by_contra hne
  have hc : 0 < chosen i ∧ Nat.Coprime (chosen i) (state i).1 ∧
      chosen i ∉ (state i).2 := Nat.sInf_mem ⟨d, hd⟩
  rcases hblocked (chosen i) hc.1 (lt_of_le_of_ne hle hne) with h | h
  · exact h hc.2.1
  · exact hc.2.2 h

lemma insert_last (b : ℕ) : insert (b+1) (Icc 1 b) = Icc 1 (b+1) := by
  ext j
  simp only [mem_insert, mem_Icc]
  omega

lemma fill_gap (b : ℕ) :
    insert (b+2) (insert (b+3) (Icc 1 (b+1))) = Icc 1 (b+3) := by
  ext j
  simp only [mem_insert, mem_Icc]
  omega

lemma block (q : ℕ)
    (hstart : state (4*q) = (1+2*q*(4*q+1), Icc 1 (4*q))) :
    chosen (4*q) = 4*q+1 ∧ chosen (4*q+1) = 4*q+3 ∧
    chosen (4*q+2) = 4*q+2 ∧ chosen (4*q+3) = 4*q+4 ∧
    state (4*(q+1)) = (1+2*(q+1)*(4*(q+1)+1), Icc 1 (4*(q+1))) := by
  have h1 : chosen (4*q) = 4*q+1 := by
    apply choose _ _ (by omega)
    · rw [hstart]
      change Nat.Coprime (4*q+1) (1+2*q*(4*q+1))
      rw [Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right _
    · rw [hstart]
      simp
    · rw [hstart]
      intro j hj hlt
      exact Or.inr (mem_Icc.mpr ⟨hj, by omega⟩)
  have hs1 : state (4*q+1) = (2+2*q*(4*q+3), Icc 1 (4*q+1)) := by
    rw [state_succ, hstart, h1, insert_last]
    congr 1 <;> ring
  have h3 : chosen (4*q+1) = 4*q+3 := by
    apply choose _ _ (by omega)
    · rw [hs1]
      change Nat.Coprime (4*q+3) (2+2*q*(4*q+3))
      rw [Nat.coprime_add_mul_right_right, Nat.coprime_two_right]
      exact ⟨2*q+1, by omega⟩
    · rw [hs1]
      simp only [mem_Icc, not_and]
      omega
    · rw [hs1]
      intro j hj hlt
      by_cases h : j = 4*q+2
      · subst j
        left
        intro hc
        have hd : 2 ∣ Nat.gcd (4*q+2) (2+2*q*(4*q+3)) := by
          apply Nat.dvd_gcd
          · exact ⟨2*q+1, by omega⟩
          · exact ⟨1+q*(4*q+3), by ring⟩
        change Nat.gcd (4*q+2) (2+2*q*(4*q+3)) = 1 at hc
        rw [hc] at hd
        exact Nat.prime_two.not_dvd_one hd
      · exact Or.inr (mem_Icc.mpr ⟨hj, by omega⟩)
  have hs2 : state (4*q+2) =
      (2+(4*q+3)*(2*q+1), insert (4*q+3) (Icc 1 (4*q+1))) := by
    rw [show 4*q+2 = (4*q+1)+1 by omega, state_succ, hs1, h3]
    congr 1 <;> ring
  have h2 : chosen (4*q+2) = 4*q+2 := by
    apply choose _ _ (by omega)
    · rw [hs2]
      change Nat.Coprime (4*q+2) (2+(4*q+3)*(2*q+1))
      rw [show 4*q+2 = 2*(2*q+1) by omega, Nat.coprime_mul_iff_left]
      constructor
      · rw [Nat.coprime_two_left]
        exact ⟨q*(4*q+5)+2, by ring⟩
      · rw [Nat.coprime_add_mul_right_right, Nat.coprime_two_right]
        exact ⟨q, by omega⟩
    · rw [hs2]
      simp only [mem_insert, mem_Icc, not_or, not_and]
      omega
    · rw [hs2]
      intro j hj hlt
      exact Or.inr (mem_insert_of_mem (mem_Icc.mpr ⟨hj, by omega⟩))
  have hs3 : state (4*q+3) = (1+(4*q+3)*(2*q+2), Icc 1 (4*q+3)) := by
    rw [show 4*q+3 = (4*q+2)+1 by omega, state_succ, hs2, h2, fill_gap]
    congr 1 <;> ring
  have h4 : chosen (4*q+3) = 4*q+4 := by
    apply choose _ _ (by omega)
    · rw [hs3]
      change Nat.Coprime (4*q+4) (1+(4*q+3)*(2*q+2))
      rw [show 4*q+4 = 2*(2*q+2) by omega, Nat.coprime_mul_iff_left]
      constructor
      · rw [Nat.coprime_two_left]
        exact ⟨(4*q+3)*(q+1), by ring⟩
      · rw [Nat.coprime_add_mul_right_right]
        exact Nat.coprime_one_right _
    · rw [hs3]
      simp only [mem_Icc, not_and]
      omega
    · rw [hs3]
      intro j hj hlt
      exact Or.inr (mem_Icc.mpr ⟨hj, by omega⟩)
  refine ⟨h1, h3, h2, h4, ?_⟩
  rw [show 4*(q+1) = (4*q+3)+1 by omega, state_succ, hs3, h4]
  rw [show 4*q+4 = (4*q+3)+1 by omega, insert_last]
  congr 1 <;> ring

lemma start_block (q : ℕ) : state (4*q) = (1+2*q*(4*q+1), Icc 1 (4*q)) := by
  induction q with
  | zero =>
    simp [state]
  | succ q ih =>
    exact (block q ih).2.2.2.2

lemma chosen_bound (i : ℕ) : i+1 < 2*chosen i := by
  have hr := Nat.mod_lt i (by decide : 0 < 4)
  have hi := Nat.mod_add_div i 4
  rcases block (i/4) (start_block (i/4)) with ⟨h1, h3, h2, h4, _⟩
  rcases (show i%4 = 0 ∨ i%4 = 1 ∨ i%4 = 2 ∨ i%4 = 3 by omega) with h | h | h | h
  · rw [show i = 4*(i/4) by omega, h1]
    omega
  · rw [show i = 4*(i/4)+1 by omega, h3]
    omega
  · rw [show i = 4*(i/4)+2 by omega, h2]
    omega
  · rw [show i = 4*(i/4)+3 by omega, h4]
    omega

end OMA.ProofA089781

open OMA.S_oeis_a089781 OMA.ProofA089781 in
theorem OMA.solution : type_of% @OMA.S_oeis_a089781.main := by
  refine ⟨2, ?_⟩
  intro k hk n hn
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hd : a (i+1+1) - a (i+1) = chosen i := by
    simp only [a, Nat.add_sub_cancel]
    rw [state_succ]
    exact Nat.add_sub_cancel_left _ _
  rw [hd] at hn
  subst n
  exact chosen_bound i
