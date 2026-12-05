import OMAStatements.S_oeis_a392107

lemma oeis_a392107_word_mem {n x : ℕ} (hx : x ∈ OMA.S_oeis_a392107.word n) :
    x = 1 ∨ x = 2 := by
  unfold OMA.S_oeis_a392107.word at hx
  rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
  have hdreverse : d ∈ (Nat.digits 2 (n + 1)).reverse := List.mem_of_mem_drop hd
  have hdigits : d ∈ Nat.digits 2 (n + 1) := List.mem_reverse.mp hdreverse
  have hdlt : d < 2 := Nat.digits_lt_base (by norm_num) hdigits
  omega

lemma oeis_a392107_word_length_add_one (n : ℕ) :
    (OMA.S_oeis_a392107.word n).length + 1 = (Nat.digits 2 (n + 1)).length := by
  unfold OMA.S_oeis_a392107.word
  rw [List.length_map, List.length_drop, List.length_reverse]
  have hne : Nat.digits 2 (n + 1) ≠ [] :=
    Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.succ_ne_zero n)
  have hpos : 0 < (Nat.digits 2 (n + 1)).length := List.length_pos_of_ne_nil hne
  omega

lemma oeis_a392107_word_length_le_one_of_firstAt_one {n : ℕ}
    (h : OMA.S_oeis_a392107.firstAt n 1) :
    (OMA.S_oeis_a392107.word n).length ≤ 1 := by
  by_contra hle
  have hlen : 2 ≤ (OMA.S_oeis_a392107.word n).length := by omega
  have h1lt : 1 < (OMA.S_oeis_a392107.word n).length := hlen
  let i : Fin (OMA.S_oeis_a392107.word n).length := ⟨1, h1lt⟩
  have heq := h.1.2.2 i
  have hzero : (OMA.S_oeis_a392107.word n).get i = 0 := by
    simpa [i, Nat.nth_prime_one_eq_three] using heq
  have hsmall := oeis_a392107_word_mem (List.get_mem _ i)
  rcases hsmall with h1 | h2 <;> omega

lemma oeis_a392107_lt_three_of_firstAt_one {n : ℕ}
    (h : OMA.S_oeis_a392107.firstAt n 1) : n < 3 := by
  have hwlen := oeis_a392107_word_length_le_one_of_firstAt_one h
  have hlen := oeis_a392107_word_length_add_one n
  have hdlen : (Nat.digits 2 (n + 1)).length ≤ 2 := by omega
  have hbound : n + 1 < 2 ^ 2 :=
    (Nat.digits_length_le_iff (by norm_num : 1 < 2) (n + 1)).mp hdlen
  have hbound4 : n + 1 < 4 := by norm_num at hbound ⊢; exact hbound
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a392107.main) := by
  intro h
  have hinf : Set.Infinite {n : ℕ | 0 < n ∧ OMA.S_oeis_a392107.firstAt n 1} :=
    h 1 (by norm_num)
  have hfin : Set.Finite {n : ℕ | 0 < n ∧ OMA.S_oeis_a392107.firstAt n 1} :=
    (Set.finite_lt_nat 3).subset (by
      intro n hn
      exact oeis_a392107_lt_three_of_firstAt_one hn.2)
  exact hinf hfin

