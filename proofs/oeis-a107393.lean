import OMAStatements.S_oeis_a107393

open OMA.S_oeis_a107393

theorem OMA.solution : type_of% @OMA.S_oeis_a107393.main := by
  intro g n hn
  unfold a
  split_ifs with hp h3 h2 <;> try decide
  have h : ∀ k, k.Prime → n ≠ k := fun k hk e => hp (e ▸ hk)
  have := h 2 Nat.prime_two
  have := h 3 Nat.prime_three
  have := h 5 Nat.prime_five
  have := h 7 (by norm_num)
  by_cases he : Even n
  · exact absurd (g n (by omega) he) h2
  rw [Nat.even_iff] at he
  obtain ⟨p, q, hp', hq', e⟩ := g (n - 3) (by omega) (by rw [Nat.even_iff]; omega)
  have := hp'.eq_two_or_odd
  have := hq'.eq_two_or_odd
  exact absurd ⟨3, p, q, Nat.prime_three, by decide, hp', Nat.odd_iff.2 (by omega), hq',
    Nat.odd_iff.2 (by omega), by omega⟩ h3
