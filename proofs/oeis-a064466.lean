import OMAStatements.S_oeis_a064466

open OMA.S_oeis_a064466

theorem OMA.solution : type_of% @OMA.S_oeis_a064466.main := by
  intro k hk
  have hdef : a (k + 1) =
      sInf {m : ℕ | a k < m ∧ ∃ p : ℕ, p.Prime ∧ (a k - p).Prime ∧ (m - p).Prime} := rfl
  have hne : {m : ℕ | a k < m ∧ ∃ p : ℕ, p.Prime ∧ (a k - p).Prime ∧ (m - p).Prime}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [hdef, h, Nat.sInf_empty] at hk
    omega
  have hmem := Nat.sInf_mem hne
  rw [← hdef] at hmem
  obtain ⟨-, p, hp, hq, hr⟩ := hmem
  have hq2 := hq.two_le
  refine ⟨p, a k - p, hp, hq, ?_, ?_, ?_⟩
  · rwa [show a k - p + 2 = a (k + 1) - p by omega]
  · omega
  · omega
