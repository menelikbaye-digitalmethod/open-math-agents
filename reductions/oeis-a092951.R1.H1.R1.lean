import OMAReductions.R_oeis_a092951_R1

namespace OMA.R_oeis_a092951_R1_H1_R1

private lemma small_cases (n : ℕ) (hn1 : 1 ≤ n) (hn30 : n ≤ 30)
    (hp0 : ¬ Nat.Prime n) (hp2n1 : ¬ Nat.Prime (2 * n + 1)) (hpn2 : ¬ Nat.Prime (n + 2)) :
    (∃ k, k ≤ n ∧ Nat.Prime (n + k * (k + 1))) ∨
    (∃ k, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (2 * n + k ^ 2)) := by
  interval_cases n
  all_goals
    first
    | (exfalso; apply hp0; norm_num; done)
    | (exfalso; apply hp2n1; norm_num; done)
    | (exfalso; apply hpn2; norm_num; done)
    | (left; refine ⟨2, ?_, ?_⟩ <;> (norm_num; done))
    | (right; refine ⟨3, ?_, ?_, ?_⟩ <;> (norm_num; done))
    | (right; refine ⟨5, ?_, ?_, ?_⟩ <;> (norm_num; done))
    | (right; refine ⟨7, ?_, ?_, ?_⟩ <;> (norm_num; done))
    | (right; refine ⟨9, ?_, ?_, ?_⟩ <;> (norm_num; done))

/-- Even case: for composite `n > 30` with `n` even and `2n + 1` composite, `n + k(k+1)` is
always even and `> 2`, so only `2n + k^2` can be prime (with `k` odd). -/
def H1 : Prop := ∀ n : ℕ, 30 < n → n % 2 = 0 → ¬ Nat.Prime (2 * n + 1) →
  ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2)

/-- Odd case: for composite `n > 30` with `n` odd and `n + 2`, `2n + 1` composite, either
`n + k(k+1)` is prime for some `k ≤ n` or `2n + k^2` is prime for some odd `k` in `[1, n]`. -/
def H2 : Prop := ∀ n : ℕ, 30 < n → n % 2 = 1 →
  ¬ Nat.Prime n → ¬ Nat.Prime (n + 2) → ¬ Nat.Prime (2 * n + 1) →
  (∃ k, k ≤ n ∧ Nat.Prime (n + k * (k + 1))) ∨
  (∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2))

theorem main : H1 → H2 → OMA.R_oeis_a092951_R1.H1 := by
  intro h1 h2 n hn
  by_cases hp0 : Nat.Prime n
  · exact Or.inl ⟨0, Nat.zero_le n, by simpa using hp0⟩
  by_cases hp2n1 : Nat.Prime (2 * n + 1)
  · exact Or.inr ⟨1, le_rfl, hn, by simpa using hp2n1⟩
  by_cases hpn2 : Nat.Prime (n + 2)
  · exact Or.inl ⟨1, hn, by simpa using hpn2⟩
  by_cases hn30 : n ≤ 30
  · exact small_cases n hn hn30 hp0 hp2n1 hpn2
  have hn_gt : 30 < n := Nat.lt_of_not_ge hn30
  rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
  · obtain ⟨k, hk1, hk2, _, hp⟩ := h1 n hn_gt hpar hp2n1
    exact Or.inr ⟨k, hk1, hk2, hp⟩
  · rcases h2 n hn_gt hpar hp0 hpn2 hp2n1 with ⟨k, hk, hp⟩ | ⟨k, hk1, hk2, _, hp⟩
    · exact Or.inl ⟨k, hk, hp⟩
    · exact Or.inr ⟨k, hk1, hk2, hp⟩

end OMA.R_oeis_a092951_R1_H1_R1
