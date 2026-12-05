import OMAStatements.S_oeis_a100593

namespace OMA.R_oeis_a100593_R1

open OMA.S_oeis_a100593

/-- Every integer above 33 is a sum of two semiprimes (the open core). -/
def H1 : Prop := ∀ m : ℕ, 33 < m → ways m ≠ 0

/-- 33 is not a sum of two semiprimes (a finite check). -/
def H2 : Prop := ways 33 = 0

lemma sp_dec (n : ℕ) : Semiprime n ↔
    ∃ p ∈ Finset.range (n + 1), ∃ q ∈ Finset.range (n + 1),
      p.Prime ∧ q.Prime ∧ n = p * q := by
  constructor
  · rintro ⟨p, q, hp, hq, h⟩
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    refine ⟨p, ?_, q, ?_, hp, hq, h⟩
    · simp only [Finset.mem_range]; nlinarith
    · simp only [Finset.mem_range]; nlinarith
  · rintro ⟨p, _, q, _, hp, hq, h⟩
    exact ⟨p, q, hp, hq, h⟩

lemma h2_true : H2 := by
  unfold H2 ways
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs ⟨h1, h2⟩
  have hs' : s < 17 := by simpa using hs
  rw [sp_dec] at h1 h2
  interval_cases s <;> revert h1 h2 <;> decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a100593.main := by
  intro h1 h2
  unfold OMA.S_oeis_a100593.a
  have : IsGreatest {m : ℕ | ways m = 0} 33 := by
    refine ⟨h2, ?_⟩
    intro m hm
    by_contra hlt
    exact h1 m (by omega) hm
  rw [this.csSup_eq]

end OMA.R_oeis_a100593_R1
