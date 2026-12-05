import OMAStatements.S_oeis_a100593

namespace OMA.R_oeis_a100593_R3

open OMA.S_oeis_a100593

/-- Goldbach: every even `n >= 18` is a sum of two primes `p <= q`.
This is the case `m = 0 mod 4`, since `2p` and `2q` are semiprimes. -/
def H1 : Prop := ∀ n : ℕ, 18 ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n

/-- Every `m > 33` with `m = 2 mod 4` is a sum of two semiprimes. -/
def H2 : Prop := ∀ m : ℕ, 33 < m → m % 4 = 2 → ways m ≠ 0

/-- Every odd `m > 33` is a sum of two semiprimes. -/
def H3 : Prop := ∀ m : ℕ, 33 < m → Odd m → ways m ≠ 0

/-- 33 is not a sum of two semiprimes (a finite check). -/
def H4 : Prop := ways 33 = 0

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

lemma h4_true : H4 := by
  unfold H4 ways
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs ⟨h1, h2⟩
  have hs' : s < 17 := by simpa using hs
  rw [sp_dec] at h1 h2
  interval_cases s <;> revert h1 h2 <;> decide

lemma even_case (h1 : H1) (m : ℕ) (hm : 33 < m) (he : m % 4 = 0) : ways m ≠ 0 := by
  obtain ⟨p, q, hp, hq, hpq, hsum⟩ := h1 (m / 2) (by omega) ⟨m / 4, by omega⟩
  unfold ways
  classical
  intro h
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  have hmem : 2 * p ∈ Finset.range (m / 2 + 1) := by
    simp only [Finset.mem_range]; omega
  apply h hmem
  refine ⟨⟨2, p, Nat.prime_two, hp, rfl⟩, 2, q, Nat.prime_two, hq, ?_⟩
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a100593.main := by
  intro h1 h2 h3 h4
  unfold OMA.S_oeis_a100593.a
  have : IsGreatest {m : ℕ | ways m = 0} 33 := by
    refine ⟨h4, ?_⟩
    intro m hm
    by_contra hlt
    by_cases h0 : m % 4 = 0
    · exact even_case h1 m (by omega) h0 hm
    · by_cases h2' : m % 4 = 2
      · exact h2 m (by omega) h2' hm
      · exact h3 m (by omega) (by rw [Nat.odd_iff]; omega) hm
  rw [this.csSup_eq]

end OMA.R_oeis_a100593_R3
