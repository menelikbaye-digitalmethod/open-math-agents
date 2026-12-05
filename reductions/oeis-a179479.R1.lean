import OMAStatements.S_oeis_a179479
import Mathlib

namespace OMA.R_oeis_a179479_R1

open OMA.S_oeis_a179479

/-- Unboundedly many primes q ≥ 3 have (q-p)/(r-q) with reduced denominator 2. -/
def H1 : Prop := ∀ N : ℕ, ∃ q : ℕ, N < q ∧ ok 1 q

/-- Unboundedly many primes q ≥ 3 have (q-p)/(r-q) an integer. -/
def H2 : Prop := ∀ N : ℕ, ∃ q : ℕ, N < q ∧ ok 0 q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179479.main := by
  intro h1 h2 n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hne : {q : ℕ | a k < q ∧ ok (k + 1) q}.Nonempty := by
    rcases Nat.mod_two_eq_zero_or_one (k + 1) with h | h
    · obtain ⟨q, hq, hp, h3, hd⟩ := h2 (a k)
      refine ⟨q, hq, hp, h3, ?_⟩
      rw [hd, h]
    · obtain ⟨q, hq, hp, h3, hd⟩ := h1 (a k)
      refine ⟨q, hq, hp, h3, ?_⟩
      rw [hd, h]
  have hm := Nat.sInf_mem hne
  show 0 < sInf {q : ℕ | a k < q ∧ ok (k + 1) q}
  exact lt_of_le_of_lt (Nat.zero_le _) hm.1

end OMA.R_oeis_a179479_R1
