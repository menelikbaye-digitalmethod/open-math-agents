import OMAStatements.S_oeis_a284919

/-! Reduction of A284919 (positive terms other than 6 are coprime to 3) to the finite range E at most 900 and the open tail for multiples of 6 with k greater than 150. -/
-- Credit: @gblacher2
-- Origin: handover/unsubmitted/e4 (tail strengthened and revalidated with Gemini 4 Neon)

open OMA.S_oeis_a284919

namespace OMA.R_oeis_a284919_R1

/-- The finite range. -/
def H1 : Prop := ∀ E : ℕ, E ≤ 900 → InSeq E → 0 < E → E ≠ 6 → Nat.Coprime E 3

/-- The open tail, reduced to multiples of 6 above 900. -/
def H2 : Prop := ∀ k : ℕ, 150 < k → ∃ p : ℕ, p.Prime ∧ p < 6 * k ∧ (6 * k - p).Prime ∧ (6 * k + p).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284919.main := by
  intro h1 h2 E hIn hpos h6
  rcases Nat.lt_or_ge 900 E with h | h
  · by_cases h3 : 3 ∣ E
    · rcases hIn with ⟨⟨m, hm⟩, hno⟩
      have h6d : 6 ∣ E := by omega
      rcases h6d with ⟨k, rfl⟩
      exact False.elim (hno (h2 k (by omega)))
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num)]
      exact h3
  · exact h1 E h hIn hpos h6

end OMA.R_oeis_a284919_R1
