import OMAStatements.S_oeis_a218867

/-!
Translate the sum and difference clauses of A218867 into operations on indices
of cousin-prime pairs `(6a + 1, 6a + 5)`. The weights in the sum clause are
`1, 2, 3, 4, 6`. The difference clause asks for two indices separated by
`m` with the smaller index at most `m / 2`.
-- Credit: @perturbedmuffin
-/

namespace OMA.R_oeis_a218867_R2

open OMA.S_oeis_a218867

private theorem indexPrimes {a : ℕ} (ha : (6 * a + 1).Prime ∧ (6 * a + 5).Prime) :
    (6 * a + 5).Prime ∧ (6 * a + 5 - 4).Prime := by
  have h : 6 * a + 5 - 4 = 6 * a + 1 := by omega
  exact ⟨ha.2, h ▸ ha.1⟩

/-- Weighted sum representations for the five sum residues. The second clause
allows the exceptional starting prime `q = 3`. -/
def H1 : Prop :=
  let CousinIndex := fun a : ℕ => (6 * a + 1).Prime ∧ (6 * a + 5).Prime
  ∀ n : ℕ, 50000 < n → n ∉ ({50627, 61127, 66503} : Finset ℕ) → n % 6 ≠ 4 →
    (∃ a b : ℕ, CousinIndex a ∧ CousinIndex b ∧ a ≤ b ∧
      b + (1 + n % 6) * a = n / 6 - 1) ∨
    (∃ b : ℕ, CousinIndex b ∧ 6 * b + 5 + (1 + n % 6) * 3 = n)

/-- Bounded difference representations for inputs `n = 6m + 4`. -/
def H2 : Prop :=
  let CousinIndex := fun a : ℕ => (6 * a + 1).Prime ∧ (6 * a + 5).Prime
  ∀ m : ℕ, 8333 ≤ m → ∃ a : ℕ, CousinIndex a ∧ CousinIndex (a + m) ∧ 2 * a ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a218867.main := by
  intro hs hd n hn he
  by_cases hr : n % 6 = 4
  · obtain ⟨a, ha, hb, hab⟩ := hd (n / 6) (by omega)
    have hp := indexPrimes hb
    refine ⟨6 * (a + n / 6) + 5, 6 * a + 1, hp.1, ha.1, by omega, hp.2, ?_, ?_⟩
    · simpa only [show 6 * a + 1 + 4 = 6 * a + 5 by omega] using ha.2
    · rw [if_pos hr]
      exact ⟨by omega, by omega⟩
  · rcases hs n hn he hr with ⟨a, b, ha, hb, hab, hsum⟩ | ⟨b, hb, hsum⟩
    · have hp := indexPrimes hb
      refine ⟨6 * b + 5, 6 * a + 1, hp.1, ha.1, by omega, hp.2, ?_, ?_⟩
      · simpa only [show 6 * a + 1 + 4 = 6 * a + 5 by omega] using ha.2
      · rw [if_neg hr]
        have hrem : n % 6 < 6 := Nat.mod_lt n (by decide)
        interval_cases h : n % 6 <;> omega
    · have hp := indexPrimes hb
      refine ⟨6 * b + 5, 3, hp.1, by decide, by omega, hp.2, by decide, ?_⟩
      rwa [if_neg hr]

end OMA.R_oeis_a218867_R2
