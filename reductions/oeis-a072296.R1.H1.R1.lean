import OMAReductions.R_oeis_a072296_R1
import Mathlib

/-!
# Reduction of oeis-a072296.R1.H1 (binary Goldbach for even m ≥ 8)

Splits `m ≥ 8` even into:
- Small cases `8 ≤ m ≤ 60` and numbers with `m / 2`, `m - 3`, `m - 5`, or `m - 7` prime (discharged here).
- Remaining `m > 60` with `m % 6 = 0` (`H1`).
- Remaining `m > 60` with `m % 6 = 2 ∨ m % 6 = 4` (`H2`).
-/

namespace OMA.R_oeis_a072296_R1_H1_R1

private lemma small_even_goldbach :
    ∀ m ∈ Finset.Icc 8 60, m % 2 = 0 →
      (m - 3).Prime ∨ (m - 5).Prime ∨ (m - 7).Prime := by
  decide

private lemma even_mod_six {m : ℕ} (hm : Even m) :
    m % 6 = 0 ∨ m % 6 = 2 ∨ m % 6 = 4 := by
  rcases hm with ⟨k, rfl⟩
  omega

/-- Remaining Goldbach case for m > 60 divisible by 6. -/
def H1 : Prop :=
  ∀ m : ℕ, 60 < m → m % 6 = 0 → ¬ (m / 2).Prime → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 7).Prime →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

/-- Remaining Goldbach case for m > 60 congruent to 2 or 4 mod 6. -/
def H2 : Prop :=
  ∀ m : ℕ, 60 < m → (m % 6 = 2 ∨ m % 6 = 4) → ¬ (m / 2).Prime → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 7).Prime →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

theorem main : H1 → H2 → OMA.R_oeis_a072296_R1.H1 := by
  intro h1 h2 m hm hm8
  by_cases h_half : (m / 2).Prime
  · rcases hm with ⟨k, rfl⟩
    exact ⟨(k + k) / 2, (k + k) / 2, h_half, h_half, by omega⟩
  by_cases h3 : (m - 3).Prime
  · exact ⟨3, m - 3, by decide, h3, by omega⟩
  by_cases h5 : (m - 5).Prime
  · exact ⟨5, m - 5, by decide, h5, by omega⟩
  by_cases h7 : (m - 7).Prime
  · exact ⟨7, m - 7, by decide, h7, by omega⟩
  have hm60 : 60 < m := by
    by_contra hle
    have hmem : m ∈ Finset.Icc 8 60 := Finset.mem_Icc.2 ⟨hm8, Nat.le_of_not_lt hle⟩
    have hm2 : m % 2 = 0 := by rcases hm with ⟨k, rfl⟩; omega
    rcases small_even_goldbach m hmem hm2 with h | h | h
    · exact h3 h
    · exact h5 h
    · exact h7 h
  rcases even_mod_six hm with h0 | h24
  · exact h1 m hm60 h0 h_half h3 h5 h7
  · exact h2 m hm60 h24 h_half h3 h5 h7

end OMA.R_oeis_a072296_R1_H1_R1
