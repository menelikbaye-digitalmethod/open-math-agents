import OMAReductions.R_oeis_a036937_R1

-- Reduction oeis-a036937.R1.H2.R1 of step oeis-a036937.R1.H2
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a036937_R1_H2_R1

open scoped Classical

-- A lower bound for the number of prime powers with the allowed digits.
def H1 : Prop := ∀ n : ℕ, 100 < n →
  let A := (Finset.range (10 ^ n)).filter fun m =>
    (Nat.digits 10 m).length = n ∧ ∀ d ∈ Nat.digits 10 m, d = 2 ∨ d = 3
  2 ^ ((n + 2) / 3) + 4 * n * 10 ^ ((n + 4) / 5) <
    (A.filter fun m => ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ p ^ k = m).card

-- The two terms bound cubes and higher odd powers, respectively. Even powers
-- have a square last digit, which is excluded. For cubes, the suffix map is
-- injective on prime bases below 10^ceil(n/3), by cubing in the unit group.
def H2 : Prop := ∀ n : ℕ, 100 < n →
  let A := (Finset.range (10 ^ n)).filter fun m =>
    (Nat.digits 10 m).length = n ∧ ∀ d ∈ Nat.digits 10 m, d = 2 ∨ d = 3
  (A.filter fun m => ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = m).card ≤
    2 ^ ((n + 2) / 3) + 4 * n * 10 ^ ((n + 4) / 5)

theorem main : H1 → H2 → OMA.R_oeis_a036937_R1.H2 := by
  intro hLower hUpper n hn
  let A := (Finset.range (10 ^ n)).filter fun m =>
    (Nat.digits 10 m).length = n ∧ ∀ d ∈ Nat.digits 10 m, d = 2 ∨ d = 3
  let S := A.filter fun m => ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ p ^ k = m
  let T := A.filter fun m => ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = m
  have hSize : T.card < S.card := (hUpper n hn).trans_lt (hLower n hn)
  obtain ⟨m, hm, hmNotProper⟩ := Finset.exists_mem_notMem_of_card_lt_card hSize
  obtain ⟨hmA, p, k, hp, hk, hpm⟩ := Finset.mem_filter.mp hm
  have hkOne : k = 1 := by
    by_contra hkNe
    exact hmNotProper (Finset.mem_filter.mpr ⟨hmA, p, k, hp, by omega, hpm⟩)
  have hEq : p = m := by simpa [hkOne] using hpm
  exact ⟨m, hEq ▸ hp, (Finset.mem_filter.mp hmA).2⟩

end OMA.R_oeis_a036937_R1_H2_R1
