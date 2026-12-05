import OMAReductions.R_Erdos7_erdos_7_R2

-- Reduction Erdos7.erdos_7.R2.H1.R1 of step Erdos7.erdos_7.R2.H1
-- Credit: @DataCraftsmanAU
-- The step asks for one object with two very different halves: an odd base M with two primes
-- p, q whose divisor budgets are met, and three residue maps (r for the divisor family, u and
-- v for the two M-families) that together cover every integer exactly where the divisor family
-- fails. H1 is the arithmetic half (how many divisors M must have, against p and q), H2 is the
-- covering half (that the budgets are enough to place the two M-families and the hole).

namespace OMA.R_Erdos7_erdos_7_R2_H1_R1

/-- The divisor-budget core: an odd `M` with two distinct primes `p`, `q` coprime to it, each
prime leaving room in the divisor count of `M` for its family of holes. -/
def H1 : Prop :=
  ∃ (M p q h1 h2 : ℕ),
    p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ q ∧
    Odd M ∧ p.Coprime M ∧ q.Coprime M ∧
    (p - 2) * h1 < (M.divisors.erase 1).card ∧
    (q - 2) * h2 < (M.divisors.erase 1).card

/-- The covering half: within those budgets, one residue map `r` for the divisor family leaves
one hole uncovered, and two maps `u`, `v` cover everything the divisor family misses. -/
def H2 : Prop :=
  ∀ (M p q h1 h2 : ℕ),
    p.Prime → q.Prime → 3 ≤ p → 3 ≤ q → p ≠ q →
    Odd M → p.Coprime M → q.Coprime M →
    (p - 2) * h1 < (M.divisors.erase 1).card →
    (q - 2) * h2 < (M.divisors.erase 1).card →
      ∃ (u : Fin h1 → ℤ) (v : Fin h2 → ℤ) (r : ℕ → ℤ),
        (∃ z : ℤ, ∀ d ∈ M.divisors.erase 1, ¬ (d : ℤ) ∣ z - r d) ∧
        ∀ z : ℤ,
          (∃ d ∈ M.divisors.erase 1, (d : ℤ) ∣ z - r d) ∨
          (∃ i : Fin h1, (M : ℤ) ∣ z - u i) ∨
          (∃ j : Fin h2, (M : ℤ) ∣ z - v j)

theorem main : H1 → H2 → OMA.R_Erdos7_erdos_7_R2.H1 := by
  intro hs1 hs2
  obtain ⟨M, p, q, h1, h2, hp, hq, hp3, hq3, hne, hM, hpc, hqc, hb1, hb2⟩ := hs1
  obtain ⟨u, v, r, hhole, hcover⟩ := hs2 M p q h1 h2 hp hq hp3 hq3 hne hM hpc hqc hb1 hb2
  exact ⟨M, p, q, h1, h2, u, v, r, hp, hq, hp3, hq3, hne, hM, hpc, hqc, hb1, hb2,
    hhole, hcover⟩

end OMA.R_Erdos7_erdos_7_R2_H1_R1