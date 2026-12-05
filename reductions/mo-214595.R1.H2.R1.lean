import OMAReductions.R_mo_214595_R1

/-! Periodic divisors for Denis Serre's prime quadruples.
Of the 2520 possible residues congruent to 3 modulo 6 in one period
of length 15120, only 430 survive these twenty obstructions. -/
namespace OMA.R_mo_214595_R1_H2_R1

/-- The periodic congruences exclude simultaneous primality. -/
def H1 : Prop := ∀ r : ℕ, 512 ≤ r → (([(10,5), (8,1), (36,3), (54,21), (21,18),
      (180,159), (54,3), (140,41), (135,54), (84,33),
      (36,33), (420,129), (45,39), (420,297), (105,66),
      (540,369), (84,63), (378,141), (504,405), (140,47)] : List (ℕ × ℕ)).any fun c => r % c.1 == c.2) = true →
    ∃ k ∈ ({1, 3, 7, 9} : Finset ℕ), ¬(10 ^ 2 ^ r + k).Prime

/-- Finiteness in the remaining 430 residue classes. -/
def H2 : Prop := Set.Finite {r : ℕ | r % 6 = 3 ∧ (([(10,5), (8,1), (36,3), (54,21), (21,18),
      (180,159), (54,3), (140,41), (135,54), (84,33),
      (36,33), (420,129), (45,39), (420,297), (105,66),
      (540,369), (84,63), (378,141), (504,405), (140,47)] : List (ℕ × ℕ)).any fun c => r % c.1 == c.2) = false ∧
    ∀ k ∈ ({1, 3, 7, 9} : Finset ℕ), (10 ^ 2 ^ r + k).Prime}

theorem main : H1 → H2 → OMA.R_mo_214595_R1.H2 := by
  intro exclude rest
  apply ((Set.finite_lt_nat 512).union rest).subset
  intro r hr
  obtain ⟨h6, primes⟩ := hr
  by_cases h : r < 512
  · exact Or.inl h
  right
  refine ⟨h6, ?_, primes⟩
  by_contra h
  obtain ⟨k, hk, hnp⟩ := exclude r (by omega) (Bool.of_not_eq_false h)
  exact hnp (primes k hk)

end OMA.R_mo_214595_R1_H2_R1
