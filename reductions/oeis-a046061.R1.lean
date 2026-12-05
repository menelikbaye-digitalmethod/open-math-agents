import OMAStatements.S_oeis_a046061

-- Reduction oeis-a046061.R1 of A046061: 6-multiperfect numbers.
-- Credit: @Need17Bread

namespace OMA.R_oeis_a046061_R1

/-- The largest prime factor of a 6-multiperfect number is uniformly bounded. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n, n ∈ OMA.S_oeis_a046061.multiperfect →
    ∀ p ∈ n.primeFactors, p ≤ B

/-- For each fixed prime bound, there are only finitely many such solutions. -/
def H2 : Prop :=
  ∀ B : ℕ, {n : ℕ | n ∈ OMA.S_oeis_a046061.multiperfect ∧
    ∀ p ∈ n.primeFactors, p ≤ B}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a046061.main := by
  intro hB hFin
  obtain ⟨B, hB⟩ := hB
  apply (hFin B).subset
  intro n hn
  exact ⟨hn, hB n hn⟩

end OMA.R_oeis_a046061_R1
