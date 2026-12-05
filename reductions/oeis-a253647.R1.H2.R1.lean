import OMAReductions.R_oeis_a253647_R1

/-!
# Reduction oeis-a253647.R1.H2.R1: residue-class split of even suffixes

The parent asks that, for every even two-digit suffix `r` not divisible by `5`
whose first six powers pass the two-digit modular sieve, only finitely many
prefixes `q` keep all six higher-place digits of `(100q+r)^k` free of the
digit `0`. Even residues split into `r ≡ 0 (mod 4)` (H1) and `r ≡ 2 (mod 4)` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a253647_R1_H2_R1

/-- Even suffixes with `r ≡ 0 (mod 4)`. -/
def H1 : Prop :=
  ∀ r : ℕ, r < 100 → r % 2 = 0 → r % 4 = 0 → ¬ 5 ∣ r →
    (∀ k : ℕ, 1 ≤ k → k ≤ 6 → 10 ≤ r ^ k % 100 ∧ r ^ k % 10 ≠ 0) →
    Set.Finite {q : ℕ | ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      0 ∉ Nat.digits 10 ((100 * q + r) ^ k / 100)}

/-- Even suffixes with `r ≡ 2 (mod 4)`. -/
def H2 : Prop :=
  ∀ r : ℕ, r < 100 → r % 2 = 0 → r % 4 = 2 → ¬ 5 ∣ r →
    (∀ k : ℕ, 1 ≤ k → k ≤ 6 → 10 ≤ r ^ k % 100 ∧ r ^ k % 10 ≠ 0) →
    Set.Finite {q : ℕ | ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      0 ∉ Nat.digits 10 ((100 * q + r) ^ k / 100)}

theorem main : H1 → H2 → OMA.R_oeis_a253647_R1.H2 := by
  intro h1 h2 r hr evenr h5 hsieve
  have : r % 4 = 0 ∨ r % 4 = 2 := by omega
  rcases this with h0 | h2r
  · exact h1 r hr evenr h0 h5 hsieve
  · exact h2 r hr evenr h2r h5 hsieve

end OMA.R_oeis_a253647_R1_H2_R1
