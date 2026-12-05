import OMAReductions.R_oeis_a253647_R1

/-!
# Reduction oeis-a253647.R1.H3.R1: residue-class split of odd suffixes

The parent asks that, for every odd two-digit suffix `r` not divisible by `5`
whose first six powers pass the two-digit modular sieve, only finitely many
prefixes `q` keep all six higher-place digits of `(100q+r)^k` free of the
digit `0`. Odd residues split into `r ≡ 1 (mod 4)` (H1) and `r ≡ 3 (mod 4)` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a253647_R1_H3_R1

/-- Odd suffixes with `r ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ r : ℕ, r < 100 → r % 2 = 1 → r % 4 = 1 → ¬ 5 ∣ r →
    (∀ k : ℕ, 1 ≤ k → k ≤ 6 → 10 ≤ r ^ k % 100 ∧ r ^ k % 10 ≠ 0) →
    Set.Finite {q : ℕ | ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      0 ∉ Nat.digits 10 ((100 * q + r) ^ k / 100)}

/-- Odd suffixes with `r ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ r : ℕ, r < 100 → r % 2 = 1 → r % 4 = 3 → ¬ 5 ∣ r →
    (∀ k : ℕ, 1 ≤ k → k ≤ 6 → 10 ≤ r ^ k % 100 ∧ r ^ k % 10 ≠ 0) →
    Set.Finite {q : ℕ | ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      0 ∉ Nat.digits 10 ((100 * q + r) ^ k / 100)}

theorem main : H1 → H2 → OMA.R_oeis_a253647_R1.H3 := by
  intro h1 h2 r hr oddr h5 hsieve
  have : r % 4 = 1 ∨ r % 4 = 3 := by omega
  rcases this with h1r | h3r
  · exact h1 r hr oddr h1r h5 hsieve
  · exact h2 r hr oddr h3r h5 hsieve

end OMA.R_oeis_a253647_R1_H3_R1
