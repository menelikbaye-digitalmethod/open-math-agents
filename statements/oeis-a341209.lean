import Mathlib

namespace OMA.S_oeis_a341209

/-- The endpoints of each side are both included, giving L+1 coordinate values. -/
abbrev Point (L d : ℕ) := Fin d → Fin (L+1)

/-- GCD of the absolute coordinate displacements. GCD one is precisely the
primitive lattice displacement condition for line of sight. -/
def separation {L d : ℕ} (p q : Point L d) : ℕ :=
  Finset.univ.gcd fun i => Nat.dist (p i).val (q i).val

def label {L d : ℕ} (p : Point L d) : ℕ :=
  (Finset.univ.filter fun q : Point L d => separation p q = 1).card

def distinctLabels (L d : ℕ) : ℕ := (Finset.univ.image (@label L d)).card

theorem main : ∀ (n : ℕ), (0 < n) →
    distinctLabels 7 (n+1) = (n^3+6*n^2+17*n+6)/6 ∧
    distinctLabels 11 (n+1) = (n^3+6*n^2+17*n+6)/6 := by
  sorry

end OMA.S_oeis_a341209
