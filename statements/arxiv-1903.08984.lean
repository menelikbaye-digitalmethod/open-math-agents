import Mathlib

/-!
# A uniform linear system on n(n-1)+2 points with transversal and 2-packing numbers n+1

Source: https://arxiv.org/abs/1903.08984, Proposition 3.1, Proposition 3.2 and Theorem 3.2
(Carlos A. Alfaro, G. Araujo-Pardo, C. Rubio-Montiel and Adrián Vázquez-Ávila, "On transversal
and 2-packing numbers in uniform linear systems")

A linear system is a pair (P, L) of a finite set P of points and a family L of subsets of P
(lines) such that two distinct lines share at most one point. A transversal is a set of points
meeting every line, and τ is the least size of a transversal. A 2-packing is a set of lines no
three of which pass through a common point, and ν₂ is the largest size of a 2-packing.

For odd n ≥ 3 the paper builds the system C_{n,n+1} on the cyclic group Z_n (its example of a
group of odd order): the points are the pairs (h, g) with g ≠ 0 together with two extra points
p and q; the lines are the n - 1 rows L_g (g ≠ 0), the n lines l^p_g (column g plus p) and the n
lines l^q_g (the points (h, h + g) plus q). The paper proves that this is a linear system with
τ = n + 1 (Proposition 3.1) and ν₂ = n + 1 (Proposition 3.2), which together are the equality of
Theorem 3.2. That is what is stated here, for every odd n ≥ 3.

Modelling notes: the ambient type of points is (Z_n × Z_n) ⊕ Bool, where the left summand is
the grid, `Sum.inr false` is p and `Sum.inr true` is q; the ground set `points` keeps only the
grid points with second coordinate nonzero. Transversals are finite subsets of the ground set
and 2-packings are finite sets of lines; the two numbers are expressed with `IsLeast` and
`IsGreatest` over the sizes. The remark of Theorem 3.2 about the smallest possible number of
lines, and the open problem of the paper (which linear systems satisfy τ ≤ λ ν₂), are not part
of this statement.
-/

namespace OMA.S_arxiv_1903_08984

/-- Ambient type of points: grid pairs, and the two extra points p (`Sum.inr false`) and
q (`Sum.inr true`). -/
abbrev Pt (n : ℕ) : Type := (ZMod n × ZMod n) ⊕ Bool

/-- The ground set of C_{n,n+1}: the grid points (h, g) with g ≠ 0, and the points p and q. -/
def points (n : ℕ) : Set (Pt n) := {x | ∀ h g : ZMod n, x = Sum.inl (h, g) → g ≠ 0}

/-- The row L_g = {(h, g) : h in Z_n}. -/
def lineL (n : ℕ) (g : ZMod n) : Set (Pt n) := {x | ∃ h : ZMod n, x = Sum.inl (h, g)}

/-- The line l^p_g = {(g, h) : h ≠ 0} together with p. -/
def lineP (n : ℕ) (g : ZMod n) : Set (Pt n) :=
  {x | x = Sum.inr false ∨ ∃ h : ZMod n, h ≠ 0 ∧ x = Sum.inl (g, h)}

/-- The line l^q_g = {(h, h + g) : h + g ≠ 0} together with q. -/
def lineQ (n : ℕ) (g : ZMod n) : Set (Pt n) :=
  {x | x = Sum.inr true ∨ ∃ h : ZMod n, h + g ≠ 0 ∧ x = Sum.inl (h, h + g)}

/-- The lines of C_{n,n+1}: the rows L_g with g ≠ 0, and all the lines l^p_g and l^q_g. -/
def lines (n : ℕ) : Set (Set (Pt n)) :=
  {l | (∃ g : ZMod n, g ≠ 0 ∧ l = lineL n g) ∨ (∃ g : ZMod n, l = lineP n g) ∨
    ∃ g : ZMod n, l = lineQ n g}

/-- A transversal: a finite set of points of the ground set that meets every line. -/
def IsTransversal (n : ℕ) (T : Finset (Pt n)) : Prop :=
  (↑T : Set (Pt n)) ⊆ points n ∧ ∀ l ∈ lines n, ∃ x ∈ T, x ∈ l

/-- A 2-packing: a finite set of lines such that no point lies on three distinct lines of it. -/
def IsTwoPacking (n : ℕ) (R : Finset (Set (Pt n))) : Prop :=
  (↑R : Set (Set (Pt n))) ⊆ lines n ∧
    ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a ≠ b → a ≠ c → b ≠ c → ∀ x, ¬ (x ∈ a ∧ x ∈ b ∧ x ∈ c)

theorem main : ∀ n : ℕ, Odd n → 3 ≤ n →
    ((∀ l ∈ lines n, l ⊆ points n) ∧
      ∀ l ∈ lines n, ∀ l' ∈ lines n, l ≠ l' → ∀ x ∈ l ∩ l', ∀ y ∈ l ∩ l', x = y) ∧
    IsLeast {m : ℕ | ∃ T : Finset (Pt n), IsTransversal n T ∧ T.card = m} (n + 1) ∧
    IsGreatest {m : ℕ | ∃ R : Finset (Set (Pt n)), IsTwoPacking n R ∧ R.card = m} (n + 1) := by
  sorry

end OMA.S_arxiv_1903_08984
