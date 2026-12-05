import Mathlib

/-!
# Holomorphic functions of polynomial growth on a linear algebraic group

Sergei Akbarov, https://mathoverflow.net/questions/428421.
A closed algebraic subgroup of GL is cut out inside GL by equations in the
matrix entries (denominators that are powers of the determinant can be cleared).
On the resulting smooth embedded complex submanifold, holomorphic functions
are precisely those admitting a local holomorphic extension to the ambient
matrix space at every point. The growth estimate uses the sum of the absolute
values of all entries, as in the question.
-/

namespace OMA.S_mo_428421

noncomputable section

abbrev Idx (n : ℕ) := Fin n × Fin n
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev GLmat (n : ℕ) := (Mat n)ˣ
abbrev Poly (n : ℕ) := MvPolynomial (Idx n) ℂ

def entries {n : ℕ} (x : GLmat n) (ij : Idx n) : ℂ :=
  (x : Mat n) ij.1 ij.2

def algebraic {n : ℕ} (G : Subgroup (GLmat n)) : Prop :=
  ∃ equations : Set (Poly n), ∀ x : GLmat n,
    x ∈ G ↔ ∀ p ∈ equations, MvPolynomial.eval (entries x) p = 0

def holomorphic {n : ℕ} {G : Subgroup (GLmat n)} (f : G → ℂ) : Prop :=
  ∀ x : G, ∃ U : Set (Idx n → ℂ), IsOpen U ∧ entries x.val ∈ U ∧
    ∃ F : (Idx n → ℂ) → ℂ, AnalyticOnNhd ℂ F U ∧
      ∀ y : G, entries y.val ∈ U → f y = F (entries y.val)

def entryNorm {n : ℕ} (x : GLmat n) : ℝ :=
  ∑ ij : Idx n, ‖entries x ij‖

def polynomialGrowth {n : ℕ} {G : Subgroup (GLmat n)} (f : G → ℂ) : Prop :=
  ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : G,
    ‖f x‖ ≤ C * max (entryNorm x.val) (entryNorm x.val⁻¹) ^ N

/-- Every holomorphic function of polynomial growth is a polynomial in the
matrix entries divided by a fixed power of the determinant. -/
theorem main : ∀ (n : ℕ) (G : Subgroup (GLmat n)), algebraic G →
    ∀ f : G → ℂ, holomorphic f → polynomialGrowth f →
      ∃ (q : Poly n) (k : ℕ), ∀ x : G,
        f x = MvPolynomial.eval (entries x.val) q / (x.val : Mat n).det ^ k := by
  sorry

end

end OMA.S_mo_428421
