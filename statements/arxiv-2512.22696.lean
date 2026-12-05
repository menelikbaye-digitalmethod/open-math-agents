import Mathlib

/-!
# Tiling triangles with 2π/3 angles

Source: https://arxiv.org/abs/2512.22696
Authors: Yan X Zhang

Conjecture 2 in Section 3.1 describes the possible numbers of congruent
tiles for the equilateral triangle. Coordinates are taken in a unit basis
whose two vectors meet at π/3. Thus the squared length of (x,y) is
x² + xy + y². The tile has the angle 2π/3 opposite the side of length c.
-/

namespace OMA.S_arxiv_2512_22696

abbrev Point := ℝ × ℝ

def lengthSq (p : Point) : ℝ := p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2

structure Triangle where
  o : Point
  u : Point
  v : Point

def Triangle.at (T : Triangle) (s t : ℝ) : Point :=
  (T.o.1 + s * T.u.1 + t * T.v.1, T.o.2 + s * T.u.2 + t * T.v.2)

def Triangle.closed (T : Triangle) (p : Point) : Prop :=
  ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ T.at s t = p

def Triangle.inside (T : Triangle) (p : Point) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧ T.at s t = p

def Triangle.IsTile (a b c : ℕ) (T : Triangle) : Prop :=
  lengthSq T.u = (a : ℝ)^2 ∧ lengthSq T.v = (b : ℝ)^2 ∧
    lengthSq (T.u.1 - T.v.1, T.u.2 - T.v.2) = (c : ℝ)^2

def equilateral (L : ℝ) : Triangle := ⟨(0, 0), (L, 0), (0, L)⟩

def Tiled (a b c N : ℕ) (L : ℝ) : Prop :=
  ∃ T : Fin N → Triangle,
    (∀ i, (T i).IsTile a b c) ∧
    (∀ p, (equilateral L).closed p ↔ ∃ i, (T i).closed p) ∧
    ∀ i j p, (T i).inside p → (T j).inside p → i = j

/-- At least one angle is not a rational multiple of π. The third angle is 2π/3. -/
def Incommensurable (a b c : ℕ) : Prop :=
  ¬ ∃ q r : ℚ,
    Real.arccos (((b : ℝ)^2 + c^2 - a^2) / (2 * b * c)) = (q : ℝ) * Real.pi ∧
    Real.arccos (((a : ℝ)^2 + c^2 - b^2) / (2 * a * c)) = (r : ℝ) * Real.pi

def threshold (a b c : ℕ) : ℕ :=
  3 * ((c^2 - a - b + a*b - 1) / (a*b))

theorem main : ∀ (a b c N : ℕ), 0 < a → 0 < b → 0 < c →
    Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c →
    c^2 = a^2 + b^2 + a*b → Incommensurable a b c →
    ((∃ L : ℝ, 0 < L ∧ Tiled a b c N L) ↔
      ∃ m : ℕ, threshold a b c ≤ m ∧ N = m^2 * a * b) := by
  sorry

end OMA.S_arxiv_2512_22696
