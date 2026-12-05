import Mathlib

/-! # Fubini-Study form on weighted projective spaces
https://mathoverflow.net/questions/235832

Orbifold Darboux charts for the reduced form. Distinguish any one homogeneous
coordinate (by reordering); fix its phase to zero on the positive moment
level. The coordinates left over range over an open weighted ellipsoid.
The reduced form is specified by its pullback to these slices, since the
pullback under the quotient map is the restriction of the ambient form.
-/
namespace OMA.S_mo_235832
noncomputable section
abbrev V (n : ℕ) := Fin n → ℂ

def energy {n : ℕ} (b : Fin n → ℕ) (w : V n) : ℝ := ∑ i, (b i : ℝ) * Complex.normSq (w i)
def moment {n : ℕ} (a : ℕ) (b : Fin n → ℕ) (p : ℂ × V n) : ℝ := a * Complex.normSq p.1 + energy b p.2
def slice {n : ℕ} (a : ℕ) (b : Fin n → ℕ) (c : ℝ) (w : V n) : ℂ × V n :=
  (↑(Real.sqrt ((c - energy b w) / a)), w)
def rotate {n : ℕ} (a : ℕ) (b : Fin n → ℕ) (t : ℂ) (p : ℂ × V n) : ℂ × V n :=
  (t ^ a * p.1, fun i => t ^ b i * p.2 i)
def flat {n : ℕ} (u v : V n) : ℝ := ∑ i, ((star (u i)) * v i).im
def ambient {n : ℕ} (u v : ℂ × V n) : ℝ := ((star u.1) * v.1).im + flat u.2 v.2

theorem main : ∀ (n a : ℕ) (_ : 0 < n) (_ : 0 < a) (b : Fin n → ℕ) (_ : ∀ i, 0 < b i)
    (c : ℝ) (_ : 0 < c),
    (∀ p : ℂ × V n, moment a b p = c → p.1 ≠ 0 →
      ∃ (t : ℂ) (w : V n), ‖t‖ = 1 ∧ energy b w < c ∧ rotate a b t (slice a b c w) = p) ∧
    (∀ w : V n, energy b w < c → moment a b (slice a b c w) = c ∧
      ∀ u v : V n, ambient (fderiv ℝ (slice a b c) w u) (fderiv ℝ (slice a b c) w v) = flat u v) ∧
    (∀ (w w' : V n) (t : ℂ), energy b w < c → energy b w' < c → ‖t‖ = 1 →
      (rotate a b t (slice a b c w) = slice a b c w' ↔ t ^ a = 1 ∧ ∀ i, w' i = t ^ b i * w i)) := by sorry
end
end OMA.S_mo_235832
