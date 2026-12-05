import Mathlib

/-!
# A non-affine intersection of a Springer fibre with a Schubert cell

Source: https://mathoverflow.net/questions/191946
Credit: @romechenko

Choose a basis adapted to the reference flag. Then the nilpotent
operator preserving that flag is strictly upper triangular. The
column-echelon representatives of Schubert cells are described in
Tymoczko, Proposition 2.1 (https://arxiv.org/abs/1606.02760).

For a counterexample, use zero-based indices, take `Y = E₁₂` and
`w = (1, 3, 0, 2)` in one-line notation. The four columns in its
Schubert chart are `e₁+a e₀, e₃+b e₀+c e₂, e₀, e₂`. The image
under Y of the second column is `c e₁`, which belongs to the span of
the first two columns exactly when `a * c = 0`. The other flag
conditions hold automatically. This gives two intersecting affine
planes, a reducible variety.
-/

namespace OMA.S_mo_191946

def StrictlyUpper {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j, j ≤ i → A i j = 0

def FreeSlot {n : ℕ} (w : Equiv.Perm (Fin n)) :=
  {ij : Fin n × Fin n // ij.1 < w ij.2 ∧ ij.2 < w.symm ij.1}

def echelonMatrix {n : ℕ} (w : Equiv.Perm (Fin n)) (x : FreeSlot w → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if h : i < w j ∧ j < w.symm i then x ⟨(i, j), h⟩
    else if i = w j then 1 else 0

def springerIntersection {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (w : Equiv.Perm (Fin n)) : Set (FreeSlot w → ℂ) :=
  {x | ∃ U : Matrix (Fin n) (Fin n) ℂ,
    StrictlyUpper U ∧ Y * echelonMatrix w x = echelonMatrix w x * U}

def IsAffineSpace {ι : Type} (S : Set (ι → ℂ)) : Prop :=
  ∃ (d : ℕ) (f : Fin d → MvPolynomial ι ℂ) (g : ι → MvPolynomial (Fin d) ℂ),
    let toAffine := fun (x : ι → ℂ) i => MvPolynomial.eval x (f i)
    let fromAffine := fun (y : Fin d → ℂ) i => MvPolynomial.eval y (g i)
    (∀ x ∈ S, fromAffine (toAffine x) = x) ∧
    (∀ y, fromAffine y ∈ S ∧ toAffine (fromAffine y) = y)

theorem main :
    ∃ (n : ℕ) (Y : Matrix (Fin n) (Fin n) ℂ) (w : Equiv.Perm (Fin n)),
      StrictlyUpper Y ∧ (springerIntersection Y w).Nonempty ∧
      ¬ IsAffineSpace (springerIntersection Y w) := by
  sorry

end OMA.S_mo_191946
