import Mathlib

/-!
# Real orthogonal conjugation of a complex orthogonal matrix

Victor asks for a concrete smaller class meeting every real orthogonal conjugacy
orbit in the complex orthogonal group, also allowing an indefinite real form.
Source: https://mathoverflow.net/questions/184406/

Our class requires the real columns to be pairwise orthogonal, and separately
the imaginary columns to be pairwise orthogonal. Conjugation is simultaneous
on both sides. In signature (p,q), a block-diagonal real change of basis in
O(p) × O(q) preserves the signature matrix as well as the ordinary inner
product. It gives the corresponding orthogonality within each sign block.
A subsequent diagonal sign change puts all off-diagonal entries of any
selected row in the fixed half-plane with positive real part, together with
the nonnegative imaginary ray. This works also in dimension two.
Such block-diagonal changes also commute with the diagonal identification
of the complexified signature form with the standard complex form.

The last assertion gives a complex orthogonal matrix outside the class in
each dimension at least three, so the restriction on representatives is genuine.
-/

namespace OMA.S_mo_184406

open Matrix

abbrev Sq (ι : Type*) (K : Type*) := Matrix ι ι K

def columnGram {ι : Type*} [Fintype ι] (A : Sq ι ℝ) : Sq ι ℝ := Aᵀ * A

def conjugate {ι : Type*} [Fintype ι] (T : Sq ι ℝ) (Q : Sq ι ℂ) : Sq ι ℂ :=
  (Tᵀ.map Complex.ofReal) * Q * T.map Complex.ofReal

def normal {ι : Type*} [Fintype ι] (S : Sq ι ℂ) : Prop :=
  (columnGram (S.map Complex.re)).IsDiag ∧ (columnGram (S.map Complex.im)).IsDiag

def normalBlocks {ι κ : Type*} [Fintype ι] [Fintype κ] (S : Sq (ι ⊕ κ) ℂ) : Prop :=
  let G := columnGram (S.map Complex.re)
  let H := columnGram (S.map Complex.im)
  G.toBlocks₁₁.IsDiag ∧ G.toBlocks₂₂.IsDiag ∧ H.toBlocks₁₁.IsDiag ∧ H.toBlocks₂₂.IsDiag

/-- The nonnegative representative of a pair of opposite complex numbers. -/
def rightHalf (z : ℂ) : Prop := 0 < z.re ∨ z.re = 0 ∧ 0 ≤ z.im

/-- Any one row can have all its off-diagonal signs fixed at the same time. -/
def rowOriented {ι : Type*} (a : Option ι) (S : Sq ι ℂ) : Prop :=
  ∀ i ∈ a, ∀ j, i ≠ j → rightHalf (S i j)

def signature (p q : ℕ) : Sq (Fin p ⊕ Fin q) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

theorem main :
    (∀ n (a : Option (Fin n)) (Q : Sq (Fin n) ℂ), Qᵀ * Q = 1 →
      ∃ T : Sq (Fin n) ℝ, Tᵀ * T = 1 ∧ T * Tᵀ = 1 ∧
        (conjugate T Q)ᵀ * conjugate T Q = 1 ∧
        normal (conjugate T Q) ∧ rowOriented a (conjugate T Q)) ∧
    (∀ p q (a : Option (Fin p ⊕ Fin q)) (Q : Sq (Fin p ⊕ Fin q) ℂ), Qᵀ * Q = 1 →
      ∃ T : Sq (Fin p ⊕ Fin q) ℝ, Tᵀ * T = 1 ∧ T * Tᵀ = 1 ∧
        Tᵀ * signature p q * T = signature p q ∧
        (conjugate T Q)ᵀ * conjugate T Q = 1 ∧
        normalBlocks (conjugate T Q) ∧ rowOriented a (conjugate T Q)) ∧
    (∀ r : ℕ, ∃ Q : Sq (Fin 3 ⊕ Fin r) ℂ, Qᵀ * Q = 1 ∧ ¬ normal Q) := by
  sorry

end OMA.S_mo_184406
