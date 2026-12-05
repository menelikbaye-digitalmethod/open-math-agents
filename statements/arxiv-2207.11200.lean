import Mathlib

/-!
# A Hankel determinant obstruction to a linear recurrence

Emily Evans and Russell Jay Hendel, *An Infinite 2-Dimensional Array
Associated With Electric Circuits*, Corollary 13.2 and its general
Hankel argument. https://arxiv.org/abs/2207.11200

If a sequence satisfies a homogeneous order-r recurrence with constant
coefficients, its Hankel determinants of size r+1 vanish at every
eligible starting index. In particular, the conjectured nonzero powers
of nine for the circuit-array numerators rule out every recurrence on
the diagonal starting at index two.
-/

namespace OMA.S_arxiv_2207_11200

def hankel {R : Type} (a : ℕ → R) (m r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i j => a (m + i.val + j.val)

def Recurs {R : Type} [CommRing R] (a : ℕ → R) (m r : ℕ) : Prop :=
  ∃ c : Fin r → R, ∀ t ≥ m, a (t + r) = ∑ j : Fin r, c j * a (t + j.val)

theorem main : ∀ (R : Type) [CommRing R] [IsDomain R], ∀ a : ℕ → R,
    (∀ m r : ℕ, Recurs a m r → (hankel a m r).det = 0) ∧
      ((∀ r : ℕ, 2 ≤ r → (hankel a 2 r).det ≠ 0) → ¬ ∃ r : ℕ, Recurs a 2 r) := by
  sorry

end OMA.S_arxiv_2207_11200
