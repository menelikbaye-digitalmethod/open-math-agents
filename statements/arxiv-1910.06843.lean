import Mathlib

/-!
# Conjugation of a partition assembled around a rectangle

Frank Sottile, Robert Williams, and Li Ying, *Galois Groups of Composed
Schubert Problems*, the conjugation identity preceding Lemma 1.3 in §1.2.
https://arxiv.org/abs/1910.06843

Attach the diagram of μ to the right of an a-by-d rectangle and that of α
below it. The conjugate is the d-by-a rectangle with the conjugate of α
attached to its right and the conjugate of μ below it.
-/

namespace OMA.S_arxiv_1910_06843

def withRectangle (a d : ℕ) (μ α : YoungDiagram) : Set (ℕ × ℕ) :=
  {p | (p.1 < a ∧ p.2 < d) ∨
    (d ≤ p.2 ∧ (p.1, p.2 - d) ∈ μ) ∨
    (a ≤ p.1 ∧ (p.1 - a, p.2) ∈ α)}

theorem main : ∀ (a d : ℕ) (μ α : YoungDiagram),
    (∀ p ∈ μ, p.1 < a) → (∀ p ∈ α, p.2 < d) →
    Prod.swap ⁻¹' withRectangle a d μ α =
      withRectangle d a α.transpose μ.transpose := by
  sorry

end OMA.S_arxiv_1910_06843
