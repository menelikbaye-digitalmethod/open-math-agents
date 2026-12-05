import Mathlib

/-!
# Measurable reconstruction from Hilbert basis coefficients

Paul Cahen, Christophe Garban and Avelio Sepúlveda,
*The critical Ising magnetization field can be reconstructed from its plus and minus interfaces*,
Lemma 2.6 in version 2.
https://arxiv.org/abs/2610.02064

The negative Sobolev space is represented as the continuous real dual of its
positive Sobolev Hilbert space. The reconstruction is the sum of the coordinate
values times the dual basis vectors and is measurable for the product σ-algebra.
The assertion is pointwise on the entire dual, so it applies to every random distribution.
-/

namespace OMA.S_arxiv_2610_02064

open InnerProductSpace

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace (StrongDual ℝ H)] [BorelSpace (StrongDual ℝ H)]
    (b : HilbertBasis ℕ ℝ H),
    Measurable (fun a : ℕ → ℝ => ∑' i, a i • toDual ℝ H (b i)) ∧
      ∀ φ : StrongDual ℝ H, (∑' i, φ (b i) • toDual ℝ H (b i)) = φ := by
  sorry

end OMA.S_arxiv_2610_02064
