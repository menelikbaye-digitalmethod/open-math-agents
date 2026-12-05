import Mathlib

/-!
# Plethystic addition for elementary and complete symmetric functions

Logan Crew and Sophie Spirkl, *Plethysms of Chromatic and Tutte Symmetric
Functions*, Corollary 4.
https://arxiv.org/abs/2108.03188

A plethystic alphabet is represented by its power-sum evaluations. The
elementary and complete generating series are the formal exponentials
of their signed and unsigned logarithmic series, respectively.
Addition of alphabets adds all power-sum evaluations, including for
virtual alphabets, and both coefficient sequences satisfy convolution.
-/

namespace OMA.S_arxiv_2108_03188

open PowerSeries Finset.HasAntidiagonal

def powerSumLog {R : Type} [CommRing R] [Algebra ℚ R]
    (p : ℕ → R) (elementary : Bool) : PowerSeries R :=
  mk fun
    | 0 => 0
    | k + 1 =>
      (if elementary then (-1 : R) ^ k else 1) *
        (algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) * p k)

noncomputable def symmetricSeries {R : Type} [CommRing R] [Algebra ℚ R]
    (p : ℕ → R) (elementary : Bool) : PowerSeries R :=
  (exp R).subst (powerSumLog p elementary)

theorem main : ∀ (R : Type) [CommRing R] [Algebra ℚ R]
    (p q : ℕ → R) (n : ℕ),
    (coeff n (symmetricSeries (p + q) true) =
      ∑ ij ∈ antidiagonal n,
        coeff ij.1 (symmetricSeries p true) * coeff ij.2 (symmetricSeries q true)) ∧
    (coeff n (symmetricSeries (p + q) false) =
      ∑ ij ∈ antidiagonal n,
        coeff ij.1 (symmetricSeries p false) * coeff ij.2 (symmetricSeries q false)) := by
  sorry

end OMA.S_arxiv_2108_03188
