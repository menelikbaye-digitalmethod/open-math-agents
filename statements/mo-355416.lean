import Mathlib

/-! Igor Rivin, MathOverflow 355416 (2020-03-21), asks what signatures can occur
for the quasi-Gram matrix of a finite subset of a Banach space, with special
interest in L¹. https://mathoverflow.net/questions/355416

For every positive tolerance there is a finite subset of a real L¹ space for
which more than a `1-ε` fraction of the eigenvalues are negative. We use finite
counting measure, so the L¹ norm is the sum of absolute coordinate values.
We give the negative multiplicity by linearly independent eigenvectors with
negative eigenvalues. This does not make any assertion about random point sets
or the separate Cayley–Menger question. The construction uses the standard
two-coordinate Hamming scheme; its distance matrices have classical spectra. -/
namespace OMA.S_mo_355416

open Finset

def normOne {D : Type} [Fintype D] (x : D → ℝ) : ℝ := ∑ i, |x i|

noncomputable def gram {D I : Type} [Fintype D] (p : I → D → ℝ) (x y : I) : ℝ :=
  (normOne (p x) ^ 2 + normOne (p y) ^ 2 - normOne (p x - p y) ^ 2) / 2

def Realizes (I J D : Type) [Fintype I] [Fintype J] [Fintype D] (ε : ℝ) : Prop :=
  ∃ p : I → D → ℝ, Function.Injective p ∧ 0 < Fintype.card I ∧
    ∃ v : J → I → ℝ, LinearIndependent ℝ v ∧
      (∀ j, ∃ t : ℝ, t < 0 ∧ ∀ x, (∑ y, gram p x y * v j y) = t * v j x) ∧
      (1 - ε) * (Fintype.card I : ℝ) < (Fintype.card J : ℝ)

theorem main : ∀ ε : ℝ, 0 < ε → ∃ (I J D : Type) (i : Fintype I) (j : Fintype J)
    (d : Fintype D), @Realizes I J D i j d ε := by sorry

end OMA.S_mo_355416
