import Mathlib

/-! # Variance under dilation around the mean
Source: https://arxiv.org/abs/2610.22550, Section 6.2.
Authors: Elena Goncharova, Nikolay Pogodaev, Maxim Staritsyn.
For a finite weighted distribution of total mass one, dilation about its
mean multiplies the variance by the square of the dilation factor. This is
the finite-support case of the variance identity, without the subsequent
controllability conclusion.
-/
namespace OMA.S_arxiv_2610_22550

noncomputable def mean {ι : Type*} [Fintype ι] (w x : ι → ℝ) : ℝ :=
  ∑ i, w i * x i

noncomputable def variance {ι : Type*} [Fintype ι] (w x : ι → ℝ) : ℝ :=
  ∑ i, w i * (x i - mean w x)^2

theorem main : ∀ {ι : Type*} [Fintype ι] (w x : ι → ℝ) (t : ℝ),
    (∑ i, w i) = 1 →
    variance w (fun i => mean w x + t * (x i - mean w x)) =
      t^2 * variance w x := by
  sorry

end OMA.S_arxiv_2610_22550