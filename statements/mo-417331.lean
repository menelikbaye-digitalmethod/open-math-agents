import Mathlib
/-! # Structure of the inverse of a Fredholm integral operator of the second kind
https://mathoverflow.net/questions/417331

We use the tensor cosine-series realization of kernels on the unit square.
A kernel is stored by its partial cosine coefficients: `r i` is the coefficient
in the first variable (a function of the second), and `c j` the coefficient in
the second. The two weighted Parseval sums are the Neumann form-domain
characterization of ordinary H¹ on the square (no boundary condition).
-/
namespace OMA.S_mo_417331
open MeasureTheory
noncomputable abbrev μ := volume.restrict (Set.Icc (0 : ℝ) 1)
noncomputable abbrev H := Lp ℝ 2 μ
noncomputable def mode (i : ℕ) (x : ℝ) : ℝ :=
  if i = 0 then 1 else Real.sqrt 2 * Real.cos (i * Real.pi * x)
def energy (s : ℕ → H) : Prop :=
  Summable (fun i : ℕ => (1 + (i : ℝ)^2) * ‖s i‖^2)
noncomputable def kernelOf (b : HilbertBasis ℕ ℝ H) (r c : ℕ → H) (T : H →L[ℝ] H) : Prop :=
  (∀ i (f : H), inner ℝ (b i) (T f) = inner ℝ (r i) f) ∧
  (∀ j, T (b j) = c j)
theorem main : ∀ (b : HilbertBasis ℕ ℝ H),
    (∀ i, (b i : ℝ → ℝ) =ᵐ[μ] mode i) →
    ∀ (r c : ℕ → H) (K : H →L[ℝ] H), energy r → energy c → kernelOf b r c K →
    ∀ (A : H ≃L[ℝ] H), (∀ f, A f = f + K f) →
    ∃ (s t : ℕ → H) (L : H →L[ℝ] H), energy s ∧ energy t ∧ kernelOf b s t L ∧
      (∀ f, A.symm f = f + L f) ∧
      (∀ f : H, HasSum (fun i => inner ℝ (s i) f • b i) (A.symm f - f)) := by sorry
end OMA.S_mo_417331
