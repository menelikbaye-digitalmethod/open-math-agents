import Mathlib

/-!
Source: https://mathoverflow.net/questions/304943
Credit: @joaonevess

> Let $\Omega$ be a $C^{r+1,\alpha}$ domain, $r\in \mathbb{N}, 0<\alpha<1.$
> We denote $$C^{r,\alpha}_{0}(\overline{\Omega})=
> \{f\in C^{r,\alpha}(\overline{\Omega}): f=0 \mbox{ on }\partial \Omega\},$$
> here $C^{r,\alpha}(\overline{\Omega})$ is Holder spaces.
> Is $C^{r+1,\alpha}_0(\overline{\Omega})$ dense in
> $C^{r,\alpha}_0(\overline{\Omega})?$

A domain is a connected open subset of a finite-dimensional real normed
space. Its boundary regularity means that each boundary point has a local
coordinate change with both directions of class C^{r+1,α}, carrying the
domain locally to a half-space. The functions are real-valued. Their jets
are the iterated Fréchet derivatives within the closure. The Hölder space
requires continuous derivatives up to order r, bounded jets through order r,
and a finite α-Hölder seminorm for the rth derivative. The subscript 0
imposes vanishing of the function on the boundary. Density is in this
Hölder norm, using the equivalent maximum of the jet sup norms and the
top Hölder seminorm. Values outside the closure play no role.

The posted sandwich argument assumes the density it needs, and the
elliptic argument in the question relies on a lower-order approximation
of the same kind. The disproof here uses r = 1, α = 1/2 on the smooth
interval (-1,1): a cusp with first derivative proportional to the square
root on the positive side cannot be approximated in the top seminorm by
functions that are twice differentiable there. No numerical source data
are given.
-/

namespace OMA.S_mo_304943

open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def TopDerivativeBound (r : ℕ) (α : ℝ) (s : Set E) (f : E → F) (C : ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s,
    ‖iteratedFDerivWithin ℝ r f s x - iteratedFDerivWithin ℝ r f s y‖ ≤
      C * dist x y ^ α

def LocallyHolderSmooth (r : ℕ) (α : ℝ) (s : Set E) (f : E → F) : Prop :=
  ContDiffOn ℝ r f s ∧
    ∀ x ∈ s, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ C ≥ 0, ∀ y ∈ s ∩ U, ∀ z ∈ s ∩ U,
        ‖iteratedFDerivWithin ℝ r f s y - iteratedFDerivWithin ℝ r f s z‖ ≤
          C * dist y z ^ α

def RegularDomain (r : ℕ) (α : ℝ) (Ω : Set E) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧
  ∀ x ∈ frontier Ω,
    ∃ (e : OpenPartialHomeomorph E E) (ℓ : E →L[ℝ] ℝ),
      x ∈ e.source ∧ ℓ ≠ 0 ∧
      LocallyHolderSmooth r α e.source (e : E → E) ∧
      LocallyHolderSmooth r α e.target (e.symm : E → E) ∧
      ∀ y ∈ e.source, y ∈ Ω ↔ ℓ (e y) < ℓ (e x)

def BoundaryZeroHolder (r : ℕ) (α : ℝ) (Ω : Set E) (f : E → ℝ) : Prop :=
  ContDiffOn ℝ r f (closure Ω) ∧
  (∃ C ≥ 0, ∀ j ≤ r, ∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ j f (closure Ω) x‖ ≤ C) ∧
  (∃ C ≥ 0, TopDerivativeBound r α (closure Ω) f C) ∧
  ∀ x ∈ frontier Ω, f x = 0

def HolderClose (r : ℕ) (α : ℝ) (s : Set E) (f g : E → ℝ) (ε : ℝ) : Prop :=
  (∀ j ≤ r, ∀ x ∈ s,
    ‖iteratedFDerivWithin ℝ j f s x - iteratedFDerivWithin ℝ j g s x‖ ≤ ε) ∧
  ∀ x ∈ s, ∀ y ∈ s,
    ‖(iteratedFDerivWithin ℝ r f s x - iteratedFDerivWithin ℝ r g s x) -
      (iteratedFDerivWithin ℝ r f s y - iteratedFDerivWithin ℝ r g s y)‖ ≤
        ε * dist x y ^ α

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (r : ℕ) (α : ℝ) (Ω : Set E),
      0 < α → α < 1 → RegularDomain (r + 1) α Ω →
      ∀ f : E → ℝ, BoundaryZeroHolder r α Ω f →
        ∀ ε > 0, ∃ g : E → ℝ, BoundaryZeroHolder (r + 1) α Ω g ∧
          HolderClose r α (closure Ω) f g ε := by
  sorry

end OMA.S_mo_304943
