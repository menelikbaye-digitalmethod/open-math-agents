import Mathlib

/-!
# Original article about a theorem of Cartan on iterations of analytic functions

Source: https://mathoverflow.net/questions/165846
Credit: @lucataco

The question asks in which paper of H. Cartan one can find the following theorem, which it
states in full. Let `Ω` be a connected, open and bounded subset of `ℂ`. Let `a ∈ Ω` and
`f ∈ H(Ω, Ω)` (a holomorphic map of `Ω` into itself) with `f(a) = a`, and set
`f_n = f ∘ ... ∘ f` (`n` times). Then

1) `|f'(a)| ≤ 1`;
2) `|f'(a)| = 1 ⇔ f ∈ Aut(Ω)`;
3) `|f'(a)| < 1 ⇒ f_n → φ_a` uniformly on compact subsets of `Ω`, where `φ_a ∈ H(Ω)` is the
   constant function `φ_a(z) = a`.

Status on the page: the question is a request for the original reference. Carlo Beenakker
(answer 165909) and Lasse Rempe (answer 165912) point to papers of H. Cartan from 1930 and
1931 on functions of two complex variables, and Lasse Rempe remarks that the one-dimensional
statement follows from the Schwarz lemma together with the uniformization theorem. No proof
of the theorem is written out on the page.

What `main` states: the theorem displayed in the question, with all three parts, for every
bounded connected open `Ω ⊆ ℂ`, every `a ∈ Ω` and every holomorphic self-map `f` of `Ω`
fixing `a`. The bibliographic part of the question (which paper of Cartan contains it) is not
a mathematical statement and is not stated here.

Conventions and encoding.
* A function on `Ω` is represented by a total function `ℂ → ℂ`; only its values on `Ω`
  matter. `f ∈ H(Ω, Ω)` is `IsHolSelfMap Ω f`: `f` is complex differentiable on `Ω`
  (`DifferentiableOn ℂ f Ω`) and maps `Ω` into `Ω`.
* `f'(a)` is `deriv f a`; since `Ω` is an open neighbourhood of `a` this is the complex
  derivative of `f` at `a`.
* `f ∈ Aut(Ω)` is `IsAut Ω f`: `f` is a holomorphic self-map of `Ω` which has a holomorphic
  self-map `g` of `Ω` as a two-sided inverse on `Ω` (a biholomorphic map of `Ω` onto itself).
* `f_n` is the iterate `f^[n]`; on `Ω` it is the `n`-fold composition of `f` with itself.
* Uniform convergence on compact sets is stated as uniform convergence on every compact
  subset `K` of `Ω` (`TendstoUniformlyOn ... atTop K`), the limit being the constant
  function with value `a`.
-/

namespace OMA.S_mo_165846

open Set Filter

/-- `f ∈ H(Ω, Ω)`: `f` is holomorphic on `Ω` and maps `Ω` into itself. -/
def IsHolSelfMap (Ω : Set ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f Ω ∧ MapsTo f Ω Ω

/-- `f ∈ Aut(Ω)`: `f` is a holomorphic self-map of `Ω` that has a holomorphic self-map of `Ω`
as a two-sided inverse on `Ω`. -/
def IsAut (Ω : Set ℂ) (f : ℂ → ℂ) : Prop :=
  IsHolSelfMap Ω f ∧
    ∃ g : ℂ → ℂ, IsHolSelfMap Ω g ∧ (∀ z ∈ Ω, g (f z) = z) ∧ (∀ z ∈ Ω, f (g z) = z)

theorem main : ∀ (Ω : Set ℂ), IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
    ∀ (a : ℂ), a ∈ Ω → ∀ (f : ℂ → ℂ), IsHolSelfMap Ω f → f a = a →
    ‖deriv f a‖ ≤ 1 ∧
      (‖deriv f a‖ = 1 ↔ IsAut Ω f) ∧
      (‖deriv f a‖ < 1 → ∀ K : Set ℂ, K ⊆ Ω → IsCompact K →
        TendstoUniformlyOn (fun n : ℕ => f^[n]) (fun _ : ℂ => a) atTop K) := by
  sorry

end OMA.S_mo_165846
