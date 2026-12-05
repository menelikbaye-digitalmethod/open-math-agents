import Mathlib
/-!
https://mathoverflow.net/questions/211735 asks for classes which are both
pointwise algebras and convolution ideals. Here is a classification of all
complex linear subspaces of the trigonometric polynomials on the circle
with this property, in Fourier coordinates. Circle convolution multiplies
coefficients diagonally. Ordinary multiplication adds their frequencies.
This includes the zero space; unitality is not assumed.
-/
namespace OMA.S_mo_211735
noncomputable section
abbrev Trig := ℤ →₀ ℂ
def diagonal (f g : Trig) : Trig := ∑ i ∈ f.support, Finsupp.single i (f i * g i)
def product (f g : Trig) : Trig :=
  ∑ i ∈ f.support, ∑ j ∈ g.support, Finsupp.single (i+j) (f i * g j)
def stable (V : Submodule ℂ Trig) : Prop :=
  (∀ f ∈ V, ∀ g, diagonal f g ∈ V) ∧ (∀ f ∈ V, ∀ g ∈ V, product f g ∈ V)
def supported (S : Set ℤ) (f : Trig) : Prop := ∀ i, f i ≠ 0 → i ∈ S

theorem main : ∀ V : Submodule ℂ Trig, stable V ↔
    ∃ S : Set ℤ, (∀ a ∈ S, ∀ b ∈ S, a+b ∈ S) ∧
                  ∀ f : Trig, f ∈ V ↔ supported S f := by
  sorry
end
end OMA.S_mo_211735
