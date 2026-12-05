import Mathlib

/-!
# Is every graded subalgebra of gr(A) equal to gr(B) for some subalgebra B of A?

Source: https://mathoverflow.net/questions/124897
Credit: @thomasfredrickson

The post: let `A` be a finitely generated reduced `ℂ`-algebra and `D : A → A` a locally nilpotent
derivation (`ℂ`-linear, Leibniz, every `f` is killed by some power of `D`). Put `A_i = ker D^{i+1}`,
`A_{-1} = 0` and `gr_D(A) = ⊕_{i ≥ 0} A_i / A_{i-1}`. For a `D`-invariant subalgebra `B ⊆ A` put
`B_i = B ∩ A_i`, giving the subalgebra `gr_D(B) = ⊕ (B_i + A_{i-1}) / A_{i-1}` of `gr_D(A)`.
The question (title and Edit 2): is every graded subalgebra `C ⊆ gr_D(A)` of the form `gr_D(B)`
for some `D`-invariant subalgebra `B ⊆ A`? `main` states that it is, for every such `A`, `D`, `C`.

Formalization notes.
* `filt D i` is `A_i = ker D^{i+1}` and `filtPrev D i` is `A_{i-1}` (`filtPrev D 0 = ⊥ = A_{-1}`).
* A graded subalgebra `C = ⊕ C_i` of `gr_D(A)` (each `C_i` a `ℂ`-subspace of `A_i / A_{i-1}`, with
  `1 ∈ C_0` and `C_i C_j ⊆ C_{i+j}`) is encoded, through the correspondence theorem, by the family of
  preimages `S i ⊆ A`, `A_{i-1} ≤ S i ≤ A_i`, `C_i = S i / A_{i-1}`. The product in `gr_D(A)` is
  `(a + A_{i-1}) (b + A_{j-1}) = a b + A_{i+j-1}`, so `C_i C_j ⊆ C_{i+j}` says exactly
  `a ∈ S i → b ∈ S j → a b ∈ S (i + j)`, and `1 ∈ C_0` says `1 ∈ S 0`.
* The degree `i` piece of `gr_D(B)` has preimage `(B ∩ A_i) + A_{i-1}` in `A_i`, which is `grOf D B i`;
  so `gr_D(B) = C` is `∀ i, grOf D B i = S i`.
-/

namespace OMA.S_mo_124897

/-- `D` is locally nilpotent: every element is killed by some power of `D`. -/
def IsLocallyNilpotentDer {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) : Prop :=
  ∀ f : A, ∃ n : ℕ, (⇑D)^[n] f = 0

/-- The filtration `A_i = ker D^{i+1}`. -/
def filt {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (i : ℕ) : Submodule ℂ A :=
  LinearMap.ker ((D : A →ₗ[ℂ] A) ^ (i + 1))

/-- `filtPrev D i = A_{i-1}`, with `A_{-1} = 0`. -/
def filtPrev {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) : ℕ → Submodule ℂ A
  | 0 => ⊥
  | i + 1 => filt D i

/-- A graded subalgebra `C = ⊕ C_i` of `gr_D(A)`, given by the preimages `S i` of the `C_i`. -/
def IsGradedSubalgebra {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    (S : ℕ → Submodule ℂ A) : Prop :=
  (∀ i, filtPrev D i ≤ S i ∧ S i ≤ filt D i) ∧ (1 : A) ∈ S 0 ∧
    ∀ i j : ℕ, ∀ a b : A, a ∈ S i → b ∈ S j → a * b ∈ S (i + j)

/-- The preimage in `A_i` of the degree `i` piece `(B_i + A_{i-1}) / A_{i-1}` of `gr_D(B)`. -/
def grOf {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (B : Subalgebra ℂ A)
    (i : ℕ) : Submodule ℂ A :=
  (Subalgebra.toSubmodule B ⊓ filt D i) ⊔ filtPrev D i

theorem main : ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsReduced A]
    (D : Derivation ℂ A A), IsLocallyNilpotentDer D →
    ∀ S : ℕ → Submodule ℂ A, IsGradedSubalgebra D S →
      ∃ B : Subalgebra ℂ A, (∀ b ∈ B, D b ∈ B) ∧ ∀ i, grOf D B i = S i := by
  sorry

end OMA.S_mo_124897
