import Mathlib

/-!
# Normalizers in arithmetic groups

Source: https://mathoverflow.net/questions/383213 (skupers, 5 February 2021).
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source):

> This is a question about the class of arithmetic groups. I am using the definition in Serre's
> survey: `Γ` is arithmetic if it can be embedded into `G_ℚ` for some algebraic subgroup
> `G ⊂ GL_n` defined over `ℚ` so that `Γ` is commensurable with `G_ℤ`. [...]
> Suppose that I have an arithmetic group `Γ` and finite subgroup `H ⊂ Γ`. Is it true that the
> normalizer `N(H) ⊂ Γ` is again an arithmetic group?

Reading choices (for the reviewer):

* An algebraic subgroup `G ⊂ GL_n` defined over `ℚ` enters the definition only through its group
  of rational points `G_ℚ` and through `G_ℤ = G_ℚ ∩ GL_n(ℤ)`. So `G` is modeled by `G_ℚ`, a
  subgroup of `GL_n(ℚ)` that is the common zero set of some set of polynomials with rational
  coefficients in the `n²` matrix entries (`IsAlgebraicOverQ`). Polynomials in the entries
  suffice: a polynomial in the entries and `1/det` vanishes at an invertible matrix exactly when
  its numerator, a polynomial in the entries, does.
* `GL_n(ℤ)` is the image of `Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ)` in `GL_n(ℚ)`,
  and `G_ℤ = G_ℚ ⊓ GL_n(ℤ)`.
* `Γ` is arithmetic (`IsArithmetic`) when there are `n`, such a `G`, and an injective group
  homomorphism `ι : Γ → GL_n(ℚ)` with image inside `G_ℚ` such that the image of `Γ` is
  commensurable with `G_ℤ` (Mathlib's `Subgroup.Commensurable`: the intersection has finite
  index in both).
* `N(H)` is the normalizer of `H` in `Γ` (Mathlib's `Subgroup.normalizer`), regarded as a group
  in its own right; the claim is that it is arithmetic in the same sense (with its own `n`, `G`
  and embedding, which the question allows).
-/

namespace OMA.S_mo_383213

/-- `G` is the group of rational points of an algebraic subgroup of `GL_n` defined over `ℚ`:
it is the set of invertible rational matrices whose entries are common zeros of some set of
polynomials with rational coefficients in the `n²` entries. -/
def IsAlgebraicOverQ {n : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n × Fin n) ℚ), ∀ g : Matrix.GeneralLinearGroup (Fin n) ℚ,
    g ∈ G ↔ ∀ p ∈ S,
      MvPolynomial.eval (fun ij : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℚ) ij.1 ij.2) p = 0

/-- `GL_n(ℤ)`, as a subgroup of `GL_n(ℚ)`. -/
def intPoints (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ)).range

/-- Serre's definition: `Γ` embeds into `G_ℚ` for an algebraic subgroup `G ⊂ GL_n` defined over
`ℚ`, with image commensurable with `G_ℤ = G_ℚ ∩ GL_n(ℤ)`. -/
def IsArithmetic (Γ : Type) [Group Γ] : Prop :=
  ∃ (n : ℕ) (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ)), IsAlgebraicOverQ G ∧
    ∃ ι : Γ →* Matrix.GeneralLinearGroup (Fin n) ℚ, Function.Injective ι ∧ ι.range ≤ G ∧
      ι.range.Commensurable (G ⊓ intPoints n)

/-- The normalizer of a finite subgroup of an arithmetic group is again an arithmetic group. -/
theorem main : ∀ (Γ : Type) [Group Γ], IsArithmetic Γ →
    ∀ H : Subgroup Γ, Finite H → IsArithmetic (Subgroup.normalizer (H : Set Γ)) := by
  sorry

end OMA.S_mo_383213
