import Mathlib

/-!
# MathOverflow 154658: Galois correspondence for action of general linear group on purely transcendental extension

Source: https://mathoverflow.net/questions/154658
Credit: @YevhenDiachenko0

For a fixed positive integer `n`, the group `G = GL_n(ℂ)` acts on `K = ℂ(t_1, …, t_n)` by linear
changes of variables. The post asks for descriptions of the subfields of the form `K^H` (open-ended)
and makes one precise yes/no query: every `K^H` contains `ℂ` and is invariant under the diagonal
(scalar) action of `ℂ^×`; are these two conditions sufficient for a subfield to be of the form `K^H`
with `H ≤ G`? `main` states that they are sufficient, for every `n ≥ 1`. (It fails for `n = 2`:
`ℂ(t_1^3 + t_2^3)` is not of this form.)

Conventions. `K` is the fraction field of `MvPolynomial (Fin n) ℂ`; subfields containing `ℂ` are
`IntermediateField ℂ K`. A linear change of variables is a `ℂ`-automorphism `σ` of `K` with
`σ t_j = ∑ i, g i j • t_i` for a matrix `g` (`IsSubst`); `g` is then automatically invertible, and
every convention for the action (inverse, transpose) gives the same automorphisms. Since the action
is faithful, a subgroup `H ≤ G` is represented by a subgroup of `K ≃ₐ[ℂ] K` all of whose elements
are linear changes of variables, and `K^H` is `IntermediateField.fixedField H`. Invariance under the
scalar action: every automorphism `t_j ↦ c • t_j` (matrix `Matrix.scalar (Fin n) c`) maps `L` into
`L`.
-/

namespace OMA.S_mo_154658

/-- The field `K = ℂ(t_1, …, t_n)` of rational functions in `n` variables. -/
abbrev K (n : ℕ) : Type := FractionRing (MvPolynomial (Fin n) ℂ)

/-- The variable `t_j`, as an element of `K`. -/
noncomputable def t (n : ℕ) (j : Fin n) : K n :=
  algebraMap (MvPolynomial (Fin n) ℂ) (K n) (MvPolynomial.X j)

/-- The `ℂ`-automorphism `σ` of `K` is the linear change of variables with matrix `g`:
`σ t_j = ∑ i, g i j • t_i` for every `j`. -/
def IsSubst (n : ℕ) (g : Matrix (Fin n) (Fin n) ℂ) (σ : K n ≃ₐ[ℂ] K n) : Prop :=
  ∀ j : Fin n, σ (t n j) = ∑ i : Fin n, algebraMap ℂ (K n) (g i j) * t n i

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ L : IntermediateField ℂ (K n),
    (∀ (c : ℂ) (σ : K n ≃ₐ[ℂ] K n), IsSubst n (Matrix.scalar (Fin n) c) σ → ∀ y ∈ L, σ y ∈ L) →
    ∃ H : Subgroup (K n ≃ₐ[ℂ] K n),
      (∀ σ ∈ H, ∃ g : Matrix (Fin n) (Fin n) ℂ, IsSubst n g σ) ∧
      L = IntermediateField.fixedField H := by
  sorry

end OMA.S_mo_154658
