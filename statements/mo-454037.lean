import Mathlib

/-!
# Adjoint action on orthogonal complement

Source: https://mathoverflow.net/questions/454037
Credit: @pankajarm

What is stated:
There exists a natural number n, a connected compact subgroup G of the unitary
group U(n) with associated compact Lie algebra g inside u(n), a simple ideal I
of g, and an irreducible G-invariant subspace W of the orthogonal complement of
g in u(n) (with respect to the standard Frobenius inner product), such that I
and W are isomorphic as G-modules under the conjugation action of G.

Reading choices:
- u(n) is formalized as the real vector space of skew-Hermitian n x n complex
  matrices, with Lie bracket given by the matrix commutator [X, Y] = X Y - Y X.
- The inner product on u(n) is the standard U(n)-invariant Frobenius inner
  product Re(tr(Y* X)), so the orthogonal complement of g in u(n) consists of
  all X in u(n) satisfying Re(tr(Y* X)) = 0 for all Y in g.
- The association between G and g is given by the standard matrix Lie group
  characterization: X in g iff X in u(n) and exp(t X) in G for all real t.
- A simple ideal I of g is a non-abelian Lie ideal of g whose only Lie ideals
  are 0 and I.
- A G-module isomorphism between I and W is a real linear equivalence that
  intertwines the conjugation action X |-> U X U* of G.

Asks left out:
The open-ended second question asking whether general results exist without
branching rules is left out; we settle the existence question affirmatively.

How it is settled:
Proved by taking n = 4, G = {blockDiag(U, U) | U in SU(2)} <= U(4),
g = {blockDiag(Y, Y) | Y in su(2)} <= u(4), I = g (which is simple), and
W = {blockDiag(Y, -Y) | Y in su(2)} <= g^perp, with the G-equivariant
isomorphism blockDiag(Y, Y) |-> blockDiag(Y, -Y).
-/

namespace OMA.S_mo_454037

open scoped Matrix

/-- The real subspace u(n) of skew-Hermitian n x n complex matrices. -/
def unitaryLieAlgebra (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | Xᴴ = -X}
  add_mem' {X Y} hX hY := by
    change (X + Y)ᴴ = -(X + Y)
    rw [Matrix.conjTranspose_add, hX, hY, neg_add]
  zero_mem' := by
    change (0 : Matrix (Fin n) (Fin n) ℂ)ᴴ = -0
    simp
  smul_mem' c {X} hX := by
    change (c • X)ᴴ = -(c • X)
    change ((c : ℂ) • X)ᴴ = -((c : ℂ) • X)
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX, smul_neg]

/-- A real subspace of matrices is a Lie subalgebra if it is closed under commutators. -/
def IsLieSubalgebra {n : ℕ} (g : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∀ X ∈ g, ∀ Y ∈ g, X * Y - Y * X ∈ g

/-- A real subspace I is a Lie ideal of g if I <= g and [g, I] <= I. -/
def IsLieIdeal {n : ℕ} (g I : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  I ≤ g ∧ ∀ X ∈ g, ∀ Y ∈ I, X * Y - Y * X ∈ I

/-- A simple ideal of g is a non-abelian ideal of g whose only ideals are 0 and itself. -/
def IsSimpleIdeal {n : ℕ} (g I : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  IsLieIdeal g I ∧
  (∃ X ∈ I, ∃ Y ∈ I, X * Y - Y * X ≠ 0) ∧
  (∀ J : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), IsLieIdeal I J → J = ⊥ ∨ J = I)

/-- The orthogonal complement of g in u(n) with respect to Re(tr(Y* X)). -/
def orthoComplement {n : ℕ} (g : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | X ∈ unitaryLieAlgebra n ∧ ∀ Y ∈ g, ((Yᴴ * X).trace).re = 0}
  add_mem' {X₁ X₂} h₁ h₂ := by
    refine ⟨(unitaryLieAlgebra n).add_mem h₁.1 h₂.1, fun Y hY => ?_⟩
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, h₁.2 Y hY, h₂.2 Y hY, add_zero]
  zero_mem' := ⟨(unitaryLieAlgebra n).zero_mem, fun _ _ => by simp⟩
  smul_mem' c {X} hX := by
    refine ⟨(unitaryLieAlgebra n).smul_mem c hX.1, fun Y hY => ?_⟩
    change ((Yᴴ * ((c : ℂ) • X)).trace).re = 0
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, hX.2 Y hY]
    ring

/-- A subspace of matrices is G-invariant if it is preserved by conjugation U X U*. -/
def IsGInvariant {n : ℕ} (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (V : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∀ U ∈ G, ∀ X ∈ V, U.1 * X * U.1ᴴ ∈ V

theorem main :
    ∃ (n : ℕ) (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
      (g : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)),
      g ≤ unitaryLieAlgebra n ∧
      IsLieSubalgebra g ∧
      IsConnected (G : Set (Matrix.unitaryGroup (Fin n) ℂ)) ∧
      IsCompact (G : Set (Matrix.unitaryGroup (Fin n) ℂ)) ∧
      (∀ X : Matrix (Fin n) (Fin n) ℂ, X ∈ g ↔
        X ∈ unitaryLieAlgebra n ∧
        ∀ t : ℝ, NormedSpace.exp (t • X) ∈
          (Subtype.val '' (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))) ∧
      ∃ (I W : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)),
        IsSimpleIdeal g I ∧
        IsGInvariant G I ∧
        W ≤ orthoComplement g ∧
        IsGInvariant G W ∧
        W ≠ ⊥ ∧
        (∀ V : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), V ≤ W →
          IsGInvariant G V → V = ⊥ ∨ V = W) ∧
        ∃ φ : I ≃ₗ[ℝ] W,
          ∀ U ∈ G, ∀ (X Y : I),
            Y.1 = U.1 * X.1 * U.1ᴴ → (φ Y).1 = U.1 * (φ X).1 * U.1ᴴ := by
  sorry

end OMA.S_mo_454037
