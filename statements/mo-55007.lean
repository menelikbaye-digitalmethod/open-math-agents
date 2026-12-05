import Mathlib

/-!
# Antisymmetric functions of roots of unity: a three-algebra morphism

Source: https://mathoverflow.net/questions/55007
Credit: Sudharsan Rajendiran

Let z_1, ..., z_N be variables with z_i^M = 1, where M > N, and let F_N be the space of
antisymmetric polynomials in them. For a set E = {e_1 < ... < e_N} ⊆ {0, ..., M-1} put
f_E = det (z_i^(e_j)); the f_E form a basis of F_N. The asker conjectures (checking the cases
(M,N) = (4,2), (5,2), (6,2), (6,3), (7,2), (7,3), (8,3), (8,4), (9,4)) that there exist nonzero
factors s_E such that the linear map φ : F_N → F_(M-N), φ(f_E) = s_E f_(E^c), with E^c the
complement of E in {0, ..., M-1}, is a morphism of three-algebras:
φ(f g h) = φ(f) φ(g) φ(h) for all f, g, h ∈ F_N.

Conventions. The ring of polynomials in k variables subject to z_i^M = 1 is the group algebra
AddMonoidAlgebra ℂ (Fin k → ZMod M): the monomial z^a with exponent vector a is single a 1.
An element f is antisymmetric if its coefficients satisfy f.coeff (a ∘ σ) = sign σ * f.coeff a for every
permutation σ of the variables. Subsets E of {0, ..., M-1} are Finsets of ℕ inside range M,
listed increasingly by sortedExp. For an antisymmetric f, its coordinate on f_E is the
coefficient of the monomial with the increasing exponent vector of E, so φ is given by
φ s f = ∑_E s_E * f.coeff (sortedExp E) • f_(E^c). We assume 1 ≤ N < M.
-/

namespace OMA.S_mo_55007

/-- Polynomials in k variables with z_i^M = 1. -/
abbrev R (M k : ℕ) := AddMonoidAlgebra ℂ (Fin k → ZMod M)

/-- The exponent vector (e_1, ..., e_k) of a set E listed increasingly. -/
def sortedExp (M k : ℕ) (E : Finset ℕ) : Fin k → ZMod M :=
  fun i => (((E.sort (· ≤ ·)).getD i 0 : ℕ) : ZMod M)

/-- The determinant f_E = det (z_i^(e_j)) = ∑_σ sign σ ∏_i z_i^(e_(σ i)). -/
noncomputable def detPoly (M k : ℕ) (E : Finset ℕ) : R M k :=
  ∑ σ : Equiv.Perm (Fin k),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) • AddMonoidAlgebra.single (sortedExp M k E ∘ σ) (1 : ℂ)

/-- f is antisymmetric under permutations of the variables. -/
def Antisym (M k : ℕ) (f : R M k) : Prop :=
  ∀ (σ : Equiv.Perm (Fin k)) (a : Fin k → ZMod M),
    f.coeff (a ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * f.coeff a

/-- The linear map φ with φ(f_E) = s_E f_(E^c), written in coordinates. -/
noncomputable def phi (M N : ℕ) (s : Finset ℕ → ℂ) (f : R M N) : R M (M - N) :=
  ∑ E ∈ (Finset.range M).powersetCard N,
    (s E * f.coeff (sortedExp M N E)) • detPoly M (M - N) (Finset.range M \ E)

theorem main :
    ∀ M N : ℕ, 1 ≤ N → N < M →
      ∃ s : Finset ℕ → ℂ, (∀ E, s E ≠ 0) ∧
        ∀ f g h : R M N, Antisym M N f → Antisym M N g → Antisym M N h →
          phi M N s (f * g * h) = phi M N s f * phi M N s g * phi M N s h := by
  sorry

end OMA.S_mo_55007
