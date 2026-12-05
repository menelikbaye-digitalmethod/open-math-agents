import Mathlib

/-!
# Common eigenvectors of commuting unbounded self-adjoint operators

Question: Let `T, S` be two commuting self-adjoint linear operators on a Hilbert space `H` with
pure point spectrum, and let `φ ∈ D(T)` be an eigenvector of `T`. Can we assume that `φ ∈ D(S)`?

Answer: No. Even when `T` and `S` are both genuinely unbounded self-adjoint operators on a
separable complex Hilbert space `H`, both have pure point spectrum (in fact, a common orthonormal
basis of eigenvectors), and they strongly commute (their resolvents `(T - iI)⁻¹` and `(S - iI)⁻¹`
commute and `ST = TS` on `D(TS) = D(ST)`), a nonzero eigenvector `φ ∈ D(T)` of `T` need not lie
in `D(S)`.

Source: https://mathoverflow.net/questions/308885
-/

namespace OMA.S_mo_308885

open scoped ComplexInnerProductSpace

/-- A linear operator defined on a linear subspace `dom` of a complex Hilbert space `E`. -/
structure LinearOp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  dom : Submodule ℂ E
  toFun : dom →ₗ[ℂ] E

/-- A linear operator `A` is unbounded if there is no uniform bound `‖A x‖ ≤ C ‖x‖` on `A.dom`. -/
def IsUnboundedOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : LinearOp E) : Prop :=
  ∀ C : ℝ, ∃ x : A.dom, C * ‖(x : E)‖ < ‖A.toFun x‖

/-- An unbounded linear operator `A` is self-adjoint (`A = A*`) if its domain is dense, it is
symmetric (`A ⊆ A*`), and its domain is maximal (`A* ⊆ A`). -/
def IsSelfAdjointOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : LinearOp E) : Prop :=
  Dense (A.dom : Set E) ∧
  (∀ x y : A.dom, inner ℂ (A.toFun x) (y : E) = inner ℂ (x : E) (A.toFun y)) ∧
  (∀ y z : E,
    (∀ x : A.dom, inner ℂ (A.toFun x) y = inner ℂ (x : E) z) →
    ∃ hy : y ∈ A.dom, A.toFun ⟨y, hy⟩ = z)

/-- A linear operator `A` has pure point spectrum if the linear span of its eigenvectors is dense
in `E`. -/
def HasPurePointSpectrum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : LinearOp E) : Prop :=
  (Submodule.span ℂ
    {v : E | ∃ (hv : v ∈ A.dom) (μ : ℂ), A.toFun ⟨v, hv⟩ = μ • v}).topologicalClosure = ⊤

/-- A bounded operator `R : E →L[ℂ] E` is the resolvent `(A - i I)⁻¹` of `A` at `i`. -/
def IsResolventAtI {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : LinearOp E) (R : E →L[ℂ] E) : Prop :=
  (∀ x : E, ∃ hx : R x ∈ A.dom, A.toFun ⟨R x, hx⟩ - Complex.I • R x = x) ∧
  (∀ x : A.dom, R (A.toFun x - Complex.I • (x : E)) = (x : E))

/-- Two self-adjoint operators strongly commute if their bounded resolvents at `i` exist and
commute (Reed-Simon strong resolvent commutativity). -/
def StronglyCommute {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T S : LinearOp E) : Prop :=
  ∃ R_T R_S : E →L[ℂ] E,
    IsResolventAtI T R_T ∧ IsResolventAtI S R_S ∧ R_T.comp R_S = R_S.comp R_T

/-- There exist a complex Hilbert space `E`, two genuinely unbounded self-adjoint operators
`T, S` on `E` with pure point spectrum that strongly commute (and satisfy `ST = TS` on
`D(TS) = D(ST)`), and a nonzero eigenvector `φ ∈ D(T)` of `T` such that `φ ∉ D(S)`. -/
theorem main :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (T S : LinearOp E),
      IsUnboundedOp T ∧
      IsUnboundedOp S ∧
      IsSelfAdjointOp T ∧
      IsSelfAdjointOp S ∧
      HasPurePointSpectrum T ∧
      HasPurePointSpectrum S ∧
      StronglyCommute T S ∧
      (∀ (x : E) (hxT : x ∈ T.dom) (hxS : x ∈ S.dom),
        (T.toFun ⟨x, hxT⟩ ∈ S.dom ↔ S.toFun ⟨x, hxS⟩ ∈ T.dom) ∧
        ∀ (hTS : T.toFun ⟨x, hxT⟩ ∈ S.dom) (hST : S.toFun ⟨x, hxS⟩ ∈ T.dom),
          S.toFun ⟨T.toFun ⟨x, hxT⟩, hTS⟩ = T.toFun ⟨S.toFun ⟨x, hxS⟩, hST⟩) ∧
      ∃ (φ : E) (hφT : φ ∈ T.dom) (μ : ℂ),
        φ ≠ 0 ∧ T.toFun ⟨φ, hφT⟩ = μ • φ ∧ φ ∉ S.dom := by
  sorry

end OMA.S_mo_308885
