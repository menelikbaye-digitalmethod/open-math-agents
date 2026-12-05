import Mathlib

/-!
# Uniqueness of the reduced free product of unital completely positive maps

Source: https://mathoverflow.net/questions/227394 (Chris Ramsey, 31 December 2015)

The question (MathOverflow 227394):
For `1 ≤ i ≤ n`, let `ψ_i` be a faithful state on the `C*`-algebra `A_i` and `φ_i` be a
faithful state on the `C*`-algebra `B_i`. Let `(A, ψ) = *_{i=1}^n (A_i, ψ_i)` and
`(B, φ) = *_{i=1}^n (B_i, φ_i)` be the reduced free products. Suppose we have unital
completely positive maps `θ_i : A_i → B_i` such that `φ_i ∘ θ_i = ψ_i`. Choda and
Blanchard-Dykema proved that there exists a ucp map `θ : A → B` such that
`θ|_{A_i} = θ_i` and `φ ∘ θ = ψ`. Is this `θ` unique? Namely, if there exists a ucp
map `φ_map : A → B` such that `φ_map|_{A_i} = θ_i` and `φ ∘ φ_map = ψ`, do we have
`φ_map = θ`?

What is stated: the negative answer for `n = 2` with `(B_i, φ_i) = (A_i, ψ_i)`.
There exists a complex Hilbert space `H`, a norm-closed unital `*`-subalgebra
`A ⊆ B(H)` (a unital `C*`-algebra), a faithful state `ψ : A →L[ℂ] ℂ`, and two
norm-closed unital `*`-subalgebras `A₁, A₂ ⊆ A` that are free with respect to `ψ` and
generate `A` as a `C*`-algebra (characterizing `(A, ψ)` up to canonical state-preserving
`*`-isomorphism as the reduced free product `(A₁, ψ|_{A₁}) * (A₂, ψ|_{A₂})`), together
with two distinct state-preserving unital completely positive maps `θ, φ : A →L[ℂ] A`
that both map `A₁` into `A₁` and `A₂` into `A₂` and agree on `A₁` and on `A₂` (hence
both extend the same state-preserving ucp maps `θ₁ : A₁ → A₁` and `θ₂ : A₂ → A₂`).

Reading choices:
* Unital `C*`-algebras are represented concretely (Gelfand-Naimark) as norm-closed
  `StarSubalgebra ℂ (H →L[ℂ] H)` on a complex Hilbert space `H`.
* Complete positivity of `Φ : A →L[ℂ] A` is defined via preservation of operator
  positivity in `M_k(A) ⊆ B(H^k)` for every `k : ℕ`: `M` is positive iff its quadratic
  form `∑ i j, ⟨v i, M i j (v j)⟩` is real and nonnegative for all `v : Fin k → H`.
* By the GNS characterization of the reduced free product of `C*`-algebras with faithful
  states, a faithful state `ψ` on a unital `C*`-algebra `A` generated as a `C*`-algebra
  by free `C*`-subalgebras `A₁, A₂` uniquely identifies `(A, ψ)` with the reduced free
  product `(A₁, ψ|_{A₁}) * (A₂, ψ|_{A₂})`, and makes `ψ|_{A₁}`, `ψ|_{A₂}` faithful.
-/

namespace OMA.S_mo_227394

/-- A `k × k` matrix of bounded operators on `H` is positive in `B(H^k)` if its
quadratic form is real and nonnegative on every `v : Fin k → H`. -/
def IsPosMatrix {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {k : ℕ} (M : Matrix (Fin k) (Fin k) (H →L[ℂ] H)) : Prop :=
  ∀ v : Fin k → H,
    (∑ i : Fin k, ∑ j : Fin k, inner ℂ (v i) (M i j (v j))).im = 0 ∧
    0 ≤ (∑ i : Fin k, ∑ j : Fin k, inner ℂ (v i) (M i j (v j))).re

/-- A bounded linear map `Φ : A →L[ℂ] A` on a concrete `C*`-algebra
`A ⊆ B(H)` is unital and completely positive (UCP). -/
def IsUCP {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : StarSubalgebra ℂ (H →L[ℂ] H)} (Φ : A →L[ℂ] A) : Prop :=
  Φ 1 = 1 ∧
  ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) A),
    IsPosMatrix (M.map Subtype.val) → IsPosMatrix (M.map fun a => (Φ a).1)

/-- A continuous linear functional `ψ : A →L[ℂ] ℂ` is a faithful state on `A`. -/
def IsFaithfulState {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : StarSubalgebra ℂ (H →L[ℂ] H)} (ψ : A →L[ℂ] ℂ) : Prop :=
  ψ 1 = 1 ∧
  (∀ a : A, (ψ (star a * a)).im = 0 ∧ 0 ≤ (ψ (star a * a)).re) ∧
  (∀ a : A, ψ (star a * a) = 0 → a = 0)

/-- Two unital `*`-subalgebras `A₁, A₂` of `A` are free with respect to `ψ`: every
nonempty alternating product of centered elements (`ψ a = 0`) from `A₁` and `A₂`
has expectation `0`. -/
def AreFree {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : StarSubalgebra ℂ (H →L[ℂ] H)}
    (A₁ A₂ : StarSubalgebra ℂ A) (ψ : A →L[ℂ] ℂ) : Prop :=
  ∀ l : List (Fin 2 × A), l ≠ [] →
    l.IsChain (fun x y => x.1 ≠ y.1) →
    (∀ p ∈ l, p.2 ∈ (if p.1 = 0 then A₁ else A₂) ∧ ψ p.2 = 0) →
    ψ (l.map Prod.snd).prod = 0

/-- Negative answer to MathOverflow 227394: the state-preserving UCP free product map
is not unique in general. There exists a reduced free product `(A, ψ) = (A₁, ψ₁) * (A₂, ψ₂)`
of two unital `C*`-algebras with faithful states and two distinct state-preserving UCP maps
`θ, φ : A →L[ℂ] A` that map each `A_i` into `A_i` and agree on `A₁` and `A₂`. -/
theorem main :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A : StarSubalgebra ℂ (H →L[ℂ] H)) (A₁ A₂ : StarSubalgebra ℂ A)
      (ψ : A →L[ℂ] ℂ) (θ φ : A →L[ℂ] A),
      IsClosed (A : Set (H →L[ℂ] H)) ∧
      IsClosed (A₁ : Set A) ∧
      IsClosed (A₂ : Set A) ∧
      IsFaithfulState ψ ∧
      AreFree A₁ A₂ ψ ∧
      (A₁ ⊔ A₂).topologicalClosure = ⊤ ∧
      IsUCP θ ∧
      IsUCP φ ∧
      (∀ x ∈ A₁, θ x ∈ A₁ ∧ φ x = θ x) ∧
      (∀ x ∈ A₂, θ x ∈ A₂ ∧ φ x = θ x) ∧
      (∀ a : A, ψ (θ a) = ψ a) ∧
      (∀ a : A, ψ (φ a) = ψ a) ∧
      θ ≠ φ := by
  sorry

end OMA.S_mo_227394
