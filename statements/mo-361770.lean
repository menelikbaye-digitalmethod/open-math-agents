import Mathlib

/-!
# Is every exact C*-algebra a subalgebra of a nuclear C*-algebra?

Source: https://mathoverflow.net/questions/361770

Question: every separable exact C*-algebra is a C*-subalgebra of the Cuntz algebra `𝒪₂`, which is
nuclear (Kirchberg). Is every exact C*-algebra, separable or not, a C*-subalgebra of a nuclear
C*-algebra? `main` states the positive answer.

Conventions:
* The matrix algebra `Mₖ(ℂ)` is modelled as `B(ℂᵏ)`, the bounded operators on
  `EuclideanSpace ℂ (Fin k)`.
* A linear map `θ : A → B` of C*-algebras is completely positive if every amplification
  `Mₘ(A) → Mₘ(B)` maps positive matrices to positive matrices; the positive elements of the
  C*-algebra `Mₘ(A)` are exactly the matrices `Y* Y` with `Y ∈ Mₘ(A)`, where `Y*` is the conjugate
  transpose. A c.c.p. map is a completely positive map of norm at most `1`.
* A map `θ : A → B` is nuclear if it is the point-norm limit of maps `ψ ∘ φ` with c.c.p. maps
  `φ : A → B(ℂᵏ)` and `ψ : B(ℂᵏ) → B`: for every finite set `F ⊆ A` and every `ε > 0` there are
  such `k`, `φ`, `ψ` with `‖ψ (φ a) - θ a‖ < ε` for all `a ∈ F`.
* A C*-algebra is nuclear exactly when its identity map is nuclear (the completely positive
  approximation property; Choi–Effros, Kirchberg), and exact exactly when it has a faithful
  representation `π : A → B(H)` on a Hilbert space that is nuclear as a map (nuclear
  embeddability; Kirchberg). Mathlib has no minimal tensor product of C*-algebras, so these
  characterizations are used as the definitions.
* The question is stated for unital C*-algebras and unital embeddings, which is equivalent: a
  C*-algebra is exact exactly when its unitization is, and a unital C*-subalgebra `A` of a nuclear
  `B` is a unital C*-subalgebra of the corner `p B p` for `p = 1_A`, which is again nuclear.
  The C*-algebras live in `Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_361770

/-- The matrix algebra `Mₖ(ℂ)`, as the bounded operators on `ℂᵏ`. -/
abbrev Mat (k : ℕ) : Type := EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)

/-- `θ` is completely positive: each amplification maps `Y* Y` to some `Z* Z`. -/
def IsCompletelyPositive {A B : Type} [CStarAlgebra A] [CStarAlgebra B] (θ : A →L[ℂ] B) :
    Prop :=
  ∀ (m : ℕ) (Y : Matrix (Fin m) (Fin m) A), ∃ Z : Matrix (Fin m) (Fin m) B,
    (Y.conjTranspose * Y).map θ = Z.conjTranspose * Z

/-- `θ` is completely positive and contractive. -/
def IsCCP {A B : Type} [CStarAlgebra A] [CStarAlgebra B] (θ : A →L[ℂ] B) : Prop :=
  ‖θ‖ ≤ 1 ∧ IsCompletelyPositive θ

/-- `θ` is nuclear: on finite sets it is approximately `ψ ∘ φ` for c.c.p. maps through some
`Mₖ(ℂ)`. -/
def IsNuclearMap {A B : Type} [CStarAlgebra A] [CStarAlgebra B] (θ : A → B) : Prop :=
  ∀ (F : Finset A) (ε : ℝ), 0 < ε → ∃ (k : ℕ) (φ : A →L[ℂ] Mat k) (ψ : Mat k →L[ℂ] B),
    IsCCP φ ∧ IsCCP ψ ∧ ∀ a ∈ F, ‖ψ (φ a) - θ a‖ < ε

/-- A nuclear C*-algebra: its identity map is nuclear. -/
def IsNuclear (A : Type) [CStarAlgebra A] : Prop :=
  IsNuclearMap (id : A → A)

/-- An exact C*-algebra: it has a faithful representation on a Hilbert space that is nuclear. -/
def IsExact (A : Type) [CStarAlgebra A] : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), Function.Injective π ∧ IsNuclearMap π

theorem main :
    ∀ (A : Type) [CStarAlgebra A], IsExact A →
      ∃ (B : Type) (_ : CStarAlgebra B), IsNuclear B ∧
        ∃ ι : A →⋆ₐ[ℂ] B, Function.Injective ι := by
  sorry

end OMA.S_mo_361770
