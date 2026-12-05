import Mathlib

/-!
# Contractible Banach algebras

Source: https://mathoverflow.net/questions/332031 (user62498, 20 May 2019)
Credit: @sobrien032

Question (MathOverflow 332031). A Banach algebra `A` is contractible if `H^1(A, X) = 0` for all
Banach `A`-bimodules `X`.
> Let `A` be Banach algebra and `I` be closed ideal of `A`. If `I` and `A/I` are both contractible,
> then is `A` contractible?

`main` states the affirmative answer: for every Banach algebra `A` and every closed two-sided ideal
`I` of `A`, if `I` and `A/I` are contractible then `A` is contractible.

Definitions and conventions:
* Scalars. `𝕜` is `ℝ` or `ℂ` (any `RCLike` field), so both real and complex Banach algebras are
  covered. All Banach spaces and bimodules are over the same `𝕜`.
* Banach algebra. `A` is a complete normed, possibly non-unital, associative `𝕜`-algebra:
  `NonUnitalNormedRing A` (so `‖a * b‖ ≤ ‖a‖ * ‖b‖`), `NormedSpace 𝕜 A`, `IsScalarTower 𝕜 A A`,
  `SMulCommClass 𝕜 A A` (bilinearity of the product) and `CompleteSpace A`. No unit is assumed.
* Closed ideal. `I` is a `𝕜`-linear subspace of `A` (a `Submodule 𝕜 A`) that is closed and is a
  two-sided ideal: `a * i ∈ I` and `i * a ∈ I` for `a ∈ A`, `i ∈ I` (`IsTwoSidedIdeal`).
  As a Banach algebra, `I` carries the norm of `A` and the restricted product (`idealMul`); it is
  complete because it is closed in the complete space `A`.
  `A/I` is Mathlib's quotient `A ⧸ I` with the quotient norm and the induced product
  `(a + I) * (b + I) = a * b + I` (`quotMul`); it is a Banach algebra because `I` is closed.
* Banach bimodule. For a seminormed space `E` with a product `m : E → E → E` (the algebra), a
  Banach `E`-bimodule is a Banach space `X` over `𝕜` (`NormedAddCommGroup`, `NormedSpace 𝕜`,
  `CompleteSpace`) with a left action `l a x = a • x` and a right action `r a x = x • a`, both
  bounded bilinear maps (`E →L[𝕜] X →L[𝕜] X`, i.e. `‖a • x‖ ≤ C ‖a‖ ‖x‖`), satisfying the
  bimodule laws `(a b) • x = a • (b • x)`, `x • (a b) = (x • a) • b` and
  `(a • x) • b = a • (x • b)` (`IsBimodule`). Neither action is required to be unital. Requiring
  the constant `C` to be `1`, as some authors do, gives an equivalent notion (renorm `X`).
* `H^1(A, X) = 0`. In degree one, the continuous Hochschild 1-cocycles `Z^1(A, X)` are the bounded
  derivations: continuous linear maps `D : A →L[𝕜] X` with `D (a b) = a • D b + D a • b`
  (`IsDerivation`), and the 1-coboundaries are the inner derivations
  `a ↦ a • x - x • a`. So `H^1(A, X) = 0` says that every bounded derivation into `X` is inner
  (`Contractible`).
* Universes. The algebra and the bimodules range over one universe `u` (any universe is allowed
  for `A`); every bimodule needed for the question lives in the universe of `A`, and
  contractibility does not depend on this choice (it is equivalent to the existence of a
  diagonal in `A ⊗̂ A`, a bimodule in the universe of `A`).
* Not stated: the request for hints, books, lectures or other references, which is not a
  mathematical claim.
-/

namespace OMA.S_mo_332031

universe u

/-- `l` (left action `l a x = a • x`) and `r` (right action `r a x = x • a`) make `X` a
bimodule over the algebra `(E, m)`. -/
def IsBimodule {𝕜 : Type} [RCLike 𝕜] {E : Type u} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (m : E → E → E) {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (l r : E →L[𝕜] X →L[𝕜] X) : Prop :=
  (∀ a b x, l (m a b) x = l a (l b x)) ∧
  (∀ a b x, r (m a b) x = r b (r a x)) ∧
  (∀ a b x, r b (l a x) = l a (r b x))

/-- `D` is a derivation: `D (a b) = a • D b + D a • b`. -/
def IsDerivation {𝕜 : Type} [RCLike 𝕜] {E : Type u} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (m : E → E → E) {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (l r : E →L[𝕜] X →L[𝕜] X) (D : E →L[𝕜] X) : Prop :=
  ∀ a b, D (m a b) = l a (D b) + r b (D a)

/-- The algebra `(E, m)` over `𝕜` is contractible: for every Banach `E`-bimodule `X`, every
bounded derivation `D : E → X` is inner, i.e. `H^1(E, X) = 0`. -/
def Contractible (𝕜 : Type) [RCLike 𝕜] (E : Type u) [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (m : E → E → E) : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (l r : E →L[𝕜] X →L[𝕜] X), IsBimodule m l r →
    ∀ D : E →L[𝕜] X, IsDerivation m l r D → ∃ x : X, ∀ a : E, D a = l a x - r a x

/-- The subspace `I` is a two-sided ideal of `A`. -/
def IsTwoSidedIdeal {𝕜 : Type} [RCLike 𝕜] {A : Type u} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    (I : Submodule 𝕜 A) : Prop :=
  ∀ a i : A, i ∈ I → a * i ∈ I ∧ i * a ∈ I

/-- The product of `A` restricted to the ideal `I`. -/
def idealMul {𝕜 : Type} [RCLike 𝕜] {A : Type u} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    (I : Submodule 𝕜 A) (hI : IsTwoSidedIdeal I) : I → I → I :=
  fun a b => ⟨(a : A) * b, (hI a b b.2).1⟩

/-- The product induced on `A ⧸ I`: `(a + I) * (b + I) = a * b + I`. -/
def quotMul {𝕜 : Type} [RCLike 𝕜] {A : Type u} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    (I : Submodule 𝕜 A) (hI : IsTwoSidedIdeal I) : A ⧸ I → A ⧸ I → A ⧸ I :=
  Quotient.map₂ (fun a b => a * b) (by
    intro a a' ha b b' hb
    have ha' : -a + a' ∈ I := QuotientAddGroup.leftRel_apply.mp ha
    have hb' : -b + b' ∈ I := QuotientAddGroup.leftRel_apply.mp hb
    apply QuotientAddGroup.leftRel_apply.mpr
    have h1 := (hI a (-b + b') hb').1
    have h2 := (hI b' (-a + a') ha').2
    have : -(a * b) + a' * b' = a * (-b + b') + (-a + a') * b' := by noncomm_ring
    rw [this]
    exact I.add_mem h1 h2)

/-- If `I` is a closed two-sided ideal of the Banach algebra `A` and both `I` and `A / I` are
contractible, then `A` is contractible. -/
theorem main : ∀ (𝕜 : Type) [RCLike 𝕜] (A : Type u) [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    (I : Submodule 𝕜 A) (hI : IsTwoSidedIdeal I), IsClosed (I : Set A) →
    Contractible 𝕜 I (idealMul I hI) → Contractible 𝕜 (A ⧸ I) (quotMul I hI) →
    Contractible 𝕜 A (fun a b => a * b) := by
  sorry

end OMA.S_mo_332031
