import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Prod.Basic

/-!
# Permutative Yang-Baxter monoids

Source: https://mathoverflow.net/questions/320157
Credit: @yhay81

The question considers a map `T : X² → X²`. An element `1 ∈ X` is an identity if
`T(1, x) = (x, 1)` and `T(x, 1) = (1, x)` for all `x`. `T` satisfies the Yang-Baxter equation if
`(T × 1_X) ∘ (1_X × T) ∘ (T × 1_X) = (1_X × T) ∘ (T × 1_X) ∘ (1_X × T)` on `X³`, and `T` is
permutative if it satisfies the Yang-Baxter equation, has an identity `1`, and for all `x, y`
there is some `n` with `Tⁿ(x, y) = (1, r)` for some `r ∈ X`. The question then says: "Observe
that if `(X, T)` is permutative, then the identity `1` is unique." That observation is stated
here: if `T` is permutative with identity `1`, then every identity of `T` equals `1`.

Not stated here: the rest of the question (Yang-Baxter monoids built from elementary
embeddings `V_λ → V_λ` and the questions asked about them).
-/

namespace OMA.S_mo_320157

/-- `e` is an identity of `T`. -/
def IsIdentity {X : Type} (T : X × X → X × X) (e : X) : Prop :=
  ∀ x, T (e, x) = (x, e) ∧ T (x, e) = (e, x)

/-- `T × 1_X` on `X³ = X × X × X`. -/
def T₁ {X : Type} (T : X × X → X × X) (p : X × X × X) : X × X × X :=
  ((T (p.1, p.2.1)).1, (T (p.1, p.2.1)).2, p.2.2)

/-- `1_X × T` on `X³ = X × X × X`. -/
def T₂ {X : Type} (T : X × X → X × X) (p : X × X × X) : X × X × X :=
  (p.1, (T (p.2.1, p.2.2)).1, (T (p.2.1, p.2.2)).2)

/-- The Yang-Baxter equation. -/
def YangBaxter {X : Type} (T : X × X → X × X) : Prop :=
  ∀ p, T₁ T (T₂ T (T₁ T p)) = T₂ T (T₁ T (T₂ T p))

/-- `T` is permutative with identity `one`. -/
def Permutative {X : Type} (T : X × X → X × X) (one : X) : Prop :=
  YangBaxter T ∧ IsIdentity T one ∧ ∀ x y : X, ∃ (n : ℕ) (r : X), T^[n] (x, y) = (one, r)

/-- The identity of a permutative map is unique. -/
theorem main :
    ∀ (X : Type) (T : X × X → X × X) (one e : X),
      Permutative T one → IsIdentity T e → e = one := by
  sorry

end OMA.S_mo_320157
