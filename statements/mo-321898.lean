import Mathlib.Logic.Function.Basic
import Mathlib.Data.Prod.Basic

/-!
# Is the action of free self-distributive algebras on racks computable in polynomial time?

Source: https://mathoverflow.net/questions/321898
Credit: @yhay81

The source defines a rack as an algebra `(X, *, *⁻¹)` with `x * (y * z) = (x * y) * (x * z)`
and `x * (x *⁻¹ y) = x *⁻¹ (x * y) = y`, says that `T : X² → X²` satisfies the Yang–Baxter
equation if `(1 × T) ∘ (T × 1) ∘ (1 × T) = (T × 1) ∘ (1 × T) ∘ (T × 1)` on `X³`, and states as
an example: "if `(X, *, *⁻¹)` is a rack and `T(x, y) = (x * y, x)`, then `T` always satisfies
the Yang–Baxter equation". That example is stated here, with both rack axioms as hypotheses as
in the source (only the first is needed). `X³` is `X × (X × X)`.

Not stated here: the actual question, whether the induced braid group actions (and the action
of free self-distributive algebras on finite racks) are computable in polynomial time.
-/

namespace OMA.S_mo_321898

/-- `T(x, y) = (x * y, x)`. -/
def T {X : Type} (op : X → X → X) (p : X × X) : X × X := (op p.1 p.2, p.1)

/-- `T × 1` on `X³`. -/
def T1 {X : Type} (op : X → X → X) (q : X × X × X) : X × X × X :=
  ((T op (q.1, q.2.1)).1, (T op (q.1, q.2.1)).2, q.2.2)

/-- `1 × T` on `X³`. -/
def oneT {X : Type} (op : X → X → X) (q : X × X × X) : X × X × X := (q.1, T op q.2)

/-- For a rack, `T(x, y) = (x * y, x)` satisfies the Yang–Baxter equation. -/
theorem main :
    ∀ (X : Type) (op opInv : X → X → X),
      (∀ x y z, op x (op y z) = op (op x y) (op x z)) →
      (∀ x y, op x (opInv x y) = y ∧ opInv x (op x y) = y) →
        oneT op ∘ T1 op ∘ oneT op = T1 op ∘ oneT op ∘ T1 op := by
  sorry

end OMA.S_mo_321898
