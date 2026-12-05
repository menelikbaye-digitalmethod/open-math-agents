import Mathlib

/-!
# Is there a model category structure for C-homotopy?

Source: https://mathoverflow.net/questions/492323
Credit: @bry789123-star

Two continuous maps f, g : X → Y are C-homotopic if there are a connected space Z, points
z₀, z₁ of Z and a continuous h : Z × X → Y with h(z₀, x) = f(x) and h(z₁, x) = g(x); a map
f : X → Y is a C-homotopy equivalence if some g : Y → X makes f ∘ g C-homotopic to id_Y and
g ∘ f C-homotopic to id_X. The post states that C-homotopy equivalences satisfy 2-out-of-3:
for f : X → Y and g : Y → W, if two of f, g, g ∘ f are C-homotopy equivalences, so is the third.
That claim is stated here (all spaces in `Type`). The post's question, whether a model category
structure with these weak equivalences exists, is not what is stated.
-/

namespace OMA.S_mo_492323

/-- `f` and `g` are C-homotopic. -/
def CHomotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f g : C(X, Y)) : Prop :=
  ∃ (Z : Type) (_ : TopologicalSpace Z), ConnectedSpace Z ∧
    ∃ (z₀ z₁ : Z) (h : C(Z × X, Y)), (∀ x, h (z₀, x) = f x) ∧ (∀ x, h (z₁, x) = g x)

/-- `f` is a C-homotopy equivalence. -/
def CHomotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : Prop :=
  ∃ g : C(Y, X), CHomotopic (f.comp g) (ContinuousMap.id Y) ∧
    CHomotopic (g.comp f) (ContinuousMap.id X)

theorem main : ∀ (X Y W : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    (f : C(X, Y)) (g : C(Y, W)),
    (CHomotopyEquiv f → CHomotopyEquiv g → CHomotopyEquiv (g.comp f)) ∧
    (CHomotopyEquiv f → CHomotopyEquiv (g.comp f) → CHomotopyEquiv g) ∧
    (CHomotopyEquiv g → CHomotopyEquiv (g.comp f) → CHomotopyEquiv f) := by
  sorry

end OMA.S_mo_492323
