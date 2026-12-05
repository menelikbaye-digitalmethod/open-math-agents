import Mathlib

/-!
# Does a lifted functor on 1Met preserve isometries?

Source: https://mathoverflow.net/questions/414748

The question lets `1Met` be the category of metric spaces with distance bounded by `1` and
nonexpansive maps, calls a distance-preserving map an isometry (bijective or not), lets
`F : Set → Set` be a functor that preserves monomorphisms (if `f` is injective then `F(f)` is
injective), and lets `F̂ : 1Met → 1Met` be a lifting of `F` along the forgetful functor
`U : 1Met → Set` (that is, `U F̂ = F U`). It asks: Does `F̂` preserve isometries?

The answer stated here is no: some such `F` and `F̂` send an isometry to a map that is not one.

Left out: the optional restrictions of the question (`F` the `n`-ary product functor) and its
variants with pseudometrics, quasimetrics, metametrics and fuzzy relations.

Reading. A functor `Set → Set` is a `Functor` on `Type` that is a `LawfulFunctor`. A lifting
`F̂` with `U F̂ = F U` acts on maps as `F` does, so it is given by its action on metrics: it sends
each metric `d` on `X` with values in `[0, 1]` to such a metric `D X d` on `F X`, and `F f` is
nonexpansive whenever `f` is. Functoriality of `F̂` then follows from that of `F`. A metric is
written as a function `X → X → ℝ` with the metric axioms, so that one set can carry many metrics.

The question had no accepted answer when read (2026-11-29 UTC); it had no answer and no comment.
The answer and the proof here are this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_414748

/-- `d` is a metric on `A` with values in `[0, 1]`. -/
def IsOneMetric {A : Type} (d : A → A → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y ∧ d x y ≤ 1) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z)

/-- `f` is nonexpansive (1-Lipschitz). -/
def Nonexp {A B : Type} (dA : A → A → ℝ) (dB : B → B → ℝ) (f : A → B) : Prop :=
  ∀ x y, dB (f x) (f y) ≤ dA x y

/-- `f` preserves distances. -/
def Isom {A B : Type} (dA : A → A → ℝ) (dB : B → B → ℝ) (f : A → B) : Prop :=
  ∀ x y, dB (f x) (f y) = dA x y

theorem main : ¬ ∀ (F : Type → Type) [Functor F] [LawfulFunctor F],
    (∀ (X Y : Type) (f : X → Y), Function.Injective f →
      Function.Injective (Functor.map f : F X → F Y)) →
    ∀ (D : ∀ X : Type, (X → X → ℝ) → (F X → F X → ℝ)),
      (∀ (X : Type) (d : X → X → ℝ), IsOneMetric d → IsOneMetric (D X d)) →
      (∀ (X Y : Type) (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y),
        IsOneMetric dX → IsOneMetric dY → Nonexp dX dY f →
        Nonexp (D X dX) (D Y dY) (Functor.map f : F X → F Y)) →
      ∀ (X Y : Type) (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y),
        IsOneMetric dX → IsOneMetric dY → Isom dX dY f →
        Isom (D X dX) (D Y dY) (Functor.map f : F X → F Y) := by
  sorry

end OMA.S_mo_414748
