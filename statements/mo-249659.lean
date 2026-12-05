import Mathlib

/-!
# Piecewise-affine approximation on a square in the Lipschitz norm

Source: https://mathoverflow.net/questions/249659
Credit: @thomasharvey94

The mesh consists of equal squares, each cut along its lower-left to upper-right
diagonal. The formula in local coordinates specifies both affine pieces and
interpolates the values at all vertices. The Lipschitz norm comprises the
uniform norm and the Lipschitz seminorm. We use the equivalent maximum norm
on the plane. No values outside the closed square enter the conclusion.
-/

namespace OMA.S_mo_249659

open Set Filter

abbrev Plane := ℝ × ℝ

def square (a b : ℝ) : Set Plane := Icc (a,a) (b,b)

noncomputable def linearPatch (f : Plane → ℝ) (x y h u v : ℝ) : ℝ :=
  if v ≤ u then
    (1-u)*f (x,y) + (u-v)*f (x+h,y) + v*f (x+h,y+h)
  else
    (1-v)*f (x,y) + (v-u)*f (x,y+h) + u*f (x+h,y+h)

def interpolates (a b : ℝ) (n : ℕ) (f g : Plane → ℝ) : Prop :=
  let h := (b-a)/(n+1 : ℕ)
  ∀ i j : Fin (n+1), ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
    let x := a+(i:ℝ)*h
    let y := a+(j:ℝ)*h
    g (x+h*u,y+h*v) = linearPatch f x y h u v

theorem main : ∀ a b : ℝ, a < b → ∀ f : Plane → ℝ, ContinuousOn f (square a b) →
    ∃ g : ℕ → Plane → ℝ,
      (∀ n, interpolates a b n f (g n) ∧ ContinuousOn (g n) (square a b)) ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ square a b, |g n x - f x| ≤ ε) ∧
      (ContDiffOn ℝ 1 f (square a b) →
        ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ square a b, ∀ y ∈ square a b,
          |(g n x - f x) - (g n y - f y)| ≤ ε * dist x y) := by
  sorry

end OMA.S_mo_249659
