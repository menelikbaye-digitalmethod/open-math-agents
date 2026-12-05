import Mathlib

/-!
# Normalized Laplacian under vertex contraction

Source: https://mathoverflow.net/questions/76711

When vertices are contracted by adding their incident weights and retaining
internal edges as loop weight, the normalized Laplacian Rayleigh quotient
on the quotient is exactly the original quotient on functions constant
on the contracted fibers. Consequently the normalized algebraic
connectivity cannot decrease. Its variational definition is used below,
with at least two quotient vertices of positive degree.
-/

namespace OMA.S_mo_76711

open scoped BigOperators

def contraction {X Y : Type*} [Fintype X] [DecidableEq Y]
    (q : X → Y) (w : X → X → ℝ) (a b : Y) : ℝ :=
  ∑ x, if q x = a then ∑ y, if q y = b then w x y else 0 else 0

def degree {X : Type*} [Fintype X] (w : X → X → ℝ) (a : X) : ℝ :=
  ∑ b, w a b

noncomputable def energy {X : Type*} [Fintype X] (w : X → X → ℝ) (f : X → ℝ) : ℝ :=
  ∑ a, ∑ b, w a b * ((f a - f b)^2 / 2)

def mass {X : Type*} [Fintype X] (w : X → X → ℝ) (f : X → ℝ) : ℝ :=
  ∑ a, degree w a * f a ^ 2

def meanNumerator {X : Type*} [Fintype X] (w : X → X → ℝ) (f : X → ℝ) : ℝ :=
  ∑ a, degree w a * f a

def quotientValues {X : Type*} [Fintype X] (w : X → X → ℝ) : Set ℝ :=
  {r | ∃ f, meanNumerator w f = 0 ∧ 0 < mass w f ∧ r = energy w f / mass w f}

noncomputable def algebraicConnectivity {X : Type*} [Fintype X]
    (w : X → X → ℝ) : ℝ :=
  sInf (quotientValues w)

theorem main : ∀ {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (q : X → Y) (w : X → X → ℝ),
    (∀ x y, 0 ≤ w x y) → (∀ x y, w x y = w y x) →
    (∀ a, 0 < degree (contraction q w) a) → (∃ a b : Y, a ≠ b) →
    (∀ f : Y → ℝ,
      energy (contraction q w) f = energy w (f ∘ q) ∧
      mass (contraction q w) f = mass w (f ∘ q) ∧
      meanNumerator (contraction q w) f = meanNumerator w (f ∘ q)) ∧
    algebraicConnectivity w ≤ algebraicConnectivity (contraction q w) := by
  sorry

end OMA.S_mo_76711
