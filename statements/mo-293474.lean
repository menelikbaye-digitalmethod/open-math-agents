import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

/-!
# Observing a random walk through a finite statistic

Source: https://mathoverflow.net/questions/293474 (Ofir Gorodetsky).
Credit: @davidNbreslauer

A law on a conjugacy class and a conjugacy-invariant observable are as in
the question. The discrepancy is the full L1 distance, without a factor of
one half. A freely chosen part of the discrepancy is summed exactly on each
fibre; the rest is bounded by its squared fibre averages. This includes any
choice of resolved character modes. The final identity computes the residual
energy from the Gram matrix of their sums on fibres. Nonreal characters can
be represented by their real and imaginary parts.

For a related homogeneous-space projection see Evita Nestoridi and Sam
Olesker-Taylor, Electron. J. Probab. 29 (2024), 158, arXiv:2209.12859.
-/

namespace OMA.S_mo_293474

open Finset
open scoped BigOperators

noncomputable section

variable {G H I : Type*} [Fintype G] [Fintype H] [DecidableEq H]

/-- The fibre of a possibly nonsurjective observation. -/
def fiber (F : G → H) (h : H) : Finset G := univ.filter (fun g => F g = h)

/-- Pushforward of a signed mass on the group. -/
def push (F : G → H) (r : G → ℝ) (h : H) : ℝ := ∑ g ∈ fiber F h, r g

/-- Observed L1 norm, without a factor of 1/2. -/
def observed (F : G → H) (r : G → ℝ) : ℝ := ∑ h, |push F r h|

/-- The contribution of an empty fibre is zero. -/
def energy (F : G → H) (r : G → ℝ) : ℝ :=
  ∑ h, (push F r h)^2 / ((fiber F h).card : ℝ)

def gram (F : G → H) (φ : I → G → ℝ) (i j : I) : ℝ :=
  ∑ h, push F (φ i) h * push F (φ j) h / ((fiber F h).card : ℝ)

/-- Distribution after k independent steps, starting at the identity. -/
def walk [Group G] [DecidableEq G] (Q : G → ℝ) : ℕ → G → ℝ
  | 0, g => if g = 1 then 1 else 0
  | k+1, g => ∑ x, walk Q k x * Q (x⁻¹ * g)

def discrepancy [Group G] [DecidableEq G] (Q : G → ℝ) (k : ℕ) (g : G) : ℝ :=
  walk Q k g - 1 / (Fintype.card G : ℝ)

/-- A general estimate for the discrepancy seen through a class function.
The visible low part is arbitrary, allowing a tradeoff between an exact
calculation and a projected quadratic bound for residual modes. -/
theorem main :
    ∀ (G H : Type) [Group G] [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
      (Q : G → ℝ) (F : G → H) (c : G) (k : ℕ),
      (∀ g, 0 ≤ Q g) → (∑ g, Q g) = 1 →
      (∀ g, Q g ≠ 0 → IsConj c g) →
      (∀ x y, IsConj x y → F x = F y) →
      ∀ l : G → ℝ,
      let d := discrepancy Q k
      let r := fun g => d g - l g
      observed F d ≤ observed F l + Real.sqrt ((Fintype.card G : ℝ) * energy F r) ∧
      energy F r ≤ (∑ g, r g ^ 2) ∧
      ∀ (I : Type) [Fintype I] (a : I → ℝ) (φ : I → G → ℝ),
        (∀ g, r g = ∑ i, a i * φ i g) →
        energy F r = ∑ i, ∑ j, a i * a j * gram F φ i j := by
  sorry

end
end OMA.S_mo_293474
