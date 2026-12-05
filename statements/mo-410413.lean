import Mathlib

/-!
# Simultaneously making scaled derivatives strictly convex

Source: https://mathoverflow.net/questions/410413
Credit: @RGerhardt-Pressmind

The source asks for the meaning of its condition. We propose an intrinsic
criterion for each finite order. There is no continuity assumption on the
original bijection. The zero-th coordinate determines a height chart with at
most two choices per level. In that chart a single positive weight must make
all the weighted slopes strictly increasing with positive derivative.
-/

namespace OMA.S_mo_410413

open Set
open scoped Topology

abbrev ray : Set ℝ := Ioi 0

noncomputable def profile (f : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv k (fun t : ℝ => f (x*t)) (-1)

/-- Require the classical inner derivatives rather than relying on totalization. -/
def innerExists (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ x ∈ ray, ∀ j < n, DifferentiableAt ℝ (iteratedDeriv j (fun t : ℝ => f (x*t))) (-1)

def positiveSecond (g : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ a b : ℝ, HasDerivAt g a s ∧ HasDerivAt (deriv g) b s ∧ 0 < b

def original (f : ℝ → ℝ) (n : ℕ) : Prop :=
  innerExists f n ∧ ∃ h : ℝ → ℝ, BijOn h ray ray ∧
    ∀ k ≤ n, ∀ s ∈ ray, positiveSecond (profile f k ∘ h) s

def height (J : Set ℝ) (p : ℝ → ℝ) : Prop :=
  (∀ t ∈ J, p t = t) ∨ (∀ t ∈ J, p t = -t) ∨
    (0 ∈ J ∧ ∃ m : ℝ, ∀ t ∈ J, p t = m+t^2)

/-- The clock is determined by the weight up to its additive constant.
The homeomorphism records invertibility onto the entire positive half-line. -/
def clock (J : Set ℝ) (w : ℝ → ℝ) (e : OpenPartialHomeomorph ℝ ℝ) : Prop :=
  e.source = J ∧ e.target = ray ∧ ContinuousOn w J ∧
    (∀ t ∈ J, 0 < w t ∧ HasDerivAt e (w t) t) ∧
    ∃ t₀ ∈ J, ∀ t ∈ J, e t = e t₀ + ∫ y in t₀..t, w y

def criterion (f : ℝ → ℝ) (n : ℕ) : Prop :=
  innerExists f n ∧ ∃ (J : Set ℝ) (σ w : ℝ → ℝ) (e : OpenPartialHomeomorph ℝ ℝ),
    Convex ℝ J ∧ BijOn σ J ray ∧ height J (profile f 0 ∘ σ) ∧ clock J w e ∧
      ∀ k ≤ n, ∃ v : ℝ → ℝ, ∀ t ∈ J,
        HasDerivAt (profile f k ∘ σ) (w t*v t) t ∧
          ∃ a : ℝ, 0 < a ∧ HasDerivAt v a t

theorem main : ∀ (f : ℝ → ℝ) (n : ℕ), original f n ↔ criterion f n := by
  sorry

end OMA.S_mo_410413
