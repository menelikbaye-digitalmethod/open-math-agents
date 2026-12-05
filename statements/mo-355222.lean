import Mathlib

/-!
# MathOverflow 355222: Cardinal numbers and the Bolzano-Weierstrass theorem

Source: https://mathoverflow.net/questions/355222
Credit: @YevhenDiachenko0

The post defines, for a cardinal kappa, the principles M(kappa) (every sequence of functions
f_n : kappa -> R has a subsequence that is eventually monotonic at each point) and BW(kappa)
(every pointwise bounded sequence f_n : kappa -> R has a pointwise convergent subsequence), states
the Proposition `M(kappa) implies BW(kappa) for each cardinal kappa`, and asks whether its proof
can be completed or fixed.

Conventions. A cardinal is represented by a type `κ : Type` (functions on kappa only depend on
its cardinality). A subsequence is an infinite set `A` of indices, as in the post's notation
`(f_n)_{n ∈ A}`; eventually monotonic means monotone or antitone on `A ∩ [N, ∞)` for some `N`;
convergence along `A` is convergence along the filter `atTop ⊓ 𝓟 A`.
The post glosses `pointwise bounded` as: for each `n` the set `{f_n(α) : α ∈ κ}` is bounded. This
differs from the standard meaning (for each `α` the set `{f_n(α) : n}` is bounded), so both readings
are covered: the Proposition holds for every `κ` with the standard meaning (`BW`), and it fails
(already for `κ` a one-point type) with the gloss as written (`BWGloss`).
-/

namespace OMA.S_mo_355222

open Filter Topology

/-- `M(κ)`: every sequence `(f_n : κ → ℝ)` has a subsequence `(f_n)_{n ∈ A}` (`A ⊆ ℕ` infinite)
such that for each `α` the sequence `(f_n(α))_{n ∈ A}` is eventually monotonic. -/
def M (κ : Type) : Prop :=
  ∀ f : ℕ → κ → ℝ, ∃ A : Set ℕ, A.Infinite ∧
    ∀ α : κ, ∃ N : ℕ, MonotoneOn (fun n => f n α) (A ∩ Set.Ici N) ∨
      AntitoneOn (fun n => f n α) (A ∩ Set.Ici N)

/-- The subsequence `(f_n)_{n ∈ A}` is pointwise convergent. -/
def PointwiseConvergentAlong {κ : Type} (f : ℕ → κ → ℝ) (A : Set ℕ) : Prop :=
  ∀ α : κ, ∃ l : ℝ, Tendsto (fun n => f n α) (atTop ⊓ 𝓟 A) (𝓝 l)

/-- `BW(κ)` with the standard meaning of pointwise bounded:
for each `α` the set `{f_n(α) : n ∈ ℕ}` is bounded. -/
def BW (κ : Type) : Prop :=
  ∀ f : ℕ → κ → ℝ, (∀ α : κ, ∃ C : ℝ, ∀ n : ℕ, |f n α| ≤ C) →
    ∃ A : Set ℕ, A.Infinite ∧ PointwiseConvergentAlong f A

/-- `BW(κ)` with the gloss written in the post:
for each `n` the set `{f_n(α) : α ∈ κ}` is bounded. -/
def BWGloss (κ : Type) : Prop :=
  ∀ f : ℕ → κ → ℝ, (∀ n : ℕ, ∃ C : ℝ, ∀ α : κ, |f n α| ≤ C) →
    ∃ A : Set ℕ, A.Infinite ∧ PointwiseConvergentAlong f A

theorem main : (∀ κ : Type, M κ → BW κ) ∧ ¬ (∀ κ : Type, M κ → BWGloss κ) := by
  sorry

end OMA.S_mo_355222
