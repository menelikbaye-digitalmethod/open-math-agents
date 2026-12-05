import Mathlib

/-!
# MathOverflow 153191: Suprema and infima in spaces ordered by non-normal cones

Source: https://mathoverflow.net/questions/153191
Credit: @YevhenDiachenko0

A cone `K` in a Banach space `V` (closed, stable under multiplication by nonnegative reals,
`K ∩ (-K) = {0}`) orders `V` by `a ≤ b ↔ b - a ∈ K`. The Lemma of the post says: if `K` is solid
(nonempty interior) and normal, and a net `x` converges in norm to `xlim` and all tail infima
`xm α = inf {x β | α ≤ β}` and tail suprema `xp α = sup {x β | α ≤ β}` exist, then `xm → xlim` and
`xp → xlim`. The post asks: is there an example in which all hypotheses of the Lemma hold except
normality of the cone, and for which the conclusion fails? `main` states that such an example exists.

Conventions: `V` is a real complete normed space. The cone is also required to be closed under
addition (the post omits this, but it is needed for `≤` to be a partial order; it only makes the
existence claim stronger). Non-normality is stated explicitly: there is no constant `C` with
`‖x‖ ≤ C * ‖y‖` whenever `0 ≤ x ≤ y`. A net is a map on a nonempty directed preorder `ι`, with
convergence along `atTop`. Suprema and infima are least upper / greatest lower bounds for the cone
order (`IsSupK`, `IsInfK`). The conclusion fails means: not both `xm → xlim` and `xp → xlim`.
-/

namespace OMA.S_mo_153191

open Filter Topology

/-- `IsSupK K S s`: `s` is the least upper bound of `S` for the order `a ≤ b ↔ b - a ∈ K`. -/
def IsSupK {V : Type} [AddCommGroup V] (K : Set V) (S : Set V) (s : V) : Prop :=
  (∀ a ∈ S, s - a ∈ K) ∧ ∀ u : V, (∀ a ∈ S, u - a ∈ K) → u - s ∈ K

/-- `IsInfK K S s`: `s` is the greatest lower bound of `S` for the order `a ≤ b ↔ b - a ∈ K`. -/
def IsInfK {V : Type} [AddCommGroup V] (K : Set V) (S : Set V) (s : V) : Prop :=
  (∀ a ∈ S, a - s ∈ K) ∧ ∀ u : V, (∀ a ∈ S, a - u ∈ K) → s - u ∈ K

theorem main :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : CompleteSpace V)
      (K : Set V),
      IsClosed K ∧ (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) ∧ (∀ a : ℝ, 0 ≤ a → ∀ x ∈ K, a • x ∈ K) ∧
      (∀ x, x ∈ K → -x ∈ K → x = 0) ∧ (interior K).Nonempty ∧
      (¬ ∃ C : ℝ, ∀ x y : V, x ∈ K → y - x ∈ K → ‖x‖ ≤ C * ‖y‖) ∧
      ∃ (ι : Type) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
        (x xm xp : ι → V) (xlim : V),
        Tendsto x atTop (𝓝 xlim) ∧
        (∀ α, IsInfK K {v | ∃ β, α ≤ β ∧ x β = v} (xm α)) ∧
        (∀ α, IsSupK K {v | ∃ β, α ≤ β ∧ x β = v} (xp α)) ∧
        ¬ (Tendsto xm atTop (𝓝 xlim) ∧ Tendsto xp atTop (𝓝 xlim)) := by
  sorry

end OMA.S_mo_153191
