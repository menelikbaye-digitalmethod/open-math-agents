import Mathlib

/-!
# Centrally invariant means and amenability

Source: https://mathoverflow.net/questions/97728
Credit: @petepp2

Let `G` be a countable discrete group. Say that `f ∈ ℓ^∞(G)` has a centrally invariant mean if
there is a finitely additive probability measure `μ` on `G × G` with
`∫ f(xgy) dμ(x,y) = ∫ f(xy) dμ(x,y)` for all `g ∈ G`. Question 1: if every `f ∈ ℓ^∞(G)` has a
centrally invariant mean, must `G` be amenable?

We state the positive answer. A finitely additive probability measure is encoded by its integral, a
mean: a functional on bounded functions `G × G → ℝ` that is additive, homogeneous, positive and
normalized. Amenability is expressed by Følner's condition.
-/

namespace OMA.S_mo_97728

/-- `f` is bounded. -/
def Bdd {α : Type} (f : α → ℝ) : Prop := ∃ C : ℝ, ∀ a, |f a| ≤ C

/-- `μ` is a mean on bounded functions on `α`. -/
def IsMean {α : Type} (μ : (α → ℝ) → ℝ) : Prop :=
  (∀ f g, Bdd f → Bdd g → μ (f + g) = μ f + μ g) ∧ (∀ (c : ℝ) f, Bdd f → μ (c • f) = c * μ f) ∧
    (∀ f, Bdd f → (∀ a, 0 ≤ f a) → 0 ≤ μ f) ∧ μ (fun _ => 1) = 1

/-- Følner's condition (amenability of the discrete group `G`). -/
def Folner (G : Type) [Group G] : Prop :=
  ∀ (S : Finset G) (ε : ℝ), 0 < ε → ∃ F : Finset G, F.Nonempty ∧
    ∀ s ∈ S, (((fun x => s * x) '' (F : Set G)) \ (F : Set G)).ncard < ε * F.card

/-- MathOverflow 97728, Question 1: if every bounded function on a countable group has a centrally
invariant mean, the group is amenable. -/
theorem main : ∀ (G : Type) [Group G] [Countable G],
    (∀ f : G → ℝ, Bdd f → ∃ μ : (G × G → ℝ) → ℝ, IsMean μ ∧
      ∀ g : G, μ (fun p => f (p.1 * g * p.2)) = μ (fun p => f (p.1 * p.2))) →
    Folner G := by
  sorry

end OMA.S_mo_97728
