import Mathlib

/-!
# mo-86468: A variational principle for amenable groups

Source: https://mathoverflow.net/questions/86468
-- Credit: @max-otc

Conjecture (Valerio Capraro): let `G` be a countable amenable group and `f ∈ ℓ^∞(G)`.
Let `L`, `R` be the sets of left-, right-invariant means, and `P` the set of finitely
additive probability measures on `G`. Then for every `λ ∈ L`, the functional
`μ ∈ P ↦ ∫∫ f(xy) dμ(x) dλ(y)` attains its maximum at some `ρ ∈ R`.

Conventions: a finitely additive probability measure on `G` is identified with a mean on
`ℓ^∞(G)`, and `∫ g dμ` is `μ g`. A mean is modelled as a map `(G → ℝ) → ℝ` that is
additive, homogeneous and positive on bounded functions and sends `1` to `1`. Its values on
unbounded functions are never used. Left-invariant means satisfy `m (x ↦ g (a * x)) = m g`
and right-invariant means satisfy `m (x ↦ g (x * a)) = m g`, for all `a` and bounded `g`.
Amenability of `G` is the existence of a left-invariant mean. The functional is
`μ ↦ λ (y ↦ μ (x ↦ f (x * y)))`.
-/

namespace OMA.S_mo_86468

/-- `g` is a bounded real function on `G`. -/
def Bdd {G : Type} (g : G → ℝ) : Prop := ∃ C : ℝ, ∀ x, |g x| ≤ C

/-- `m` is a mean on `ℓ^∞(G)`, i.e. a finitely additive probability measure. -/
def IsMean {G : Type} (m : (G → ℝ) → ℝ) : Prop :=
  (∀ g h : G → ℝ, Bdd g → Bdd h → m (g + h) = m g + m h) ∧
  (∀ (c : ℝ) (g : G → ℝ), Bdd g → m (c • g) = c * m g) ∧
  (∀ g : G → ℝ, Bdd g → (∀ x, 0 ≤ g x) → 0 ≤ m g) ∧
  m (1 : G → ℝ) = 1

/-- `m` is left-invariant. -/
def IsLeftInv {G : Type} [Group G] (m : (G → ℝ) → ℝ) : Prop :=
  ∀ (a : G) (g : G → ℝ), Bdd g → m (fun x => g (a * x)) = m g

/-- `m` is right-invariant. -/
def IsRightInv {G : Type} [Group G] (m : (G → ℝ) → ℝ) : Prop :=
  ∀ (a : G) (g : G → ℝ), Bdd g → m (fun x => g (x * a)) = m g

/-- The functional `μ ↦ ∫∫ f(xy) dμ(x) dλ(y)`. -/
def Phi {G : Type} [Group G] (f : G → ℝ) (lam μ : (G → ℝ) → ℝ) : ℝ :=
  lam (fun y => μ (fun x => f (x * y)))

theorem main :
    ∀ (G : Type) [Group G] [Countable G],
      (∃ m : (G → ℝ) → ℝ, IsMean m ∧ IsLeftInv m) →
      ∀ f : G → ℝ, Bdd f →
      ∀ lam : (G → ℝ) → ℝ, IsMean lam → IsLeftInv lam →
        ∃ ρ : (G → ℝ) → ℝ, IsMean ρ ∧ IsRightInv ρ ∧
          ∀ μ : (G → ℝ) → ℝ, IsMean μ → Phi f lam μ ≤ Phi f lam ρ := by
  sorry

end OMA.S_mo_86468
