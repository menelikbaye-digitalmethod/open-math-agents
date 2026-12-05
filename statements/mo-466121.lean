import Mathlib

/-!
# MathOverflow 466121: A question about Gromov's proof of a more effective version of the main theorem

Source: https://mathoverflow.net/questions/466121
Credit: @YevhenDiachenko0

Gromov's definition: groups `Γ^i` with fixed systems of generators converge to a group `Δ` with a
fixed system of generators if there are radii `r_i → ∞` and bijections `f` from the ball `B(r_i)`
of `Δ` onto the ball of radius `r_i` of `Γ^i` with `f(δ₁ δ₂⁻¹) = f(δ₁) f(δ₂)⁻¹` whenever
`‖δ₁‖ + ‖δ₂‖ ≤ r_i`. The post asks why the following statement of Gromov holds (and how `Δ` is
constructed): an arbitrary sequence of groups `Γ^i`, each with `k` given generators, always has a
convergent subsequence.

Conventions. A group with `k` given generators is a group `G` with a generating family
`s : Fin k → G`; `‖g‖` is the word length with respect to the generators and their inverses,
i.e. the least length of a (reduced) word in the free group on `k` letters mapping to `g`; balls
are closed balls around the identity, with natural number radii. The map `f` is given on all of
`Δ` and only its restriction to the ball matters. The limit `Δ` is required to come with `k`
generators as well.
-/

namespace OMA.S_mo_466121

/-- Word length of `g` with respect to the generators `s` and their inverses. -/
noncomputable def wordNorm {G : Type} [Group G] {k : ℕ} (s : Fin k → G) (g : G) : ℕ :=
  sInf {n | ∃ w : FreeGroup (Fin k), FreeGroup.lift s w = g ∧ w.norm = n}

/-- The ball of radius `r` around the identity. -/
def ball {G : Type} [Group G] {k : ℕ} (s : Fin k → G) (r : ℕ) : Set G :=
  {g | wordNorm s g ≤ r}

/-- Gromov's convergence of the marked groups `(Γ i, s i)` to the marked group `(Δ, t)`. -/
def ConvergesTo {k : ℕ} (Γ : ℕ → Type) [∀ i, Group (Γ i)] (s : ∀ i, Fin k → Γ i)
    (Δ : Type) [Group Δ] (t : Fin k → Δ) : Prop :=
  ∃ r : ℕ → ℕ, Filter.Tendsto r Filter.atTop Filter.atTop ∧
    ∀ i, ∃ f : Δ → Γ i, Set.BijOn f (ball t (r i)) (ball (s i) (r i)) ∧
      ∀ δ₁ δ₂ : Δ, wordNorm t δ₁ + wordNorm t δ₂ ≤ r i → f (δ₁ * δ₂⁻¹) = f δ₁ * (f δ₂)⁻¹

theorem main : ∀ (k : ℕ) (Γ : ℕ → Type) [∀ i, Group (Γ i)] (s : ∀ i, Fin k → Γ i),
    (∀ i, Subgroup.closure (Set.range (s i)) = ⊤) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Δ : Type) (_ : Group Δ) (t : Fin k → Δ),
      Subgroup.closure (Set.range t) = ⊤ ∧
      ConvergesTo (fun j => Γ (φ j)) (fun j => s (φ j)) Δ t := by
  sorry

end OMA.S_mo_466121
