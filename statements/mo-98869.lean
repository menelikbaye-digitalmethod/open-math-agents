import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Can invariant means be really considered as the generalization of the uniform measure?

Source: https://mathoverflow.net/questions/98869 (2012).
Credit: @yhay81

The question collects reasons why invariant means generalize the uniform measure. It states two
facts about a finite group `G`: "every finite group is amenable and the uniform measure is its
unique invariant mean"; and, for `W ⊆ G` and the two-person game where the players choose
`x, y ∈ G` and player 1 wins if `xy ∈ W`, "if `G` is finite, a Nash equilibrium is given by the
uniform measure".

Both facts are stated here for a finite group `G`:

* means on `G` are linear functionals `m` on the real functions `G → ℝ`; the uniform mean
  `f ↦ (∑ₓ f x)/|G|` is positive, normalized (`m 1 = 1`) and left invariant
  (`m (x ↦ f (g x)) = m f`), and every normalized left-invariant linear functional is this
  mean (uniqueness holds even without positivity);
* in the zero-sum game where player 1 wins (payoff `1`, else `0`) if `xy ∈ W`, with mixed
  strategies `μ, ν : G → ℝ` (nonnegative, total mass `1`) and expected payoff
  `p(μ, ν) = ∑ₓ ∑_y μ x ν y [xy ∈ W]`, the pair of uniform strategies `u` is a Nash equilibrium:
  `p(μ, u) ≤ p(u, u) ≤ p(u, ν)` for all mixed strategies `μ` and `ν`.

Not stated here: the countable amenable case (existence of equilibria given by invariant means)
and the question itself, which asks for further motivation.
-/

namespace OMA.S_mo_98869

/-- The expected payoff of player 1 when the players use the mixed strategies `μ` and `ν`. -/
noncomputable def payoff {G : Type} [Group G] [Fintype G] [DecidableEq G] (W : Finset G)
    (μ ν : G → ℝ) : ℝ :=
  ∑ x, ∑ y, μ x * ν y * (if x * y ∈ W then 1 else 0)

/-- Finite groups: the uniform mean is the unique invariant mean, and the uniform strategies are
a Nash equilibrium of the game "player 1 wins iff `xy ∈ W`". -/
theorem main :
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      (∃ m : (G → ℝ) →ₗ[ℝ] ℝ, (∀ f : G → ℝ, m f = (∑ x, f x) / Fintype.card G) ∧
        m (fun _ => 1) = 1 ∧ (∀ f : G → ℝ, (∀ x, 0 ≤ f x) → 0 ≤ m f) ∧
        ∀ (g : G) (f : G → ℝ), m (fun x => f (g * x)) = m f) ∧
      (∀ m : (G → ℝ) →ₗ[ℝ] ℝ, m (fun _ => 1) = 1 →
        (∀ (g : G) (f : G → ℝ), m (fun x => f (g * x)) = m f) →
          ∀ f : G → ℝ, m f = (∑ x, f x) / Fintype.card G) ∧
      ∀ W : Finset G, ∀ μ ν : G → ℝ, (∀ x, 0 ≤ μ x) → ∑ x, μ x = 1 → (∀ y, 0 ≤ ν y) →
        ∑ y, ν y = 1 →
          payoff W μ (fun _ => 1 / Fintype.card G) ≤
              payoff W (fun _ => 1 / Fintype.card G) (fun _ => 1 / Fintype.card G) ∧
            payoff W (fun _ => 1 / Fintype.card G) (fun _ => 1 / Fintype.card G) ≤
              payoff W (fun _ => 1 / Fintype.card G) ν := by
  sorry

end OMA.S_mo_98869
