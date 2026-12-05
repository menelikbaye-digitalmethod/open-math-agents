import Mathlib

/-!
# Stable periodic orbits for three equal masses

Source: https://mathoverflow.net/questions/417099
-- Credit: @max-otc

The asker's claim: for three equal masses under inverse-square gravity there is a
periodic orbit that is stable in the asker's sense. (The asker believes, for example,
that the figure-eight and the known equal-mass families are stable.) The stability
notion is Lyapunov stability modulo rotations, restricted to perturbations that keep
the centre of mass fixed.

Conventions:
* Planar case, `E = ℝ²`, unit masses, `G = 1`. The acceleration of body `i` is
  `∑_{j ≠ i} (x_j - x_i) / ‖x_j - x_i‖³`.
* A solution is a pair `(q, v)` of position and velocity functions, collision-free,
  with `q' = v` and `v' = acc q`.
* Periodic orbit `O`: a solution on all of `ℝ` with a period `T > 0`. The generating
  point is `t₀ = 0` (without loss of generality, by time translation).
* Stability: for every `ε > 0` there is `δ > 0` such that every solution on `[0, ∞)`
  whose initial state is within `δ` of the generating point, with the same centre of
  mass and total momentum as the generating point (sum of positions and sum of
  velocities, the constraint keeping the centre of mass from drifting), satisfies the
  following. For every `t ≥ 0` there is an orthogonal map `R` of `E` (a unitary
  transformation) and a time `s` such that `R` applied to the state at time `t` is
  within `ε` of the orbit state at time `s`. Distance is the product sup-metric on
  `(Fin 3 → E) × (Fin 3 → E)`.
-/

namespace OMA.S_mo_417099

/-- The plane. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

/-- Gravitational acceleration of body `i` for unit masses and `G = 1`. -/
noncomputable def acc (x : Fin 3 → E) (i : Fin 3) : E :=
  ∑ j ∈ Finset.univ.erase i, (‖x j - x i‖ ^ 3)⁻¹ • (x j - x i)

/-- `(q, v)` is a collision-free solution of the three-body problem on the time set `S`. -/
def IsSolOn (S : Set ℝ) (q v : ℝ → Fin 3 → E) : Prop :=
  ∀ t ∈ S, (∀ i j, i ≠ j → q t i ≠ q t j) ∧
    ∀ i, HasDerivWithinAt (fun s => q s i) (v t i) S t ∧
      HasDerivWithinAt (fun s => v s i) (acc (q t) i) S t

theorem main :
    ∃ q v : ℝ → Fin 3 → E, IsSolOn Set.univ q v ∧
      (∃ T : ℝ, 0 < T ∧ ∀ t, q (t + T) = q t ∧ v (t + T) = v t) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ q' v' : ℝ → Fin 3 → E, IsSolOn (Set.Ici 0) q' v' →
          ∑ i, q' 0 i = ∑ i, q 0 i →
          ∑ i, v' 0 i = ∑ i, v 0 i →
          dist (q' 0, v' 0) (q 0, v 0) < δ →
          ∀ t : ℝ, 0 ≤ t → ∃ R : E ≃ₗᵢ[ℝ] E, ∃ s : ℝ,
            dist ((fun i => R (q' t i)), (fun i => R (v' t i))) (q s, v s) < ε := by
  sorry

end OMA.S_mo_417099
