import Mathlib

/-!
# Does $G$ act 2-transitively on its Bruhat-Tits building?

Source: https://mathoverflow.net/questions/316975
Credit: @zaileron
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @zaileron.

The post asks: let `k` be a finite extension of `ℚ_p` and `G` a semisimple group over `k`
acting on its Bruhat-Tits building `X`. If `x, y, x', y'` are vertices, all of the same type,
with `d(x,y) = d(x',y')`, is there `g ∈ G` with `g x = x'` and `g y = y'`?

Mathlib has neither reductive groups nor Bruhat-Tits buildings, so `main` states the claim
for the groups `G = SL_n` (`n ≥ 2`), over every finite extension `K` of `ℚ_p` (every prime
`p`), using the standard lattice model of the building of `SL_n(K)`. This is the part of the
post that is formalized; other semisimple groups are not.

Conventions.
* `K` is a field with a norm extending the `p`-adic norm (`NormedAlgebra ℚ_[p] K`) and finite
  dimensional over `ℚ_[p]`; that norm is the unique absolute value extending `‖·‖_p`.
  The valuation ring is `O = {a : ‖a‖ ≤ 1}`.
* For a basis `e` of `K^n` and `c : Fin n → K`, `box e c` is the `O`-span of the vectors
  `c i • e i`. Every `O`-lattice in `K^n` is `box e 1` for some basis `e`. A vertex of the
  building is the homothety class of a lattice; `main` works with lattice representatives,
  and `g x = x'` reads `g L = a • L'` for some `a ≠ 0` in `K`. `G(K) = SL_n(K)` acts by
  matrix-vector multiplication.
* By the elementary divisor theorem, any two lattices `L, M` have a common adapted basis:
  `L = box e 1`, `M = box e c` with all `c i ≠ 0`, and the norms `‖c i‖` are determined by the
  pair. The type of the class of `M` relative to that of `L` is `v(∏ c i) mod n`, so the two
  classes have the same type iff `‖∏ c i‖ = ‖z‖ ^ n` for some nonzero `z` (`SameType`).
* In the apartment of `e`, the class of `box e c` sits at the point `(v(c i))_i` modulo the
  diagonal, and the building metric there is the Weyl-invariant Euclidean metric, unique up to
  a positive constant. Writing `v(c i) = -log ‖c i‖ / log (1 / ‖π‖)`, the squared distance is,
  up to a positive constant depending only on `K`, the sum of `(log ‖c i‖ - mean)^2`
  (`SqDist`). Equality of distances is therefore `∃ r, SqDist L M r ∧ SqDist L' M' r`;
  the constant does not affect it.
-/

namespace OMA.S_mo_316975

/-- The `O`-span of the vectors `c i • e i`, where `O` is the closed unit ball of `K`. -/
def box {K : Type} [NormedField K] {n : ℕ} (e : Module.Basis (Fin n) K (Fin n → K))
    (c : Fin n → K) : Set (Fin n → K) :=
  {v | ∃ x : Fin n → K, (∀ i, ‖x i‖ ≤ 1) ∧ v = ∑ i, (x i * c i) • e i}

/-- The lattices `X` and `Y` represent vertices of the same type. -/
def SameType {K : Type} [NormedField K] {n : ℕ} (X Y : Set (Fin n → K)) : Prop :=
  ∃ (e : Module.Basis (Fin n) K (Fin n → K)) (c : Fin n → K), (∀ i, c i ≠ 0) ∧
    X = box e 1 ∧ Y = box e c ∧ ∃ z : K, z ≠ 0 ∧ ‖∏ i, c i‖ = ‖z‖ ^ n

/-- `r` is the squared building distance (up to a fixed positive constant) between the
vertices represented by the lattices `X` and `Y`. -/
def SqDist {K : Type} [NormedField K] {n : ℕ} (X Y : Set (Fin n → K)) (r : ℝ) : Prop :=
  ∃ (e : Module.Basis (Fin n) K (Fin n → K)) (c : Fin n → K), (∀ i, c i ≠ 0) ∧
    X = box e 1 ∧ Y = box e c ∧
    r = ∑ i, (Real.log ‖c i‖ - (∑ j, Real.log ‖c j‖) / n) ^ 2

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K]
      [FiniteDimensional ℚ_[p] K] (n : ℕ), 2 ≤ n →
      ∀ X Y X' Y' : Set (Fin n → K),
        SameType X Y → SameType X X' → SameType X Y' →
        (∃ r : ℝ, SqDist X Y r ∧ SqDist X' Y' r) →
        ∃ (g : Matrix.SpecialLinearGroup (Fin n) K) (a b : K), a ≠ 0 ∧ b ≠ 0 ∧
          Matrix.mulVec (g : Matrix (Fin n) (Fin n) K) '' X = (fun v => a • v) '' X' ∧
          Matrix.mulVec (g : Matrix (Fin n) (Fin n) K) '' Y = (fun v => b • v) '' Y' := by
  sorry

end OMA.S_mo_316975
