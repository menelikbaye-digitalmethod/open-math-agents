import Mathlib

/-!
# Connectedness of a union of balls attached to an even unimodular lattice

Source: https://mathoverflow.net/questions/218984
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Question (few_reps, MathOverflow 218984, 2015). Let `L` be a maximal integral lattice in the
euclidean `(ℝ^{8m}, q)`, so that the associated bilinear form `b(u, v) = q(u + v) - q(u) - q(v)`,
restricted to `L`, is even and has discriminant `1`. Define
`X(L) = ⋃_{s > 0} ⋃_{q(x) ≡ 1 mod s} B(x / s, 1 / s)`,
where `s` runs over the natural numbers, `x` over `L`, and `B(c, δ)` is the open ball of radius `δ`
centred at `c`. Question 1: is `X(L)` connected?

The asker checked the cases `m = 1, 2, 3`, notes that the answer does not depend on the choice of
`L`, and that the question is equivalent to the connectedness of the Coxeter graph of the maximal
integral Lorentzian lattice `II_{1,8m+1}` (Question 2).

`main` states the affirmative answer for every `m ≥ 1`. A disproof is an `m ≥ 1` and a maximal
integral lattice `L` in `ℝ^{8m}` for which `X(L)` is not connected.

Conventions:
* `q x = ‖x‖ ^ 2` is the euclidean quadratic form on `EuclideanSpace ℝ (Fin (8 * m))`, and
  `b u v = q (u + v) - q u - q v`, which is `2 ⟪u, v⟫`.
* Maximal integral is read as the source's parenthesis describes it: `L` is an additive subgroup on
  which `q` takes integer values (so `b` is integral and even on `L`) and which contains every `y`
  with `b x y ∈ ℤ` for all `x ∈ L` (so `L` is its own `b`-dual: discriminant `1`). Such a subgroup is
  automatically discrete and of full rank. Equivalently `L = E / √2` for an even unimodular lattice
  `E` in the usual normalization; with this scaling the balls `B(x / s, 1 / s)` are the shadows, in
  the upper half-space model, of the root mirrors of `II_{1,8m+1}`, as in the source's Question 2.
* `q x ≡ 1 mod s` is a congruence of integers, since `q x` is an integer for `x ∈ L`.
-/

namespace OMA.S_mo_218984

/-- The euclidean quadratic form `q x = ‖x‖ ^ 2`. -/
noncomputable def q {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ 2

/-- The associated bilinear form `b u v = q (u + v) - q u - q v`. -/
noncomputable def b {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  q (u + v) - q u - q v

/-- `L` is a maximal integral lattice: `q` is integer valued on `L`, and `L` contains every vector
whose `b`-products with all of `L` are integers. -/
def IsMaximalIntegral {n : ℕ} (L : AddSubgroup (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ x ∈ L, ∃ k : ℤ, q x = k) ∧
    ∀ y : EuclideanSpace ℝ (Fin n), (∀ x ∈ L, ∃ k : ℤ, b x y = k) → y ∈ L

/-- `X(L)`: the union of the open balls `B(x / s, 1 / s)` over the natural numbers `s > 0` and the
vectors `x ∈ L` with `q x ≡ 1 mod s`. -/
def X {n : ℕ} (L : AddSubgroup (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ s : ℕ, ⋃ (_ : 0 < s), ⋃ x ∈ L, ⋃ (_ : ∃ k : ℤ, q x = k ∧ k ≡ 1 [ZMOD s]),
    Metric.ball ((s : ℝ)⁻¹ • x) (s : ℝ)⁻¹

/-- For every `m ≥ 1` and every maximal integral lattice `L` in `ℝ^{8m}`, `X(L)` is connected. -/
theorem main :
    ∀ m : ℕ, 0 < m → ∀ L : AddSubgroup (EuclideanSpace ℝ (Fin (8 * m))),
      IsMaximalIntegral L → IsConnected (X L) := by
  sorry

end OMA.S_mo_218984
