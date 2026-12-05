import Mathlib

/-!
# Uniqueness of convex central configurations in the planar four-body problem

Source: https://arxiv.org/abs/2303.00201 (Sun, Xie and You, On the uniqueness of convex central
configurations in the planar 4-body problem, 2023)
Credit: @K0-3A

The paper gives a computer-assisted proof, for masses `(m₁, 1, m₃, m₄)` with
`(m₁, m₃, m₄) ∈ [0.6, 1]³`, "of the conjecture that there exists a unique convex central
configuration for any four fixed positive masses in a given order" (abstract). The introduction
attributes it to Albouy, Cabral and Santos, Some problems on the classical n-body problem
(Celest. Mech. Dyn. Astron. 113, 2012), Problem 10: "there is only one convex central configuration
for any four fixed positive masses in a given order". The paper's conclusion leaves general masses
open (it expects the conjecture to hold for all masses). The conjecture is also credited to Albouy,
Fu and Sun. `main` is the conjecture for all positive masses.

Status: a later preprint, T. S. Tomar, Uniqueness of four-body convex central configurations for all
masses (arXiv:2609.35632, 2026, not refereed), announces a proof for all positive masses and every
cyclic order (the expected positive answer, also called the Simó–Yoccoz conjecture). So this is
stated as a (recently claimed) known result.

Definitions, from the paper.
* A configuration `q₁, ..., q₄` in the plane is central for the masses `m` if
  `∑_{j ≠ i} m_i m_j (q_j - q_i) / r_ij³ = -λ m_i (q_i - c)` for all `i`, with `c` the centre of mass
  and a constant `λ` (which is then positive). Dividing by `m_i > 0`, this is the definition
  `IsCentralConfiguration` of the merged statement `wpc-smale-6-central-configurations`, reused
  here verbatim (plane `ℂ`, no collisions, one real constant `l = -λ`).
* "By (strict) convexity we mean that no body is contained inside or on the convex hull of the other
  three bodies." "In a given order": the bodies are the vertices of a strictly convex quadrilateral
  in a prescribed cyclic order; here `q 0, q 1, q 2, q 3` counterclockwise, i.e. every three
  consecutive vertices make a strict left turn (`ConvexInOrder`). For four points this is exactly a
  strictly convex quadrilateral traversed counterclockwise (a crossed quadrilateral has turns of
  both signs). Every other order is obtained by relabelling the masses, which `main` covers.
* "Two central configurations are equivalent if they can be related by rigid motions or scalings";
  configurations are counted up to equivalence. On counterclockwise convex configurations this is
  `q' = a q + b` with `a ∈ ℂ` nonzero (a reflection reverses the orientation, so it never relates
  two of them).
* "There exists a unique" is stated as existence plus uniqueness up to equivalence. (Existence of a
  convex central configuration for every order is classical, MacMillan and Bartky 1932; the open
  part is uniqueness.)
* Numerical sanity check: with equal masses the square `1, i, -1, -i` satisfies the equation (residual
  `1e-16`, `l ≈ -0.957`) and is counterclockwise convex in this order; its reverse and the crossed
  order `1, -1, i, -i` are not.
-/

namespace OMA.S_arxiv_2303_00201

open Finset

/-- The centre of mass of the configuration `q` with masses `m` (as in
`statements/wpc-smale-6-central-configurations.lean`). -/
noncomputable def centreOfMass {n : ℕ} (m : Fin n → ℝ) (q : Fin n → ℂ) : ℂ :=
  (∑ k, m k)⁻¹ • ∑ k, m k • q k

/-- `q` is a (planar, collision-free) central configuration for the masses `m` (as in
`statements/wpc-smale-6-central-configurations.lean`). -/
def IsCentralConfiguration {n : ℕ} (m : Fin n → ℝ) (q : Fin n → ℂ) : Prop :=
  Function.Injective q ∧ ∃ l : ℝ, ∀ i,
    ∑ j ∈ univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i) = l • (q i - centreOfMass m q)

/-- The cross product of two plane vectors (twice the signed area of the triangle they span). -/
def cross (u v : ℂ) : ℝ :=
  u.re * v.im - u.im * v.re

/-- `q 0, q 1, q 2, q 3` are the vertices of a strictly convex quadrilateral, in this cyclic order,
counterclockwise: every three consecutive vertices make a strict left turn. -/
def ConvexInOrder (q : Fin 4 → ℂ) : Prop :=
  ∀ i : Fin 4, 0 < cross (q (i + 1) - q i) (q (i + 2) - q i)

/-- Conjecture (Albouy–Cabral–Santos, Problem 10): for any four positive masses in a given order
there is a unique convex central configuration, up to rotation, scaling and translation. -/
theorem main :
    ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) →
      ∃ q, IsCentralConfiguration m q ∧ ConvexInOrder q ∧
        ∀ q', IsCentralConfiguration m q' → ConvexInOrder q' →
          ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q' i = a * q i + b := by
  sorry

end OMA.S_arxiv_2303_00201
