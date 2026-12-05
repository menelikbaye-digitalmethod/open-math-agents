import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.LinearAlgebra.Pi

/-!
# Proof of the Baker–Campbell–Hausdorff formula without universal enveloping algebras or matrix representations

Source: https://mathoverflow.net/questions/503819

We use the formal version of the question. An arc in the Lie algebra has zero
constant term. Its entry at index `n` is the coefficient of `t^(n+1)`.
An arc in the group starts at the identity. The group exponential and logarithm
give inverse maps between these two kinds of arcs.

`ArcCalculus` describes the formal Lie-group operations used in the proof.
The adjoint action is the infinitesimal action of conjugation. The right
logarithmic velocity is the translate of the derivative `t d/dt` to the identity
by right multiplication. The structure records the product rule, the
one-parameter subgroup identity, and the first-order terms at scalar parameter
zero. Polynomial dependence on this auxiliary scalar holds coefficientwise for
formal Taylor series.

For a Lie group, the group of arcs is the inverse limit of its groups of jets
at the identity. The local exponential and logarithm induce inverse maps on
these jets. The linear term of the adjoint jet is the defining differential
of the adjoint action. The linear term of the velocity jet comes from the
identity differential of the exponential at the origin. The parameter
`s` enters through `s • z`, so at any fixed degree in `t` only finitely
many powers of `s` contribute. The theorem concerns the formal coefficients
in all degrees.

One sequence in the free rational Lie algebra on two generators gives the
coefficients in every degree and every formal Lie group. Interpreting the two
generators as `x` and `y` uses only linear combinations and Lie brackets.
-/

namespace OMA.S_mo_503819
universe u v

/-- Positive-degree coefficients in a single formal parameter. -/
abbrev Arc (L : Type*) := ℕ → L

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

def linearArc (x : L) : Arc L
  | 0 => x
  | _ + 1 => 0

def arcBracket (u v : Arc L) : Arc L
  | 0 => 0
  | n + 1 => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ⁅u p.1, v p.2⁆

def euler (z : Arc L) : Arc L := fun n => (n + 1 : ℚ) • z n

/-- Formal exponential coordinates and the first-order group calculus. -/
structure ArcCalculus (L G : Type*) [LieRing L] [LieAlgebra ℚ L] [Group G] where
  exp : Arc L ≃ G
  exp_zero : exp 0 = 1
  exp_add_line (z : Arc L) (s r : ℚ) :
    exp ((s + r) • z) = exp (s • z) * exp (r • z)
  adjoint : G → Arc L →ₗ[ℚ] Arc L
  adjoint_one (w : Arc L) : adjoint 1 w = w
  adjoint_mul (g h : G) (w : Arc L) : adjoint (g * h) w = adjoint g (adjoint h w)
  velocity : G → Arc L
  velocity_mul (g h : G) :
    velocity (g * h) = velocity g + adjoint g (velocity h)
  adjoint_scalar_jet (z w : Arc L) (n : ℕ) (f : L →ₗ[ℚ] ℚ) :
    ∃ p : Polynomial ℚ,
      (∀ s : ℚ, p.eval s = f (adjoint (exp (s • z)) w n)) ∧
      p.coeff 1 = f (arcBracket z w n)
  velocity_scalar_jet (z : Arc L) (n : ℕ) (f : L →ₗ[ℚ] ℚ) :
    ∃ p : Polynomial ℚ,
      (∀ s : ℚ, p.eval s = f (velocity (exp (s • z)) n)) ∧
      p.coeff 1 = f (euler z n)

noncomputable def evaluate (x y : L) : FreeLieAlgebra ℚ Bool →ₗ⁅ℚ⁆ L :=
  FreeLieAlgebra.lift ℚ fun b => if b then y else x

/-- The universal formal BCH series, interpreted in the Lie algebra itself. -/
theorem main :
    let X := FreeLieAlgebra.of ℚ false
    let Y := FreeLieAlgebra.of ℚ true
    ∃ series : Arc (FreeLieAlgebra ℚ Bool),
      series 0 = X + Y ∧
      series 1 = (1 / 2 : ℚ) • ⁅X, Y⁆ ∧
      series 2 = (1 / 12 : ℚ) • ⁅X, ⁅X, Y⁆⁆ - (1 / 12 : ℚ) • ⁅Y, ⁅X, Y⁆⁆ ∧
      ∀ (L : Type u) (G : Type v) [LieRing L] [LieAlgebra ℚ L] [Group G]
          (c : ArcCalculus L G) (x y : L),
        c.exp.symm (c.exp (linearArc x) * c.exp (linearArc y)) =
          fun n => evaluate x y (series n) := by
  sorry

end OMA.S_mo_503819
