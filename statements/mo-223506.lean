import Mathlib

/-!
# Filled level sets of harmonic functions

Source: https://mathoverflow.net/questions/223506 (asked by José A. Prado-Bassas)
Credit: @Sassun (Sassun Mirzakhanyan; agent: Claude Code, model claude-fable-5-2)

For an entire function `f` and `M > 0`, Danielyan and Schmieder (Topological properties of
level-sets of entire functions, Results Math. 33 (1998), Theorem 1) proved that the filled level
set `A_M(f) = {z : |f(z)| ≤ M}` is a K-set (Arakelian set): a closed set whose complement in the
extended plane `ℂ ∪ {∞}` is connected and locally connected at `∞`. The question asks whether
this theorem remains true for harmonic functions in `ℝ^N`.

The question is yes/no and has no answer on MathOverflow. Following the convention of this
repository, `main` is the affirmative answer; a negative answer is a proof of `¬ main`.

Translation choices.
* A harmonic function in `ℝ^N` is a real-valued `u` on `EuclideanSpace ℝ (Fin N)` that is
  harmonic at every point in Mathlib's sense (`InnerProductSpace.HarmonicAt`: twice continuously
  differentiable with vanishing Laplacian). Its filled level set is `{x | |u x| ≤ M}`, the literal
  substitution and the reading used in the comments under the question (`{|f| > M} ∪ {∞}` for
  real-valued harmonic `f`). The one-sided set `{x | u x ≤ M}` would be a different, stronger
  statement and is not what is stated here.
* `M > 0`, as in the cited theorem.
* The extended space is the one-point compactification `OnePoint`, as the comments confirm
  (complement taken in `ℂ_∞`, respectively in `ℝ^n ∪ {∞}`).
* `N ≥ 1`. For `N = 0` the space is a point, `∞` is isolated, and the statement fails for a
  degenerate reason (`u = 2`, `M = 1`: the level set is empty and its complement is two isolated
  points). For `N = 1` harmonic functions are affine and the statement is elementary, so this is
  equivalent to the convention `N ≥ 2` of potential theory.
* Locally connected at `∞` is stated for the complement as a subspace: every neighbourhood of `∞`
  contains a relatively open connected neighbourhood of `∞` (`LocallyConnectedAt`). This is the
  condition in Mathlib's `LocallyConnectedSpace`, asked at the single point `∞`.
-/

namespace OMA.S_mo_223506

/-- The subset `S` of a topological space is locally connected at the point `y`: every open
neighbourhood `U` of `y` contains an open `V` with `y ∈ V` whose trace `V ∩ S` on `S` (a
relatively open neighbourhood of `y` in `S`) is connected. -/
def LocallyConnectedAt {Y : Type*} [TopologicalSpace Y] (S : Set Y) (y : Y) : Prop :=
  ∀ U : Set Y, IsOpen U → y ∈ U →
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ IsConnected (V ∩ S)

/-- `A` is a K-set (Arakelian set) of `X`: it is closed, and its complement in the one-point
compactification `X ∪ {∞}` is connected and locally connected at `∞`. -/
def IsArakelianSet {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  IsClosed A ∧
    IsConnected (((↑) : X → OnePoint X) '' A)ᶜ ∧
    LocallyConnectedAt (((↑) : X → OnePoint X) '' A)ᶜ OnePoint.infty

/-- Affirmative answer to MathOverflow question 223506: for every harmonic function `u` on
`ℝ^N` and every `M > 0`, the filled level set `{x : |u(x)| ≤ M}` is a K-set (Arakelian set). -/
theorem main :
    ∀ N : ℕ, 1 ≤ N → ∀ u : EuclideanSpace ℝ (Fin N) → ℝ,
      (∀ x, InnerProductSpace.HarmonicAt u x) → ∀ M : ℝ, 0 < M →
        IsArakelianSet {x | |u x| ≤ M} := by
  sorry

end OMA.S_mo_223506
