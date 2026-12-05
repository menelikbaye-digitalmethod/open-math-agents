import Mathlib

/-!
# Dense orbits for a rational map

Claim (MathOverflow question, asked as an open question): for every complex
rational map `f`, the set `D(f)` of points `z ∈ ℂ` whose forward orbit
`{f^n(z) : n ≥ 1}` has closure equal to the Julia set `J(f)` contains no arc
(no subset of `ℂ` homeomorphic to `[0,1]`).

Conventions:
* `f = P / Q` with `P, Q : ℂ[X]` coprime, acting on the Riemann sphere
  `OnePoint ℂ`. Every degree is allowed, including constant and Möbius maps.
* `J(f)` is the set of points of the sphere with no open neighbourhood on which
  the family of iterates `{f^n}` is normal. Normal means every sequence of
  iterates has a subsequence converging locally uniformly in the chordal
  metric; a limit equal to `∞` is allowed.
* The orbit closure is taken in the Riemann sphere.

Source: https://mathoverflow.net/questions/447404
-- Credit: @max-otc
-/

namespace OMA.S_mo_447404

open OnePoint

open scoped Classical in
/-- The rational map `P / Q` on the Riemann sphere (`P`, `Q` coprime). -/
noncomputable def ratMap (P Q : Polynomial ℂ) : OnePoint ℂ → OnePoint ℂ
  | ∞ =>
    if P.degree < Q.degree then ((0 : ℂ) : OnePoint ℂ)
    else if P.degree = Q.degree then ((P.leadingCoeff / Q.leadingCoeff : ℂ) : OnePoint ℂ)
    else ∞
  | (z : ℂ) =>
    if Q.eval z = 0 then ∞ else ((P.eval z / Q.eval z : ℂ) : OnePoint ℂ)

/-- Chordal distance on the Riemann sphere. -/
noncomputable def chordal : OnePoint ℂ → OnePoint ℂ → ℝ
  | (z : ℂ), (w : ℂ) => 2 * ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2))
  | (z : ℂ), ∞ => 2 / Real.sqrt (1 + ‖z‖ ^ 2)
  | ∞, (w : ℂ) => 2 / Real.sqrt (1 + ‖w‖ ^ 2)
  | ∞, ∞ => 0

/-- The family of iterates of `f` is normal on `U`: every sequence of iterates has a
subsequence converging uniformly (chordal metric) on every compact subset of `U`. -/
def NormalOn (f : OnePoint ℂ → OnePoint ℂ) (U : Set (OnePoint ℂ)) : Prop :=
  ∀ s : ℕ → ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : OnePoint ℂ → OnePoint ℂ,
    ∀ K : Set (OnePoint ℂ), K ⊆ U → IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k ≥ N, ∀ x ∈ K, chordal (f^[s (φ k)] x) (g x) < ε

/-- The Julia set: points with no open neighbourhood on which the iterates are normal. -/
def julia (f : OnePoint ℂ → OnePoint ℂ) : Set (OnePoint ℂ) :=
  {w | ∀ U : Set (OnePoint ℂ), IsOpen U → w ∈ U → ¬ NormalOn f U}

/-- `D(f)`: points `z ∈ ℂ` whose forward orbit `{f^n(z) : n ≥ 1}` is dense in `J(f)`. -/
def denseOrbitSet (f : OnePoint ℂ → OnePoint ℂ) : Set ℂ :=
  {z | closure {w : OnePoint ℂ | ∃ n : ℕ, 1 ≤ n ∧ w = f^[n] (z : OnePoint ℂ)} = julia f}

theorem main :
    ∀ P Q : Polynomial ℂ, IsCoprime P Q →
      ∀ A : Set ℂ, Nonempty (A ≃ₜ Set.Icc (0 : ℝ) 1) →
        ¬ (A ⊆ denseOrbitSet (ratMap P Q)) := by
  sorry

end OMA.S_mo_447404
