import Mathlib

/-!
# $p$-capacity of the closure

Source: https://mathoverflow.net/questions/401401
Credit: @lucataco

For a compact set `K` and a bounded open set `Ω ⊆ ℝ^n`, the question defines the condenser
capacity `Cap_p(K, Ω) = inf { ∫_Ω |∇u|^p dx : u ∈ C_c^∞(Ω), u ≥ 1 on K }`, and, following
Heinonen, Kilpeläinen and Martio, for every set `A` the inner capacity
`Cap*_p(A, Ω) = sup { Cap_p(K, Ω) : K ⊆ A compact }` and for every `E ⊆ Ω` the capacity
`Cap_p(E, Ω) = inf { Cap*_p(A, Ω) : E ⊆ A ⊆ Ω, A open }` (which agrees with the condenser
capacity on compact sets). The asker notes that in general `Cap_p(A, Ω) ≠ Cap_p(closure A, Ω)`
for an open set `A` with `closure A ⊆ Ω`, asks for which open sets the two quantities coincide,
and in an edit asks precisely: do the two quantities coincide if `A` has smooth boundary?

Status on the page: no answer and no comment.

`main` states the affirmative answer to the edited question: for every dimension `n`, every
exponent `p > 1` (the range `1 < p < ∞` of Heinonen, Kilpeläinen and Martio), every bounded open
`Ω ⊆ ℝ^n` and every open `A` with `closure A ⊆ Ω` and smooth boundary,
`Cap_p(A, Ω) = Cap_p(closure A, Ω)`, both sides computed with the general definition above.
Conventions: `ℝ^n` is `EuclideanSpace ℝ (Fin n)`; `|∇u(x)|` is the operator norm of
`fderiv ℝ u x`, which equals the Euclidean length of the gradient; `u ∈ C_c^∞(Ω)` means `u` is
smooth with compact support and `tsupport u ⊆ Ω`; integrals are lower Lebesgue integrals and all
capacities take values in `[0, ∞]`. Smooth boundary is encoded by a global smooth defining
function: `A = {x | φ x < 0}` with `φ` smooth and `dφ ≠ 0` wherever `φ = 0`, so that the
boundary of `A` is the regular level set `{φ = 0}` (for bounded `A` this is equivalent to the
usual local graph definition). The hypothesis that `A` is open is then redundant but kept, as in
the question. Not stated: the open-ended first question (a characterisation of all open sets
for which the equality holds).

The proof file proves `main`: it pushes `closure A` into a compact sublevel set `{φ ≤ -s} ⊆ A`
by a map `x ↦ x - t V(x)` close to the identity, where `V` is a cut-off gradient of `φ`, and
composes test functions with that map, controlling the energy by the change of variables formula.
-/

namespace OMA.S_mo_401401

/-- The ambient space `ℝ^n`. -/
abbrev Rn (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- `u` is admissible for the condenser `(K, Ω)`: `u ∈ C_c^∞(Ω)` and `u ≥ 1` on `K`. -/
def Admissible {n : ℕ} (K Ω : Set (Rn n)) (u : Rn n → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω ∧
    ∀ x ∈ K, 1 ≤ u x

/-- The `p`-Dirichlet energy `∫_Ω |∇u|^p dx`. -/
noncomputable def energy {n : ℕ} (p : ℝ) (Ω : Set (Rn n)) (u : Rn n → ℝ) : ENNReal :=
  ∫⁻ x in Ω, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ p)

/-- The condenser capacity `Cap_p(K, Ω)` (used for compact `K`). -/
noncomputable def capK {n : ℕ} (p : ℝ) (K Ω : Set (Rn n)) : ENNReal :=
  ⨅ (u : Rn n → ℝ) (_ : Admissible K Ω u), energy p Ω u

/-- The inner capacity `Cap*_p(A, Ω) = sup { Cap_p(K, Ω) : K ⊆ A compact }`. -/
noncomputable def capStar {n : ℕ} (p : ℝ) (A Ω : Set (Rn n)) : ENNReal :=
  ⨆ (K : Set (Rn n)) (_ : K ⊆ A ∧ IsCompact K), capK p K Ω

/-- The capacity `Cap_p(E, Ω) = inf { Cap*_p(U, Ω) : E ⊆ U ⊆ Ω, U open }`. -/
noncomputable def cap {n : ℕ} (p : ℝ) (E Ω : Set (Rn n)) : ENNReal :=
  ⨅ (U : Set (Rn n)) (_ : E ⊆ U ∧ U ⊆ Ω ∧ IsOpen U), capStar p U Ω

theorem main :
    ∀ (n : ℕ) (p : ℝ), 1 < p → ∀ (Ω A : Set (Rn n)), IsOpen Ω → Bornology.IsBounded Ω →
      IsOpen A → closure A ⊆ Ω →
      (∃ φ : Rn n → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧
        A = {x | φ x < 0} ∧ ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0) →
      cap p A Ω = cap p (closure A) Ω := by
  sorry

end OMA.S_mo_401401
