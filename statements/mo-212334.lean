import Mathlib

/-! # Is any blow-up of smooth subvarieties always an extremal contraction?
Source: https://mathoverflow.net/questions/212334

The numerical formulation uses the standard geometric data for a blow-up of a
smooth complex projective variety along a proper smooth center. `P` and `Q`
index points upstairs and downstairs, `C` indexes integral projective curves
upstairs, `v` is their numerical class in real `N₁`, and `pts` gives their
points. `H` is intersection with the pullback of an ample divisor downstairs.
The degree formula for a curve not collapsed by the blow-up is the projection
formula with positive degree and positive ample degree. The center components
are indexed by `I`, with codimensions `r`. The exceptional locus is the union
of their inverse images for `r ≥ 2`: the blow-up is locally an isomorphism
along divisorial components. `Line i p c` describes a projective line through
`p` in the projective-space fiber over component `i`. Its two degree data are
the degree of the pulled-back canonical divisor and the degree of the
exceptional divisor of that component (the latter is minus one, by the
tautological bundle on the fiber). `K` is canonical intersection upstairs,
with the standard canonical divisor formula for the blow-up, expressed here
on these lines. The zero face is allowed.
-/
namespace OMA.S_mo_212334

def effectiveCone {C V : Type*} [AddCommMonoid V] [Module ℝ V] (v : C → V) : Set V :=
  {x | ∃ (n : ℕ) (c : Fin n → C) (a : Fin n → ℝ),
    (∀ j, 0 ≤ a j) ∧ x = ∑ j, a j • v (c j)}

theorem main :
    ∀ {P Q C I V : Type} [AddCommGroup V] [Module ℝ V]
      [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
      [T2Space V] [FiniteDimensional ℝ V]
      (π : P → Q) (pts : C → Set P) (v : C → V)
      (r : I → ℕ) (Z : I → Set Q) (Line : I → P → C → Prop)
      (H K Kpull : V →ₗ[ℝ] ℝ) (E : I → V →ₗ[ℝ] ℝ),
      (∀ i, 1 ≤ r i) →
      (∀ c, ∃ p, p ∈ pts c) →
      (∀ c, (∃ q, ∀ p ∈ pts c, π p = q) → H (v c) = 0) →
      (∀ c, ¬ (∃ q, ∀ p ∈ pts c, π p = q) →
        ∃ (d : ℕ) (b : ℝ), 0 < d ∧ 0 < b ∧ H (v c) = (d : ℝ) * b) →
      (∀ i p, 2 ≤ r i → π p ∈ Z i → ∃ c, Line i p c) →
      (∀ i p c, Line i p c → p ∈ pts c ∧
        (∀ p' ∈ pts c, π p' = π p) ∧ Kpull (v c) = 0 ∧ E i (v c) = -1) →
      (∀ i p c, Line i p c → K (v c) = Kpull (v c) + ((r i : ℝ) - 1) * E i (v c)) →
      let NE := closure (effectiveCone v)
      ∃ F : Set V,
        (∃ L : V →ₗ[ℝ] ℝ, (∀ x ∈ NE, 0 ≤ L x) ∧
          F = {x ∈ NE | L x = 0}) ∧
        (∀ x ∈ NE, ∀ y ∈ NE, x + y ∈ F → x ∈ F ∧ y ∈ F) ∧
        (∀ c, v c ∈ F ↔ ∃ q, ∀ p ∈ pts c, π p = q) ∧
        (∀ p, (∃ i, 2 ≤ r i ∧ π p ∈ Z i) →
          ∃ c, p ∈ pts c ∧ (∀ p' ∈ pts c, π p' = π p) ∧
            v c ∈ F ∧ K (v c) < 0) := by
  sorry

end OMA.S_mo_212334
