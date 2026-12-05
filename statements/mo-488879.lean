import Mathlib

/-!
# Upper bounds on the index of the Bhargava factorial

Source: https://mathoverflow.net/questions/488879

Let `D` be a Dedekind domain whose nonzero ideals all have finite index, with fraction field
`K`, and let `X ⊆ D` be an infinite subset. Write `n!_D^X` for the Bhargava factorial ideal and
`[n]_D^X = n!_D^X / (n-1)!_D^X` for its index. The question asks whether, also when `X ≠ D`,
there is a constant `c_D^X` (independent of `n`) with `log [n]_D^X ≤ c_D^X · log n`.

## Formalization

* Bhargava factorial ideal. We use Bhargava's characterization (Bhargava, *P-orderings and
  polynomial functions on arbitrary subsets of Dedekind rings*, J. reine angew. Math. 490
  (1997)): the coefficients of `x^n` of the polynomials `f ∈ K[x]` of degree `≤ n` with
  `f(X) ⊆ D` form the fractional ideal `(n!_D^X)⁻¹`. Since `n!_D^X` is invertible, it equals
  the colon ideal `{d ∈ D | d · (n!_D^X)⁻¹ ⊆ D}`. This is `factorialIdeal D X n` below.
  (For `X = D = ℤ` it is the ideal `(n!)`.)
* Index. For an ideal `I` the index `[D : I]` is `Nat.card (D ⧸ I)`, and
  `[n]_D^X = [D : n!_D^X] / [D : (n-1)!_D^X]` (the index is multiplicative and
  `(n-1)!_D^X ∣ n!_D^X`). This is `bhargavaIndex D X n`, a real number; it is only used
  for `n ≥ 2`, so the natural subtraction `n - 1` is harmless.
* Main statement: for every such `D` and every infinite `X ⊆ D` there exist `c : ℝ` and a
  threshold `N` with `log [n]_D^X ≤ c · log n` for all `n ≥ max N 2`. (Allowing a threshold `N`
  only weakens the claim, and the range `n ≥ 2` avoids the degenerate value `log 1 = 0`;
  for `n ≥ 2`, `log n > 0` so this is the same as a uniform bound.)
-/

namespace OMA.S_mo_488879

open Polynomial

variable (D : Type) [CommRing D]

/-- Coefficients of `x^n` of the polynomials `f ∈ K[x]` (with `K` the fraction field of `D`)
of degree `≤ n` that map `X` into `D`. -/
def lcSet (X : Set D) (n : ℕ) : Set (FractionRing D) :=
  {a | ∃ f : (FractionRing D)[X], f.natDegree ≤ n ∧ f.coeff n = a ∧
    ∀ x ∈ X, f.eval (algebraMap D (FractionRing D) x) ∈ (algebraMap D (FractionRing D)).range}

/-- The Bhargava factorial ideal `n!_D^X`, as the colon ideal `(D : (n!_D^X)⁻¹)`. -/
def factorialIdeal (X : Set D) (n : ℕ) : Ideal D where
  carrier := {d | ∀ a ∈ lcSet D X n,
    algebraMap D (FractionRing D) d * a ∈ (algebraMap D (FractionRing D)).range}
  add_mem' := by
    intro d e hd he a ha
    rw [map_add, add_mul]
    exact Subring.add_mem _ (hd a ha) (he a ha)
  zero_mem' := by
    intro a _
    rw [map_zero, zero_mul]
    exact Subring.zero_mem _
  smul_mem' := by
    intro c d hd a ha
    rw [smul_eq_mul, map_mul, mul_assoc]
    exact Subring.mul_mem _ ⟨c, rfl⟩ (hd a ha)

/-- The index `[n]_D^X = [D : n!_D^X] / [D : (n-1)!_D^X]` of the Bhargava factorial. -/
noncomputable def bhargavaIndex (X : Set D) (n : ℕ) : ℝ :=
  (Nat.card (D ⧸ factorialIdeal D X n) : ℝ) / (Nat.card (D ⧸ factorialIdeal D X (n - 1)) : ℝ)

/-- Affirmative answer to the question: for every Dedekind domain `D` with finite residue
rings and every infinite `X ⊆ D`, `log [n]_D^X = O(log n)`. -/
theorem main : ∀ (D : Type) [CommRing D] [IsDedekindDomain D],
    (∀ I : Ideal D, I ≠ ⊥ → Finite (D ⧸ I)) →
    ∀ X : Set D, X.Infinite →
    ∃ c : ℝ, ∃ N : ℕ, ∀ n : ℕ, 2 ≤ n → N ≤ n →
      Real.log (bhargavaIndex D X n) ≤ c * Real.log (n : ℝ) := by
  sorry

end OMA.S_mo_488879
