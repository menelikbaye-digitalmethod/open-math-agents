import Mathlib

/-!
# A165542: permutations avoiding 4231 and 4123 have a non-D-finite generating function

Source: https://oeis.org/A165542

Credit: @max-otc

The OEIS conjectures that the g.f. of a(n), the number of permutations of length n avoiding 4231 and 4123 (offset 0, a(0)=1), is non-D-finite.
D-finiteness of the g.f. is stated in its standard equivalent form: the coefficient sequence is P-recursive, i.e. there are polynomials c_0..c_d, not all zero, with sum_i c_i(n) a(n+i) = 0 for all n ≥ 0.
Pattern containment: sigma contains p if there are four positions, increasing, whose values are order-isomorphic to p.
Not stated here: nothing omitted.
-/

namespace OMA.S_oeis_a165542

/-- `σ` contains the pattern `p` (a map `Fin 4 → Fin 4`, one-line notation, 0-indexed). -/
def Contains {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin 4 → Fin 4) : Prop :=
  ∃ f : Fin 4 → Fin n, StrictMono f ∧ ∀ x y, σ (f x) < σ (f y) ↔ p x < p y

/-- The pattern 4231. -/
def p4231 : Fin 4 → Fin 4 := ![3, 1, 2, 0]

/-- The pattern 4123. -/
def p4123 : Fin 4 → Fin 4 := ![3, 0, 1, 2]

/-- Number of permutations of length `n` avoiding 4231 and 4123. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {σ : Equiv.Perm (Fin n) | ¬ Contains σ p4231 ∧ ¬ Contains σ p4123}

theorem main : ¬ ∃ d : ℕ, ∃ c : Fin (d + 1) → Polynomial ℤ, (∃ i, c i ≠ 0) ∧
    ∀ n : ℕ, ∑ i : Fin (d + 1), (c i).eval (n : ℤ) * (a (n + i) : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a165542
