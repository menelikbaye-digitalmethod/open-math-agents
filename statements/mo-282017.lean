import Mathlib

/-!
# MathOverflow 282017: Ramsey number conjectures?

Source: https://mathoverflow.net/questions/282017
Credit: Sudharsan Rajendiran

The asker conjectures four inequalities between two-color Ramsey numbers `R(r, s)`:

1. `R(r - 1, s) + R(r, s - 1) < R(r, s) + R(r - 1, s - 1)`;
2. `R(r - 1, s) + R(r, s - 1) ≤ 2 * (R(r, s) - R(r - 1, s - 1))`;
3. `R(r, s - 1) < R(r, s) - R(r - 1, s - 1) < R(r - 1, s)` for `r > s > 3`;
4. `R(r, r) ≤ R(r - 1, r - 1) + R(r - 1, r)` for `r > 4`.

We state their conjunction. Conventions: `R(r, s)` is the least `n` such that every simple graph on
`Fin n` has an `r`-clique or an independent set of size `s` (an `s`-clique of the complement);
it is the `sInf` of the set of such `n`, which is nonempty by Ramsey's theorem. The question gives no
range for conjectures 1 and 2; we assume `r ≥ 2` and `s ≥ 2`, since for `r = 1` or `s = 1` both
sides involve the degenerate values `R(0, k) = 0` and conjecture 1 fails trivially
(e.g. `r = 1`, `s = 2`). Subtraction in conjectures 2 and 3 is taken in `ℤ`.
-/

namespace OMA.S_mo_282017

/-- Every simple graph on `n` vertices has an `r`-clique or an independent set of size `s`. -/
def Arrows (r s n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), (∃ t : Finset (Fin n), G.IsNClique r t) ∨
    (∃ t : Finset (Fin n), Gᶜ.IsNClique s t)

/-- The two-color Ramsey number `R(r, s)`. -/
noncomputable def R (r s : ℕ) : ℤ :=
  ((sInf {n : ℕ | Arrows r s n} : ℕ) : ℤ)

theorem main :
    (∀ r s : ℕ, 2 ≤ r → 2 ≤ s →
      R (r - 1) s + R r (s - 1) < R r s + R (r - 1) (s - 1)) ∧
    (∀ r s : ℕ, 2 ≤ r → 2 ≤ s →
      R (r - 1) s + R r (s - 1) ≤ 2 * (R r s - R (r - 1) (s - 1))) ∧
    (∀ r s : ℕ, s < r → 3 < s →
      R r (s - 1) < R r s - R (r - 1) (s - 1) ∧ R r s - R (r - 1) (s - 1) < R (r - 1) s) ∧
    (∀ r : ℕ, 4 < r → R r r ≤ R (r - 1) (r - 1) + R (r - 1) r) := by
  sorry

end OMA.S_mo_282017
