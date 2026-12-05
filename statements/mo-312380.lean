import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

/-!
# Is the finite projective plane stable as an extremal set system?

Source: https://mathoverflow.net/questions/312380.
Credit: @yhay81

The question considers a family `Σ` of `n` subsets of the universe `[n]`, each of size `k`,
any two of which meet in at most one element. It says that it is easy to see that the largest
possible `k` (for suitable `n`) is attained when `Σ` is a finite projective plane, and then
asks for stability results: whether families with `k` close to the maximum must be close to a
projective plane.

Stated here is the easy extremal claim, in its precise form:

* for every such family with `n ≥ 1`, `k (k - 1) ≤ n - 1` (two different sets share no pair
  of elements, so the `n · k(k-1)/2` pairs inside the sets are distinct pairs of `[n]`);
* the bound is attained by a finite projective plane: the Fano plane, with `n = 7` lines of
  `k = 3` points each, satisfies the hypotheses and has `k (k - 1) = 6 = n - 1`.

The universe `[n]` is `Fin n`. Not stated here: the attainment by the projective planes of
every order `q` (`n = q^2 + q + 1`, `k = q + 1`), which needs their construction, and the
stability question itself, which the source leaves open.
-/

namespace OMA.S_mo_312380

/-- A family of `n ≥ 1` subsets of `Fin n`, each of size `k`, pairwise meeting in at most one
element, has `k (k - 1) ≤ n - 1`; and the Fano plane (`n = 7`, `k = 3`) is such a family. -/
theorem main :
    (∀ (n k : ℕ) (S : Finset (Finset (Fin n))), 0 < n → S.card = n →
      (∀ A ∈ S, A.card = k) → (∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1) →
        k * (k - 1) ≤ n - 1) ∧
    (∃ S : Finset (Finset (Fin 7)), S.card = 7 ∧ (∀ A ∈ S, A.card = 3) ∧
      (∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1)) := by
  sorry

end OMA.S_mo_312380
