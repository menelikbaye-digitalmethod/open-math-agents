import Mathlib

/-!
# OEIS A249394: indices of prime ménage numbers

Source: https://oeis.org/A249394
Heuristic: https://cp4space.hatsya.com/2014/10/31/menage-primes/

The entry conjectures double-exponential growth of the listed indices.
Use the counting-function scale from the linked heuristic: the number of
prime ménage numbers with index below `m` is of order `log (log m)`.
-/

namespace OMA.S_oeis_a249394

open Filter

/-- For `n ≥ 2`, the ménage number A000179(n) counts permutations avoiding
each position and its cyclic successor. -/
noncomputable def menageNumber (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
    ∀ i : Fin n, σ i ≠ i ∧ (σ i).val ≠ (i.val + 1) % n)).card

/-- Count prime ménage numbers by index. Neither of the two initial values
A000179(0) and A000179(1) is prime. -/
noncomputable def primeMenageCountBelow (m : ℕ) : ℕ := by
  classical
  exact ((Finset.range m).filter (fun n => 2 ≤ n ∧ (menageNumber n).Prime)).card

theorem main :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ m : ℕ in atTop,
        let scale := Real.log (Real.log (m : ℝ))
        c * scale ≤ (primeMenageCountBelow m : ℝ) ∧
          (primeMenageCountBelow m : ℝ) ≤ C * scale := by
  sorry

end OMA.S_oeis_a249394
