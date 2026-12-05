import Mathlib

/-!
# Modal ratios of alternate and consecutive prime gaps

Source: https://oeis.org/A276309 (OEIS Foundation, CC BY-SA 4.0).
Credit: @shingokmg

We use exact ratios, as in the conjecture and linked histograms, even though the
sequence tabulates their integer parts. The ratio at index zero uses the gap
from 2 to 3 as the denominator. For alternate gaps, 1 is the proposed mode and
1/2, 2, 1/3 and 3 are the next four candidates. For consecutive gaps, 1/2 and 2
are the two proposed modes. We read the claims as eventual rankings of the
observed counts, allowing ties. The source supplies no numerical tolerance for
the frequencies described as nearly equal within each group.
-/

open Filter

namespace OMA.S_oeis_a276309

/-- The gap beginning at the `i`th prime, indexed from the prime 2 at zero. -/
noncomputable def primeGap (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i

/-- Count the exact ratio `r` in the first `N` pairs of gaps
whose starting indices differ by `d`. -/
noncomputable def ratioCount (d : ℕ) (r : ℚ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun i => (primeGap (i + d) : ℚ) / primeGap i = r)).card

theorem main :
    ∀ᶠ N in atTop,
      (∀ r : ℚ, ratioCount 2 r N ≤ ratioCount 2 1 N) ∧
      (∀ r : ℚ, r ≠ 1 → r ∉ ({1 / 2, 2, 1 / 3, 3} : Finset ℚ) →
        ∀ s ∈ ({1 / 2, 2, 1 / 3, 3} : Finset ℚ), ratioCount 2 r N ≤ ratioCount 2 s N) ∧
      (∀ r : ℚ, r ∉ ({1 / 2, 2} : Finset ℚ) →
        ∀ s ∈ ({1 / 2, 2} : Finset ℚ), ratioCount 1 r N ≤ ratioCount 1 s N) := by
  sorry

end OMA.S_oeis_a276309
