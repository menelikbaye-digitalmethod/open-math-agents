import Mathlib

/-!
# A positive limiting difference between normalized primes

Source: https://mathoverflow.net/questions/103359 (David Feldman)
Credit: @dzako

We interpret the two prime sequences as tending to infinity, in keeping with
the source's motivation of observing prime spacings after normalization.
Allowing a fixed pair to repeat would make the existence question immediate.
The source allows arbitrary pairs of primes. The final paragraph asks an
open-ended question about a translation flow and leaves its topology unspecified.
-/

namespace OMA.S_mo_103359

open Filter Topology

theorem main :
    ∃ α : ℝ, 0 < α ∧ ∃ p q : ℕ → ℕ,
      (∀ i, (p i).Prime ∧ (q i).Prime) ∧
      Tendsto p atTop atTop ∧ Tendsto q atTop atTop ∧
      Tendsto (fun i => (p i : ℝ) / Real.log (p i) - (q i : ℝ) / Real.log (q i))
        atTop (𝓝 α) := by
  sorry

end OMA.S_mo_103359
