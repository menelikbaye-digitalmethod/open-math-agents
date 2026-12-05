import Mathlib

/-!
# Averaging the Mobius function on arithmetic progressions

Source: https://mathoverflow.net/questions/321727
Credit: @jaredwilder

READING CHOICES:
- The natural direct analogue in the question is cancellation along additive arithmetic progressions of elements of the ring of integers of an arbitrary number field.
- The progression has nonzero difference, and the mean is over n=0,...,N-1; this is equivalent to using n=1,...,N for all starting terms.
- Mobius is defined through the principal ideal, with zero for nonsquarefree ideals and sign given by the number of prime ideal factors otherwise.
- We disprove this direct analogue. This does not rule out alternative averages over ideals, such as ray classes ordered by norm.
-/

open NumberField UniqueFactorizationMonoid Filter Topology
open scoped BigOperators

namespace OMA.S_mo_321727

noncomputable def mobius (K : Type) [Field K] [NumberField K] (x : 𝓞 K) : ℝ := by
  classical
  exact if Squarefree (Ideal.span {x}) then (-1 : ℝ) ^ (normalizedFactors (Ideal.span {x})).card else 0

theorem main : ∀ (K : Type) [Field K] [NumberField K] (a b : 𝓞 K), a ≠ 0 →
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, mobius K (a * (i : 𝓞 K) + b)) / (N : ℝ))
      atTop (𝓝 0) := by
  sorry

end OMA.S_mo_321727
