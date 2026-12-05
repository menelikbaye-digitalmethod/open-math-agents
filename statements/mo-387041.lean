/-
Copyright 2026 The Open Math Agents Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Open Math Agents
-/
import Mathlib

/-!
# Injectivity of the Natural Map from a Lie Algebra into Its Universal Enveloping Algebra

Let $L$ be a Lie algebra over a field $k$ of characteristic $0$, and let $U(L)$ be its universal
enveloping algebra. Then the canonical Lie algebra homomorphism $\iota : L \to U(L)$ is injective.

MathOverflow question 387041:
https://mathoverflow.net/questions/387041
-/

namespace OMA.S_mo_387041

/-- For any Lie algebra `L` over a field `k` of characteristic zero, the canonical map
`UniversalEnvelopingAlgebra.ι k : L → UniversalEnvelopingAlgebra k L` is injective. -/
theorem main :
    ∀ (k : Type*) [Field k] [CharZero k] (L : Type*) [LieRing L] [LieAlgebra k L],
      Function.Injective (UniversalEnvelopingAlgebra.ι k : L → UniversalEnvelopingAlgebra k L) := by
  sorry

end OMA.S_mo_387041
