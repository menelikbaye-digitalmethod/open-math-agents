import Mathlib

/-!
# A further problem about weakly compact sets forced to contain 0

Source: https://mathoverflow.net/questions/489707 (Biagio Ricceri, CC BY-SA 4.0).
Credit: @jeremyfo

The source: let `E` be an infinite-dimensional real Banach space, let `K ⊂ E` be a weakly
compact set and let `T : E* → E*` be a continuous operator satisfying the following
conditions:
(a) for every `φ ∈ E*`, there exists a unique `x̃ ∈ K` such that
    `T(φ)(x̃) = inf_{x ∈ K} T(φ)(x) ≤ 0`;
(b) `sup_{φ ∈ E*} ‖T(φ) - φ‖ < +∞`.
Question: does `K` necessarily contain `0`?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* `T` is a continuous map for the norm topology of `E*`; it is not assumed linear (the author
  confirms this in a comment).
* Weakly compact means compact in the weak topology of `E` (Mathlib's `WeakSpace`).
* Condition (a) says that there is exactly one point `x̃` of `K` at which `T(φ)` attains its
  infimum over `K`, and that this infimum is at most `0`.

Status (not part of the statement): no answer was posted under the source.
-/

namespace OMA.S_mo_489707

universe u

theorem main :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (K : Set E) (T : (E →L[ℝ] ℝ) → (E →L[ℝ] ℝ)),
      ¬ FiniteDimensional ℝ E →
      IsCompact (toWeakSpace ℝ E '' K) →
      Continuous T →
      (∀ φ : E →L[ℝ] ℝ, ∃! x : E, x ∈ K ∧ (∀ y ∈ K, T φ x ≤ T φ y) ∧ T φ x ≤ 0) →
      (∃ C : ℝ, ∀ φ : E →L[ℝ] ℝ, ‖T φ - φ‖ ≤ C) →
      (0 : E) ∈ K := by
  sorry

end OMA.S_mo_489707
