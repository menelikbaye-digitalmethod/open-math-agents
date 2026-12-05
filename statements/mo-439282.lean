import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Function.Iterate

/-!
# The $K_0$ mapping of an automorphism induced by a derivation

Source: https://mathoverflow.net/questions/439282.
Credit: @yhay81

Let `𝔄` be a unital C*-algebra and `δ : 𝔄 → 𝔄` a linear map with `δ(AB) = δ(A) B + A δ(B)`
(a derivation). To show that `e^δ = ∑ δⁿ / n!` is an endomorphism, the question uses that "one
can prove that for each `N > 0`, `δ^N(AB) = ∑_{i ≤ N} (N choose i) δ^i(A) δ^{N-i}(B)`" (the
general Leibniz rule), where `δ⁰` is the identity (as a comment points out).

Stated here: that rule, for every `N` (for `N = 0` it reads `AB = AB`). It is stated in greater
generality: for any additive map `δ` satisfying the product rule on any (not necessarily
commutative) ring; a C*-algebra with a linear derivation is a special case. `δ^i` is the `i`-th
iterate `δ^[i]`.

Not stated here: the actual question (whether `e^δ` induces the identity on `K₀(𝔄)`), and the
other claims about `e^δ`.
-/

namespace OMA.S_mo_439282

open Finset

/-- The general Leibniz rule for iterates of a derivation. -/
theorem main :
    ∀ (A : Type) [Ring A] (δ : A →+ A), (∀ a b : A, δ (a * b) = δ a * b + a * δ b) →
      ∀ (N : ℕ) (a b : A),
        (⇑δ)^[N] (a * b) = ∑ i ∈ range (N + 1), N.choose i • ((⇑δ)^[i] a * (⇑δ)^[N - i] b) := by
  sorry

end OMA.S_mo_439282
