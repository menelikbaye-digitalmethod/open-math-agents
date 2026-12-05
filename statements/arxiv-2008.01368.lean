import Mathlib

/-!
# The prime-power map: transient length and settling time

Source: https://arxiv.org/abs/2008.01368 (Steven and Jonathan Hoseana, "The Prime-Power Map"),
Theorem 3 and Theorem 8, the first results of the abstract ("We study the iteration of this
map over the positive integers, developing, firstly, results parallel to those known for the
prime map").

The prime-power map 𝐏 : ℕ → ℕ fixes 1, sends a prime power pᵏ to pᵏ⁻¹, and otherwise subtracts
from x the largest element q(x) of {1} ∪ {prime powers} not exceeding x. For the orbit
x₁ = x, xₙ₊₁ = 𝐏(xₙ) the paper defines the transient length T(x) = min{n : xₙ = 1} and the
settling time S(x) = min{n : xₙ ∈ {1} ∪ {prime powers}}. This file states:

* Theorem 3: T(x) ≤ log₂ x + 1 for every x ≥ 1, with equality if and only if x is a power of 2;
* Theorem 8: lim sup S(x) = ∞, stated as: S is unbounded.

Here xₙ = 𝐏^[n-1](x), so T(x) = 1 + min{m : 𝐏^[m](x) = 1} and similarly for S. The paper's
conjecture that almost every orbit contains no prime power is not part of this statement.
-/

namespace OMA.S_arxiv_2008_01368

open Classical

/-- Membership in `{1} ∪ {prime powers}`. -/
def Good (x : ℕ) : Prop := x = 1 ∨ IsPrimePow x

/-- `q(x)`: the largest element of `{1} ∪ {prime powers}` not exceeding `x`. -/
noncomputable def q (x : ℕ) : ℕ := Nat.findGreatest Good x

/-- The prime-power map. -/
noncomputable def P (x : ℕ) : ℕ :=
  if x = 1 then 1 else if IsPrimePow x then x / x.minFac else x - q x

/-- The transient length `T(x) = min {n ≥ 1 : xₙ = 1}`. -/
noncomputable def T (x : ℕ) : ℕ := sInf {m | P^[m] x = 1} + 1

/-- The settling time `S(x) = min {n ≥ 1 : xₙ ∈ {1} ∪ {prime powers}}`. -/
noncomputable def S (x : ℕ) : ℕ := sInf {m | Good (P^[m] x)} + 1

theorem main :
    (∀ x : ℕ, 1 ≤ x → (T x : ℝ) ≤ Real.logb 2 x + 1 ∧
      ((T x : ℝ) = Real.logb 2 x + 1 ↔ ∃ m : ℕ, x = 2 ^ m)) ∧
    ∀ B : ℕ, ∃ x : ℕ, B ≤ S x := by
  sorry

end OMA.S_arxiv_2008_01368
