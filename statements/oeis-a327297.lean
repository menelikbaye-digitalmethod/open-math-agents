import Mathlib

/-!
# OEIS A327297: Real quadratic fundamental discriminants with class number 1 that are not prime powers

Source: https://oeis.org/A327297
Credit: Jianing Song, Ezra Brown

OEIS A327297 lists positive fundamental discriminants `D > 1` that are not prime powers and for
which the real quadratic field `ℚ(√D)` has class number `1` (equivalently, its ring of integers is
a principal ideal domain). By Theorems 1 and 2 of Ezra Brown (1974), every such `D` factors as
`D = u * v` where each of `u` and `v` is `4`, `8`, or a prime congruent to `3` modulo `4`.
-/

namespace OMA.S_oeis_a327297

/-- `D > 1` is a positive fundamental discriminant (the discriminant of a real quadratic field). -/
def IsFundamentalDiscriminant (D : ℕ) : Prop :=
  1 < D ∧ ((D % 4 = 1 ∧ Squarefree D) ∨
    (4 ∣ D ∧ ((D / 4) % 4 = 2 ∨ (D / 4) % 4 = 3) ∧ Squarefree (D / 4)))

/-- An allowed factor in Ezra Brown's factorization: `4`, `8`, or a prime congruent to `3` mod `4`. -/
def IsBrownFactor (u : ℕ) : Prop :=
  u = 4 ∨ u = 8 ∨ (Nat.Prime u ∧ u % 4 = 3)

/-- Ezra Brown's theorem (OEIS A327297): if `D > 1` is a non-prime-power fundamental discriminant
whose quadratic ring of integers `O_{ℚ(√D)}` is a PID, then `D = u * v` with `u, v ∈ {4, 8} ∪ {p prime | p ≡ 3 [MOD 4]}`. -/
theorem main :
    ∀ D : ℕ, IsFundamentalDiscriminant D → ¬ IsPrimePow D →
      ∀ [Fact (∀ r : ℚ, r ^ 2 ≠ (D : ℚ) + 0 * r)],
      letI : NumberField (QuadraticAlgebra ℚ (D : ℚ) 0) := ⟨⟩
      IsPrincipalIdealRing (NumberField.RingOfIntegers (QuadraticAlgebra ℚ (D : ℚ) 0)) →
      ∃ u v : ℕ, D = u * v ∧ IsBrownFactor u ∧ IsBrownFactor v := by
  sorry

end OMA.S_oeis_a327297
