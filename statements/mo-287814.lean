import Mathlib

/-!
# MathOverflow 287814: Can Davenport's estimate be extended to cubic polynomials with non-zero discriminant?

Source: https://mathoverflow.net/questions/287814
Credit: Sudharsan Rajendiran

Davenport (1961, A note on binary cubic forms) showed that there is a constant `c > 0` such that
for all large `H`, the sum of `|D(P)|^(-1/2)` over the irreducible integer polynomials `P` of degree
`3` with height at most `H` is less than `c H^2`, where `D(P)` is the discriminant. Davenport remarks
that irreducibility is only a matter of convenience, and the asker asks whether the estimate still
holds when the sum runs over all integer cubic polynomials with `D(P) ≠ 0`. We state this
affirmative direction, which the question (via Davenport's remark) suggests.

Conventions: a cubic `P = a x^3 + b x^2 + c x + d` is encoded by its integer coefficient vector
`(a, b, c, d)` with `a ≠ 0`; its height is `max(|a|, |b|, |c|, |d|)`, so height at most `H` means all
four coefficients lie in `[-H, H]`; its discriminant is
`b^2 c^2 - 4 a c^3 - 4 b^3 d - 27 a^2 d^2 + 18 a b c d`.
-/

namespace OMA.S_mo_287814

/-- The discriminant of the cubic `a x^3 + b x^2 + c x + d`. -/
def disc (a b c d : ℤ) : ℤ :=
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d

/-- The integer cubics of height at most `H` (leading coefficient nonzero) with nonzero
discriminant, as coefficient vectors `(a, b, c, d)`. -/
noncomputable def cubics (H : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  ((Finset.Icc (-(H : ℤ)) H) ×ˢ (Finset.Icc (-(H : ℤ)) H) ×ˢ (Finset.Icc (-(H : ℤ)) H) ×ˢ
      (Finset.Icc (-(H : ℤ)) H)).filter
    (fun v => v.1 ≠ 0 ∧ disc v.1 v.2.1 v.2.2.1 v.2.2.2 ≠ 0)

/-- Davenport's sum of `|D(P)|^(-1/2)` over those cubics. -/
noncomputable def davSum (H : ℕ) : ℝ :=
  ∑ v ∈ cubics H, (|(disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℝ)|) ^ (-(1 : ℝ) / 2)

theorem main :
    ∃ c : ℝ, 0 < c ∧ ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → davSum H < c * (H : ℝ) ^ 2 := by
  sorry

end OMA.S_mo_287814
