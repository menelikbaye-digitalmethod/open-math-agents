import Mathlib

/-!
# MathOverflow 42387: If the series Σ p^a(w) x^|w| is rational, is Σ a(w) x^|w| also rational (summation over words w in a regular language)?

Source: https://mathoverflow.net/questions/42387
Credit: @YevhenDiachenko0

The question of the title (Question 2 of the post): let `p` be a prime, `L` a regular language and
`a : L → ℕ` a function such that the power series `Σ_{w ∈ L} p^{a(w)} x^{|w|}` is rational. Does it
follow that `Σ_{w ∈ L} a(w) x^{|w|}` is rational? (Question 1 of the post is the warm-up special
case of a one-letter alphabet with `L` all words; it is not what is stated here.)

Conventions: the alphabet is a finite type, `L` is regular in the sense of Mathlib
(`Language.IsRegular`, accepted by a finite automaton), `a` is given on all words (only its values
on `L` matter), the coefficient of `x^n` is the finite sum over the words of `L` of length `n`
(a `finsum` over a finite set), and a power series over `ℚ` is rational when it equals `P / Q`
for polynomials `P`, `Q` with `Q(0) ≠ 0`.
-/

namespace OMA.S_mo_42387

/-- A power series over `ℚ` is rational if it equals `P / Q` for polynomials `P`, `Q` with
`Q(0) ≠ 0`, i.e. `Q * F = P`. -/
def IsRationalSeries (F : PowerSeries ℚ) : Prop :=
  ∃ P Q : Polynomial ℚ, Q.coeff 0 ≠ 0 ∧ (Q : PowerSeries ℚ) * F = (P : PowerSeries ℚ)

theorem main : ∀ p : ℕ, p.Prime → ∀ (α : Type) [Finite α] (L : Language α), L.IsRegular →
    ∀ a : List α → ℕ,
    IsRationalSeries (PowerSeries.mk fun n =>
      ∑ᶠ w ∈ {w : List α | w ∈ L ∧ w.length = n}, (p : ℚ) ^ a w) →
    IsRationalSeries (PowerSeries.mk fun n =>
      ∑ᶠ w ∈ {w : List α | w ∈ L ∧ w.length = n}, (a w : ℚ)) := by
  sorry

end OMA.S_mo_42387
