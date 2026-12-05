import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Ado's theorem and the reduction to positive characteristic

Source: https://mathoverflow.net/questions/451789
Credit: @yhay81

The source sketches Jacobson's proof of Ado's theorem in characteristic `p`, whose first step
reads: in `U(𝔤)` one has `ad_x^m y = ∑_{i=0}^m (-1)^i binom(m, i) x^i y x^{m-i}`, and if `m = p`
then each `binom(p, i) = 0` unless `i = 0, p`; "thus `ad_x^p y = ad_{x^p} y` and hence
`ad_x^{p^i} y = ad_{x^{p^i}} y` for any `i`". This step is stated here in any associative ring
`R` (such as `U(𝔤)`), with `ad_x y = x y - y x`:

1. `ad_x^m y = ∑_{i=0}^m (-1)^i binom(m, i) x^{m-i} y x^i` for every `m`;
2. if `R` has prime characteristic `p`, then `ad_x^p y = ad_{x^p} y`;
3. and then `ad_x^{p^k} y = ad_{x^{p^k}} y` for every `k`.

In item 1 the exponents are placed as `x^{m-i} y x^i`: the source's `x^i y x^{m-i}` gives
`(-1)^m ad_x^m y`, so it differs by a sign for odd `m` (already `ad_x y ≠ y x - x y` in general);
the conclusions 2 and 3 are as in the source. `ad_x^m` is the `m`-th iterate of `ad_x`.

Not stated here: the rest of Jacobson's argument and the source's question (whether Ado's
theorem in characteristic `0` can be deduced from the positive characteristic case).
-/

namespace OMA.S_mo_451789

/-- `ad_x y = x y - y x`. -/
def ad {R : Type} [Ring R] (x : R) (y : R) : R := x * y - y * x

/-- The first step of Jacobson's argument. -/
theorem main :
    (∀ (R : Type) [Ring R] (x y : R) (m : ℕ),
      (ad x)^[m] y = ∑ i ∈ Finset.range (m + 1),
        (-1) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i) ∧
    (∀ (R : Type) [Ring R] (p : ℕ) [Fact p.Prime] [CharP R p] (x y : R),
      (ad x)^[p] y = ad (x ^ p) y) ∧
    (∀ (R : Type) [Ring R] (p : ℕ) [Fact p.Prime] [CharP R p] (x y : R) (k : ℕ),
      (ad x)^[p ^ k] y = ad (x ^ (p ^ k)) y) := by
  sorry

end OMA.S_mo_451789
