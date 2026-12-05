import Mathlib

/-! # 2-orbifolds that I expect to be hyperbolic, but they're nonnegatively curved
Source: https://mathoverflow.net/questions/429171

The three normalized collision angles for the labelled four-point shape
sphere have sum less than one. The second conclusion expresses negativity
of Euler characteristic for a finite quotient, including all branch values.
The hypotheses are the fiber degree and Riemann–Hurwitz identities and
angle scaling under the quotient.
-/
namespace OMA.S_mo_429171

def angle (x y : ℝ) := 1 - min x y

theorem main : ∀ a b c d : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → 0 < c → c < 1 → 0 < d → d < 1 → a+b+c+d=2 →
 let s := angle (a+b) (c+d) + angle (a+c) (b+d) + angle (a+d) (b+c)
 s < 1 ∧ ∀ (n : ℕ) (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → Y) (e : X → ℕ) (u : Y → ℝ), 0 < n →
 (∀ y, ∑ x : X, (if f x = y then (e x : ℝ) else 0) = n) →
 (∑ x : X, ((e x : ℝ)-1)) = 2*(n:ℝ)-2 →
 (∑ x : X, (1-(e x : ℝ)*u (f x))) = 3-s →
 2-(∑ y : Y, (1-u y)) < 0 := by sorry
end OMA.S_mo_429171
