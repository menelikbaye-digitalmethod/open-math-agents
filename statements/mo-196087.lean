import Mathlib

/-!
# Solving a doubly exponential generating function

Source: https://mathoverflow.net/questions/196087
Credit: @zaileron

The post studies F(x) = sum over i >= 0 of x^(2^i) for a probability x, asks for a closed
form, and states two identities for F: F(x^2) = F(x) - x, and
x/(1-x) = sum over odd i >= 1 of F(x^i).

`main` states, for every real x with |x| < 1 (this contains the post's range 0 <= x < 1;
at x = 1 the series diverges):
* the series F(x) = sum_{i >= 0} x^(2^i) is summable;
* F(x^2) = F(x) - x;
* the series over m >= 0 of F(x^(2m+1)) (that is, F(x^i) over odd i >= 1) is summable,
  and its sum is x/(1-x).
Sums are Mathlib `tsum` over the natural numbers (index i starts at 0, so the first term
of F(x) is x^1 = x). Summability is stated explicitly, since `tsum` of a non-summable
family is 0.

The post quotes both identities from a reference as known properties of F. Proving `main`
checks them; it does not answer the post's request.

Not formalized: the request for a closed form of F or of the finite partial sums (the post
notes that F takes transcendental values at some points, so it is not algebraic; no closed
form is claimed here), and the remark about transcendence.

Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @zaileron.
-/

namespace OMA.S_mo_196087

theorem main :
    ∀ x : ℝ, |x| < 1 →
      Summable (fun i : ℕ => x ^ (2 ^ i)) ∧
      (∑' i : ℕ, (x ^ 2) ^ (2 ^ i)) = (∑' i : ℕ, x ^ (2 ^ i)) - x ∧
      Summable (fun m : ℕ => ∑' i : ℕ, (x ^ (2 * m + 1)) ^ (2 ^ i)) ∧
      (∑' m : ℕ, ∑' i : ℕ, (x ^ (2 * m + 1)) ^ (2 ^ i)) = x / (1 - x) := by
  sorry

end OMA.S_mo_196087
