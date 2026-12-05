import Mathlib

/-!
# A comparison inequality for real parts of resolvents

Source: https://arxiv.org/abs/2205.14416 (David Bang, Jorge González Cázares, Aleksandar Mijatović,
When is the convex hull of a Lévy path smooth?, Remark B.1(ii), the remark labelled rem:Vigon in
the appendix on the characteristic exponent)

> (ii) For any $q>0$ and $z,w\in\Complex$ with $\Re z,\Re w\ge 0$ and $q\ge |z−w|$ we have
> $\Re(1/(q+z))\le 8\Re(1/(q+w))$.

What is stated: exactly the inequality of Remark B.1(ii), for every real q > 0 and all complex
z, w with nonnegative real parts and |z − w| ≤ q. The consequence drawn in the paper for the
functions s_p of a Lévy process is not stated here.

Conventions: q is a real number coerced to ℂ; Re is `Complex.re`; |z − w| is the complex
absolute value `‖z - w‖`. Since Re(q + z) ≥ q > 0, the denominators q + z and q + w are nonzero,
so the Lean convention 1/0 = 0 plays no role.
-/

namespace OMA.S_arxiv_2205_14416

theorem main : ∀ (q : ℝ) (z w : ℂ), 0 < q → 0 ≤ z.re → 0 ≤ w.re → ‖z - w‖ ≤ q →
    (1 / ((q : ℂ) + z)).re ≤ 8 * (1 / ((q : ℂ) + w)).re := by
  sorry

end OMA.S_arxiv_2205_14416
