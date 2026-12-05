import Mathlib

/-!
# A coprimality lemma for Mukai vectors (Lemma 4.2)

Source: arXiv:2502.02143, Ruxuan Zhang, "A twisted derived category of hyper-Kähler varieties of
K3^[n]-type", Lemma 4.2.

This file formalizes a PROVEN result of the paper (Lemma 4.2), not the catalogue's open
conjecture. The catalogue sentence is: "We conjecture that a natural twisted derived category of
any hyper-Kähler variety of $K3^{[n]}$-type is controlled by its Markman-Mukai lattice."

Standing hypotheses of Section 4 (verbatim). "From now on, we fix a projective K3 surface S and
H ∈ Pic(S) be a primitive class (not necessarily ample) with H^2 = 2d. [...] Let n > 1 and let
v = (1, 0, 1 − n), w = (r, kH, s) ∈ H̃^{1,1}(S, Z) be two primitive Mukai vectors with the same
square for some k ∈ Z. Then we have
(29)  w^2/2 = k^2 d − rs = n − 1 > 0."
Subsection 4.2 then says: "For r ≠ ±1, we complete the proof by showing that there exists an
integer t, such that Span(e^{tH}(w), v) ⊂ H̃(S, Z) is a primitive lattice embedding. We compute
that e^{tH}(w) = (r, (k + rt)H, s + 2ktd + rt^2 d)."

Lemma 4.2 (verbatim). "There exists t ∈ Z such that gcd((r^2 − 1)(s + 2ktd + rt^2 d), k + rt) = 1."

Translation choices:
* `r k s d : ℤ` are the integers of the section: `w = (r, kH, s)` and `H^2 = 2d`.
* "w primitive": since `H` is primitive, `(r, kH, s)` is primitive exactly when
  `gcd(r, k, s) = 1`, stated as `Int.gcd (Int.gcd r k) s = 1`. (The paper's proof uses exactly
  this: "Since gcd(r, k, s) = 1".)
* Equation (29) is kept as `0 < k^2 d − r s` (the value `n − 1` plays no other role).
* `r ≠ ±1` is kept as `r ≠ 1` and `r ≠ -1`.
* Dropped or weakened hypotheses (each makes the statement stronger): no geometric input
  (K3 surface, `H`, `v`) is assumed; `d` is an arbitrary integer (no sign condition coming from
  `H^2 = 2d`); and `r = 0` is allowed (the paper's argument, which makes `k' + r't` prime by
  Dirichlet's theorem, needs `r ≠ 0`; for `r = 0` the claim holds with `t = 0`).
-/

namespace OMA.S_arxiv_2502_02143

/-- Lemma 4.2 of arXiv:2502.02143. -/
theorem main : ∀ r k s d : ℤ, Int.gcd (Int.gcd r k : ℤ) s = 1 → r ≠ 1 → r ≠ -1 →
    0 < k ^ 2 * d - r * s →
    ∃ t : ℤ, Int.gcd ((r ^ 2 - 1) * (s + 2 * k * t * d + r * t ^ 2 * d)) (k + r * t) = 1 := by
  sorry

end OMA.S_arxiv_2502_02143
