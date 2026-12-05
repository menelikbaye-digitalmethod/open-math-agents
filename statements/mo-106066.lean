import Mathlib

/-!
# q-product semiring

Source: https://mathoverflow.net/questions/106066
Credit: @Tegiri Nenashi

The q-product is `x ⊗_q y = (x^(1-q) + y^(1-q) - 1)^(1/(1-q))` (for `q = 1` it is the
ordinary product `x * y`, the limit case). Consider the generalized distributivity law
`x ⊗_q (y + z) = (x ⊗_p y) + (x ⊗_p z)`. Question: is there a closed form expression for `p`
in terms of `q`, or is this not feasible?

Formalization notes:
* `qprod q x y` is the q-product on positive reals, with real powers `Real.rpow`; the case
  `q = 1` is the ordinary product. The tropical limit cases `q = ±∞` are not real parameters
  and are not included.
* The law is required for all positive reals `x, y, z`.
* The claim formalized is the affirmative reading: for every real `q` there is a real `p`
  for which the generalized distributivity law holds. (It is false.)
-/

namespace OMA.S_mo_106066

/-- The q-product `x ⊗_q y = (x^(1-q) + y^(1-q) - 1)^(1/(1-q))`, and `x * y` for `q = 1`. -/
noncomputable def qprod (q x y : ℝ) : ℝ :=
  if q = 1 then x * y else (x ^ (1 - q) + y ^ (1 - q) - 1) ^ (1 / (1 - q))

/-- For every `q` there is `p` with `x ⊗_q (y + z) = (x ⊗_p y) + (x ⊗_p z)` for all positive
`x, y, z`. -/
theorem main : ∀ q : ℝ, ∃ p : ℝ, ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
    qprod q x (y + z) = qprod p x y + qprod p x z := by
  sorry

end OMA.S_mo_106066
