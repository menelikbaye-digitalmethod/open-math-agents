import Mathlib

/-!
# Log-concavity of lattice-functions and convolution

Source: https://mathoverflow.net/questions/402997
Credit: @xor2k

The question (MathOverflow 402997) recalls the definition: a function F on R^n is log-concave iff
F(x) >= 0 for all x and F(x)^lambda F(y)^(1-lambda) <= F(lambda x + (1-lambda) y) for all x, y and
lambda in [0,1]; it recalls that the convolution of two log-concave functions is log-concave, and
asks:
  Is there a discrete analogous of the two theorems?
  When I say a discrete analogous I mean substitute $\mathbb{R}^{n+m}$ by $\mathbb{Z}^{n+m}$ and
  then, as a consequence state, that a discrete convolution of two log-concave functions is also
  log-concave.

What is stated: the discrete analogue of the convolution theorem, for every dimension d, with the
definition of the question transported verbatim to Z^d: F : Z^d -> R is log-concave iff F >= 0 and
F(x)^t F(y)^(1-t) <= F(z) whenever x, y, z are lattice points, t is in [0,1] and
z = t x + (1-t) y in R^d (the only way to read F(t x + (1-t) y) for a function defined on Z^d
alone). The discrete convolution is (F * G)(z) = sum over w in Z^d of F(w) G(z - w) (`tsum`); to
make it a genuine finite sum, both functions are assumed to have finite support (this only
weakens the universal claim). Powers are real powers (`Real.rpow`, with 0^0 = 1).

Not stated: the first question (whether some definition exists) is not a precise claim; the
discrete analogue of the marginal theorem of Brascamp and Lieb is not stated.

Reading choices: the definition of log-concavity on Z^d described above; finite supports.
-/

namespace OMA.S_mo_402997

/-- The definition of the question on the lattice `ℤ^d`: `F ≥ 0` and
`F x ^ t * F y ^ (1 - t) ≤ F z` whenever `z = t x + (1 - t) y` with `t ∈ [0, 1]`. -/
def IsLogConcave {d : ℕ} (F : (Fin d → ℤ) → ℝ) : Prop :=
  (∀ x, 0 ≤ F x) ∧
    ∀ (x y z : Fin d → ℤ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      (∀ i, (z i : ℝ) = t * x i + (1 - t) * y i) → F x ^ t * F y ^ (1 - t) ≤ F z

/-- The discrete convolution `(F * G)(z) = ∑_w F(w) G(z - w)`. -/
noncomputable def conv {d : ℕ} (F G : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) : ℝ :=
  ∑' w, F w * G (z - w)

/-- The discrete analogue: the convolution of two finitely supported log-concave functions on
`ℤ^d` is log-concave. -/
theorem main : ∀ (d : ℕ) (F G : (Fin d → ℤ) → ℝ), (Function.support F).Finite →
    (Function.support G).Finite → IsLogConcave F → IsLogConcave G → IsLogConcave (conv F G) := by
  sorry

end OMA.S_mo_402997
