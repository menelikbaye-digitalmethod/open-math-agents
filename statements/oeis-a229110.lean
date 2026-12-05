import Mathlib

/-!
# A229110: Sum of non-divisors of n reduced modulo n.

Source: https://oeis.org/A229110
Name: `a(n)` is the sum of the positive integers `<= n` that do not divide
`n`, reduced modulo `n`.

Conjecture (Jaroslav Krizek; see also A159907): the numbers `n` with `a(n) = 0`
are exactly `1` together with the hemiperfect numbers, that is, the `n` whose
abundancy index `sigma(n)/n` is a half-integer `k + 1/2` with `k` an integer.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The definition was simulated independently and reproduces all 10000 listed
terms beginning `0, 0, 2, 3, 4, 3, 6, 5, ...`, and the stated characterization
was checked numerically for `1 <= n <= 200000` (the zero set there is
`1, 2, 24, 4320, 4680, 26208, ...`).  The body stays `sorry`; a person reviews
the translation before merging.
-/

namespace OMA.S_oeis_a229110

/-- `sigmaFun n` is the sum of the positive divisors of `n`. -/
def sigmaFun (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun d => n % d = 0)).sum (fun k => k)

/-- `antisigmaFun n` is the sum of the positive integers `<= n` that do not
divide `n`. -/
def antisigmaFun (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).sum (fun k => k) - sigmaFun n

/-- `a229110 n`: the sum of the non-divisors of `n`, reduced modulo `n`. -/
def a229110 (n : ℕ) : ℕ := antisigmaFun n % n

/-- A positive integer is hemiperfect when its abundancy index is a
half-integer: `sigma(n) / n = k + 1/2` for some integer `k`. -/
def Hemiperfect (n : ℕ) : Prop :=
  ∃ k : ℕ, 2 * sigmaFun n = (2 * k + 1) * n

/-- Conjecture: `a(n) = 0` exactly for `n = 1` and for the hemiperfect `n`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → (a229110 n = 0 ↔ n = 1 ∨ Hemiperfect n) := by
  sorry

end OMA.S_oeis_a229110
