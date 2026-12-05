import Mathlib

/-!
# A conjectural permanent identity

Source: https://mathoverflow.net/questions/427232
Credit: @JeremyDevs

Question (MathOverflow 427232, Zhi-Wei Sun, 2022). Let `n > 1` be an integer and `ζ` a primitive
`n`th root of unity, and let `M = [m_jk]_{1 ≤ j,k ≤ n}` with
`m_jk = (1 + ζ^{j-k})/(1 - ζ^{j-k})` if `j ≠ k` and `m_jj = 1`. Conjecture: if `n` is a positive
even number, then `per(M) = ((n-1)!!)^2`. Does the identity hold for any positive even `n`? (An
answer at the source reports that it was confirmed in a paper of She, Sun and Xia.)

`main` states the identity.

Conventions:
* `ζ : ℂ` with `IsPrimitiveRoot ζ n`; indices are `Fin n` and `ζ^{j-k}` is `ζ^j / ζ^k`.
* `(n-1)!!` is `Nat.doubleFactorial (n - 1)`.
-/

namespace OMA.S_mo_427232

/-- For even `n > 0` and a primitive `n`th root of unity `ζ`, the matrix with entries
`(1 + ζ^{j-k})/(1 - ζ^{j-k})` off the diagonal and `1` on it has permanent `((n-1)!!)^2`. -/
theorem main : ∀ (n : ℕ) (ζ : ℂ), 0 < n → Even n → IsPrimitiveRoot ζ n →
    Matrix.permanent (Matrix.of fun j k : Fin n =>
      if j = k then (1 : ℂ)
      else (1 + ζ ^ (j : ℕ) / ζ ^ (k : ℕ)) / (1 - ζ ^ (j : ℕ) / ζ ^ (k : ℕ)))
      = (((n - 1).doubleFactorial : ℕ) : ℂ) ^ 2 := by
  sorry

end OMA.S_mo_427232
