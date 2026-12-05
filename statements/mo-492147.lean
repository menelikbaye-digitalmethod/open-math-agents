import Mathlib

/-!
# Series for `1/π` involving `a_n(x) = Σ C(n,i)^2 C(n,j)^2 C(i+j,i) x^{i+j}`

Source: https://mathoverflow.net/questions/492147
Credit: @jarrettbranch

Let `a_n(x) = Σ_{i,j=0}^n C(n,i)^2 C(n,j)^2 C(i+j,i) x^{i+j}`. Z.-W. Sun's *Conjecture 1. We have
the identities `Σ_{k≥0} (7k+1) a_k(1/11)/9^k = 5445/(104 √39 π)` and
`Σ_{k≥0} (1365k+181) a_k(1/18)/16^k = 1377/(√2 π)`* (Conjecture 2, on congruences, is not
formalized).

Conventions:
* `a n x` is a real number for real `x`; the identities are stated with `HasSum`.
* `main` states Conjecture 1.
-/

namespace OMA.S_mo_492147

/-- The polynomial `a_n(x)`. -/
noncomputable def a (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    ((n.choose i) ^ 2 * (n.choose j) ^ 2 * (i + j).choose i : ℕ) * x ^ (i + j)

/-- Conjecture 1 of mo-492147. -/
theorem main :
    HasSum (fun k : ℕ => (7 * (k : ℝ) + 1) * a k (1 / 11) / 9 ^ k)
      (5445 / (104 * Real.sqrt 39 * Real.pi)) ∧
    HasSum (fun k : ℕ => (1365 * (k : ℝ) + 181) * a k (1 / 18) / 16 ^ k)
      (1377 / (Real.sqrt 2 * Real.pi)) := by
  sorry

end OMA.S_mo_492147
