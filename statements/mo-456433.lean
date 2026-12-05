import Mathlib

/-!
# A series for `√3/π` and two harmonic-number companions

Source: https://mathoverflow.net/questions/456433
Credit: @jarrettbranch

Let `c_k = C(2k,k) C(3k,k) C(4k,2k) / ((2k+1) 729^k)` and `H_n = Σ_{0<j≤n} 1/j`. Z.-W. Sun conjectures
*(1) `Σ_{k≥0} (66k^2+37k+4) c_k = 27√3/(2π)`*, and further
*(2) `Σ_{k≥0} c_k ((66k^2+37k+4)(2H_{4k} - H_{2k} - 3H_k) + 60k + 26) = 81√3 log 3/(2π)`* and
*(3) `Σ_{k≥0} c_k ((66k^2+37k+4)(3H_{3k} - 2H_{2k} + 3H_k) - (108k^2+92k+23)/(2k+1)) = 0`*.

Conventions:
* `H_n` is Mathlib's `harmonic n` (a rational), cast to `ℝ`. The identities are stated with
  `HasSum`; `log` is the natural logarithm.
* `main` states the three identities.
-/

namespace OMA.S_mo_456433

/-- The common factor `c_k`. -/
noncomputable def c (k : ℕ) : ℝ :=
  ((2 * k).choose k * (3 * k).choose k * (4 * k).choose (2 * k) : ℕ) / ((2 * k + 1) * 729 ^ k)

/-- The three identities of mo-456433. -/
theorem main :
    HasSum (fun k : ℕ => (66 * k ^ 2 + 37 * k + 4) * c k) (27 * Real.sqrt 3 / (2 * Real.pi)) ∧
    HasSum (fun k : ℕ => c k * ((66 * k ^ 2 + 37 * k + 4) *
        (2 * (harmonic (4 * k) : ℝ) - harmonic (2 * k) - 3 * harmonic k) + 60 * k + 26))
      (81 * Real.sqrt 3 * Real.log 3 / (2 * Real.pi)) ∧
    HasSum (fun k : ℕ => c k * ((66 * k ^ 2 + 37 * k + 4) *
        (3 * (harmonic (3 * k) : ℝ) - 2 * harmonic (2 * k) + 3 * harmonic k) -
          (108 * k ^ 2 + 92 * k + 23) / (2 * k + 1))) 0 := by
  sorry

end OMA.S_mo_456433
