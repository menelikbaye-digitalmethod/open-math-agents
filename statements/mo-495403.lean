import Mathlib

/-!
# A curious irrational series for `π`

Source: https://mathoverflow.net/questions/495403
Credit: @jarrettbranch

Ramanujan's irrational series for `1/π` can be written as
`Σ_{k≥0} (6k(7√5+5) + 5√5 - 1) C(2k,k)^3 / (12+4√5)^{4k} = 32/π`. Motivated by it, Z.-W. Sun
conjectures
*`Σ_{k≥0} ((6k(7√5+5) + 5√5 - 1) 𝓗(k) + 60(7-3√5)/(2k+1)) C(2k,k)^3/(12+4√5)^{4k} = (16/3) π`*,
where `𝓗(k) = 35 H^{(2)}_k - 136 H^{(2)}_{2k}` and `H^{(2)}_n = Σ_{0<j≤n} 1/j^2`.

Conventions:
* `H2 n = Σ_{j=1}^n 1/j^2`; the identity is stated with `HasSum`.
* `main` states the conjectured identity (2).
-/

namespace OMA.S_mo_495403

/-- Second-order harmonic numbers. -/
noncomputable def H2 (n : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 n, 1 / (j : ℝ) ^ 2

/-- The conjectured identity of mo-495403. -/
theorem main : HasSum (fun k : ℕ =>
      ((6 * k * (7 * Real.sqrt 5 + 5) + 5 * Real.sqrt 5 - 1) * (35 * H2 k - 136 * H2 (2 * k)) +
        60 * (7 - 3 * Real.sqrt 5) / (2 * k + 1)) *
      ((2 * k).choose k : ℝ) ^ 3 / (12 + 4 * Real.sqrt 5) ^ (4 * k))
    (16 / 3 * Real.pi) := by
  sorry

end OMA.S_mo_495403
