import Mathlib

/-!
# A curious series for `L(2, (-3/·))`

Source: https://mathoverflow.net/questions/456444
Credit: @jarrettbranch

Let `K = L(2, (-3/·)) = Σ_{j≥0} (1/(3j+1)^2 - 1/(3j+2)^2)`, `H_n = Σ_{0<j≤n} 1/j`, and
`e_k = (-9)^k / (k^3 (2k-1) C(2k,k) C(3k,k) C(4k,2k))`. Z.-W. Sun conjectures
*(1) `Σ_{k≥1} (42k^2 - 27k + 4) e_k = -6K`* and
*(2) `Σ_{k≥1} e_k ((42k^2 - 27k + 4)(H_{3k-1} - H_{k-1}) - 10k + 3) = -8π^3/(27√3)`*.

Conventions:
* `K` is the `tsum` of the absolutely convergent series above; `H_n` is Mathlib's `harmonic n`.
  The sums over `k ≥ 1` are written with `k + 1` for `k`, via `HasSum`.
* `main` states both identities.
-/

namespace OMA.S_mo_456444

/-- The constant `K`. -/
noncomputable def K : ℝ := ∑' j : ℕ, (1 / (3 * (j : ℝ) + 1) ^ 2 - 1 / (3 * (j : ℝ) + 2) ^ 2)

/-- The common factor `e_k`. -/
noncomputable def e (k : ℕ) : ℝ :=
  (-9 : ℝ) ^ k / ((k : ℝ) ^ 3 * (2 * k - 1) * ((2 * k).choose k * (3 * k).choose k *
    (4 * k).choose (2 * k) : ℕ))

/-- The two identities of mo-456444. -/
theorem main :
    HasSum (fun k : ℕ => (42 * ((k + 1 : ℕ) : ℝ) ^ 2 - 27 * ((k + 1 : ℕ) : ℝ) + 4) * e (k + 1))
      (-6 * K) ∧
    HasSum (fun k : ℕ => e (k + 1) *
        ((42 * ((k + 1 : ℕ) : ℝ) ^ 2 - 27 * ((k + 1 : ℕ) : ℝ) + 4) *
          ((harmonic (3 * k + 2) : ℝ) - harmonic k) - 10 * ((k + 1 : ℕ) : ℝ) + 3))
      (-8 * Real.pi ^ 3 / (27 * Real.sqrt 3)) := by
  sorry

end OMA.S_mo_456444
