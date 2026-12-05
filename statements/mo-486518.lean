import Mathlib

/-!
# A series for `π^10` with converging rate `1/64`

Source: https://mathoverflow.net/questions/486518
Credit: @jarrettbranch

Let `P(k) = 21k^3 - 22k^2 + 8k - 1` and `H_n^{(m)} = Σ_{0<j≤n} 1/j^m`. Motivated by Guillera's
identity `Σ_{k≥1} P(k) 256^k / (k^7 C(2k,k)^7) = π^4/8` and its harmonic-number companions,
Z.-W. Sun states the *Conjecture. We have the formula
`Σ_{k=1}^∞ 256^k P(k) (64 H^{(6)}_{2k-1} - 65 H^{(6)}_{k-1}) / (k^7 C(2k,k)^7) = 31 π^{10}/3780`*
(together with `p`-adic congruences, not formalized).

Conventions:
* `H m n = Σ_{j=1}^n 1/j^m`; the sum over `k ≥ 1` is written with `k + 1` for `k`, via `HasSum`.
* `main` states formula (4).
-/

namespace OMA.S_mo_486518

/-- Harmonic numbers of order `m`. -/
noncomputable def H (m n : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 n, 1 / (j : ℝ) ^ m

/-- The summand, at `k ≥ 1`. -/
noncomputable def term (k : ℕ) : ℝ :=
  256 ^ k * (21 * (k : ℝ) ^ 3 - 22 * k ^ 2 + 8 * k - 1) * (64 * H 6 (2 * k - 1) - 65 * H 6 (k - 1)) /
    ((k : ℝ) ^ 7 * ((2 * k).choose k : ℝ) ^ 7)

/-- The conjecture of mo-486518. -/
theorem main : HasSum (fun k : ℕ => term (k + 1)) (31 * Real.pi ^ 10 / 3780) := by
  sorry

end OMA.S_mo_486518
