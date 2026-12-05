import Mathlib

/-!
# Short Kloosterman sum

Source: https://mathoverflow.net/questions/227924
Credit: @jaredwilder

The asker: `K(m,n,c) = Σ_{p ∈ A} exp(2πi(pm + n p⁻¹)/c)` for `m, n ∈ ℤ`, `c ∈ ℕ`,
`A ⊆ (ℤ/cℤ)ˣ`; is it true that `K(m,n,c) ≪ c^{1/2}`? (ADD) `A` is symmetric around some `K`:
if `p ∈ A` and `(K - p, c) = 1` then `K - p ∈ A`; and `|A| ≥ c^{1/2}`.

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- `exp(2πi x / c)` for `x ∈ ℤ/cℤ` uses the representative `x.val ∈ [0, c)`; `c ≥ 1`.
- `p⁻¹` is the inverse in `(ℤ/cℤ)ˣ`; `m, n` range over all integers, as the asker wrote.
- `≪ c^{1/2}` means one constant `C` with `|K(m,n,c)| ≤ C c^{1/2}` for all `c, m, n, A`.
- Both ADD conditions are imposed on `A`; `(K - p, c) = 1` is `IsUnit (K - p)` in `ZMod c`.
-/

namespace OMA.S_mo_227924

/-- `exp(2πi x / c)` for `x ∈ ℤ/cℤ`. -/
noncomputable def e (c : ℕ) (x : ZMod c) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (c : ℂ))

/-- The short Kloosterman sum over `A`. -/
noncomputable def Kl (c : ℕ) (m n : ℤ) (A : Finset (ZMod c)ˣ) : ℂ :=
  ∑ p ∈ A, e c ((p : ZMod c) * m + n * ((p⁻¹ : (ZMod c)ˣ) : ZMod c))

theorem main :
    ∃ C : ℝ, ∀ (c : ℕ), 1 ≤ c → ∀ (m n : ℤ) (A : Finset (ZMod c)ˣ),
      (∃ K : ZMod c, ∀ p ∈ A, IsUnit (K - (p : ZMod c)) → ∃ q ∈ A, (q : ZMod c) = K - p) →
      Real.sqrt c ≤ A.card →
      ‖Kl c m n A‖ ≤ C * Real.sqrt c := by
  sorry

end OMA.S_mo_227924
