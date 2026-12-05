import Mathlib

/-!
# A linear exponential sum weighted by gcd(h + h', q)

Source: https://mathoverflow.net/questions/326099
Credit: @MBMMurad

With e(t) = exp(2πit), the asker notes that ∑_{d,d' ≤ D} ∑_{h,h'=1}^{q} (h,q) e((dh + d'h')/q) ≪
q^{2+ε} + D². For the modified sum ∑_{d,d' ≤ D} ∑_{h,h'=1}^{q} (h + h', q) e((dh + d'h')/q) they ask
whether the same bound holds. We state the positive answer: for every ε > 0 there is C with
|S(D, q)| ≤ C (q^{2+ε} + D²) for all D, q ≥ 1.

Conventions: d, d' range over 1, ..., D and h, h' over 1, ..., q (zero-based `Finset.range` indices
are shifted by one); (a, b) is `Nat.gcd`; the constant depends only on ε.
-/

namespace OMA.S_mo_326099

/-- `e(1/q) = exp(2πi/q)`. -/
noncomputable def phase (q : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))

/-- `S(D, q) = ∑_{d,d' ≤ D} ∑_{h,h' ≤ q} gcd(h + h', q) e((dh + d'h')/q)`. -/
noncomputable def weightedSum (D q : ℕ) : ℂ :=
  ∑ d ∈ Finset.range D, ∑ d' ∈ Finset.range D, ∑ h ∈ Finset.range q, ∑ h' ∈ Finset.range q,
    (Nat.gcd ((h + 1) + (h' + 1)) q : ℂ) * phase q ^ ((d + 1) * (h + 1) + (d' + 1) * (h' + 1))

/-- For every ε > 0: |S(D, q)| ≪_ε q^{2+ε} + D². -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ D q : ℕ, 0 < D → 0 < q →
      ‖weightedSum D q‖ ≤ C * ((q : ℝ) ^ (2 + ε) + (D : ℝ) ^ 2) := by
  sorry

end OMA.S_mo_326099
