import Mathlib

/-!
# Higher differences of log of the broken k-diamond partition function

Source: https://arxiv.org/abs/2209.07056
Credit: @max-otc

Conjecture: for every k ≥ 1 and r ≥ 1 there is N such that for all n ≥ N,
(-1)^r * D^r (log Δ_k)(n) > 0, where D f (n) = f (n+1) - f n.
Convention: Δ_k has generating function (-q;q)_∞ / ((q;q)_∞ (q^{2k+1};q^{2k+1})_∞)
(Andrews-Paule), computed as the coefficient of q^n in the product over m ≤ n (higher
factors do not affect that coefficient).
-/

namespace OMA.S_arxiv_2209_07056

/-- Geometric series 1/(1 - X^m) as a power series over ℕ. -/
noncomputable def geom (m : ℕ) : PowerSeries ℕ := PowerSeries.mk (fun i => if m ∣ i then 1 else 0)

/-- Broken k-diamond partition function: coefficient of q^n in
∏_{m=1}^{n} (1+q^m) / ((1-q^m)(1-q^{(2k+1)m})). -/
noncomputable def Delta (k n : ℕ) : ℕ :=
  PowerSeries.coeff (R := ℕ) n
    (∏ m ∈ Finset.Icc 1 n, ((1 + PowerSeries.X ^ m) * geom m * geom ((2 * k + 1) * m)))

/-- The forward difference operator. -/
def D (f : ℕ → ℝ) : ℕ → ℝ := fun n => f (n + 1) - f n

theorem main : ∀ k : ℕ, 1 ≤ k → ∀ r : ℕ, 1 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    0 < (-1 : ℝ) ^ r * (D^[r] (fun m => Real.log (Delta k m : ℝ))) n := by
  sorry

end OMA.S_arxiv_2209_07056
