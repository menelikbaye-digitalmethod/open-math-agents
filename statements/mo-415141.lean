import Mathlib

/-!
# Asymptotics through generating functions

Source: https://mathoverflow.net/questions/415141
Credit: @Air-crypto

The k-th summand is 2^k z^k / (2^k - 2^k z + z)^(k+1).
After dividing the denominator by 2^k this becomes
q^k z^k / (1 - (1-q) z)^(k+1), where q = 2^(-k).
Only the summands indexed by 1 through n contribute to coefficient n.

For each n, locate the last integer t with t 2^t ≤ n. Two explicit
binomial probabilities, at t and t+1, give an asymptotic equivalent
for the full coefficient sequence, including the transitions between peaks.
-/

namespace OMA.S_mo_415141

open PowerSeries Filter

noncomputable def summand (k : ℕ) : PowerSeries ℝ :=
  let q := (2 : ℝ)⁻¹ ^ k
  C (q^k) * (X^k * rescale (1-q) (invOneSubPow ℝ (k+1)).val)

noncomputable def coefficient (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, coeff n (summand k)

noncomputable def term (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ k * (1 - (2 : ℝ)⁻¹ ^ k) ^ (n-k)

def cutoff (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => k * 2^k ≤ n) n

theorem main :
    Tendsto (fun n => coefficient n / (term n (cutoff n) + term n (cutoff n + 1)))
      atTop (nhds 1) := by
  sorry

end OMA.S_mo_415141
