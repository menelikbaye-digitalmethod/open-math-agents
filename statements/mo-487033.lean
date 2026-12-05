import Mathlib

/-!
# Series for π⁶, π⁸, π¹⁰ with geometric convergence (Sun's conjectures (2)-(4))

Source: https://mathoverflow.net/questions/487033
Credit: @MBMMurad

With P(k) = 5460k⁴ - 8341k³ + 4864k² - 1280k + 128 and the harmonic numbers
H_n^{(m)} = ∑_{0<k≤n} 1/k^m, the asker rewrites Chen's identity as
∑_{k≥1} P(k) C(4k,2k) / ((4k-1) k⁷ C(2k,k)⁸) = π⁴/15 and conjectures, for the same denominators,
  (2) ∑ C(4k,2k) (P(k)(H_{2k-1}^{(2)} - 2H_{k-1}^{(2)}) - (1812k² - 1349k + 256)/4) / D(k) = π⁶/189,
  (3) ∑ C(4k,2k) (P(k)(H_{2k-1}^{(4)} + H_{k-1}^{(4)}) + (1796k - 705)/(16k)) / D(k) = π⁸/1350,
  (4) ∑ C(4k,2k) (P(k)(H_{2k-1}^{(6)} - 2H_{k-1}^{(6)}) - 1323(4k-1)/(64k³)) / D(k) = 2π¹⁰/31185,
where D(k) = (4k-1) k⁷ C(2k,k)⁸ and all sums run over k ≥ 1. The question asks for proofs of (2)-(4);
we state the three identities. An answer derives them from a multi-parameter generating identity.

Conventions: the sums are `HasSum` over k = j + 1, j ∈ ℕ (absolutely convergent at rate 1/4096).
-/

namespace OMA.S_mo_487033

/-- `H_n^{(m)} = ∑_{0<k≤n} 1/k^m`. -/
noncomputable def harm (m n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ m

/-- `P(k) = 5460k⁴ - 8341k³ + 4864k² - 1280k + 128`. -/
def P (k : ℝ) : ℝ := 5460 * k ^ 4 - 8341 * k ^ 3 + 4864 * k ^ 2 - 1280 * k + 128

/-- `C(4k,2k) / ((4k-1) k⁷ C(2k,k)⁸)`. -/
noncomputable def w (k : ℕ) : ℝ :=
  ((4 * k).choose (2 * k) : ℝ) / ((4 * k - 1 : ℝ) * (k : ℝ) ^ 7 * ((2 * k).choose k : ℝ) ^ 8)

/-- Identities (2), (3) and (4) of the question. -/
theorem main :
    HasSum (fun j : ℕ => let k := j + 1
      w k * (P k * (harm 2 (2 * k - 1) - 2 * harm 2 (k - 1)) - (1812 * (k : ℝ) ^ 2 - 1349 * k + 256) / 4))
      (Real.pi ^ 6 / 189) ∧
    HasSum (fun j : ℕ => let k := j + 1
      w k * (P k * (harm 4 (2 * k - 1) + harm 4 (k - 1)) + (1796 * (k : ℝ) - 705) / (16 * k)))
      (Real.pi ^ 8 / 1350) ∧
    HasSum (fun j : ℕ => let k := j + 1
      w k * (P k * (harm 6 (2 * k - 1) - 2 * harm 6 (k - 1)) - 1323 * (4 * (k : ℝ) - 1) / (64 * (k : ℝ) ^ 3)))
      (2 * Real.pi ^ 10 / 31185) := by
  sorry

end OMA.S_mo_487033
