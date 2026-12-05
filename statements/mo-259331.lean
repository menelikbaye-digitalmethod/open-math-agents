import Mathlib
/-!
# Martingale bounds for the first visit to zero in a birth–death chain

Joris Bierkens asks for an upper bound on the first hitting time of zero,
including the range c ≤ 1 - 1/n. The kernel below kills the process at zero.
Iterating it on the indicator of positive states gives P_k(τ₀ > t).
Its one-step contraction on a positive function gives the associated stopped
supermartingale, an exponential tail and a uniform truncated-mean estimate.

Source: https://mathoverflow.net/questions/259331
-/
namespace OMA.S_mo_259331
noncomputable def up (n : ℕ) (c : ℝ) (k : ℕ) := (1-(k:ℝ)/n)*(1-c)
noncomputable def down (n : ℕ) (c : ℝ) (k : ℕ) := c*k/n
noncomputable def kernel (n : ℕ) (c : ℝ) (g : ℕ→ℝ) (k : ℕ) : ℝ :=
  if k=0 then 0 else up n c k*g (min (k+1) n)+down n c k*g (k-1)+(1-up n c k-down n c k)*g k
noncomputable def survival (n : ℕ) (c : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k=>if k=0 then 0 else 1
  | t+1 => kernel n c (survival n c t)
noncomputable def r (n : ℕ) (c : ℝ) := c/(2*n)
noncomputable def delta (n : ℕ) (c : ℝ) := (1-r n c)*(r n c)^n
noncomputable def potential (n : ℕ) (c : ℝ) (k : ℕ) := 1-(r n c)^k

theorem main : ∀ (n : ℕ) (c : ℝ), 0 < n → 0 < c → c < 1 →
    0 < delta n c ∧ delta n c < 1 ∧
    (∀ k ≤ n, kernel n c (potential n c) k ≤ (1-delta n c)*potential n c k) ∧
    (∀ t k, k ≤ n → (1-r n c)*survival n c t k ≤ potential n c k*(1-delta n c)^t) ∧
    (∀ T k, k ≤ n → delta n c*(1-r n c)*(∑ t ∈ Finset.range T, survival n c t k) ≤ potential n c k) := by
  sorry
end OMA.S_mo_259331
