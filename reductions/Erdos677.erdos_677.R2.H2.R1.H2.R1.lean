import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1

-- Reduction Erdos677.erdos_677.R2.H2.R1.H2.R1 of step Erdos677.erdos_677.R2.H2.R1.H2
-- Credit: @malexbrunken

/-!
Erdős 677 for windows of length `k ≥ 6`: reduce to blocks at bounded ratio whose LCM is smooth.

Write `M(s, k) = lcm(s+1, …, s+k)` and `C_k = k^(k*k)`. For `m ≥ n + k`:

* Non-smooth case (proved here, `ne_of_large_prime`): if a prime `p > n + k` divides `M(m, k)`,
  then it does not divide `M(n, k)`, because `M(n, k)` divides `(n+1)⋯(n+k)`.
* `H2` (large gap): if `C_k * (n + k) ≤ m`, then `M(m, k) ≠ M(n, k)`. Proof sketch:
  `M(n, k) ≤ (n+1)⋯(n+k) ≤ (n+k)^k`. On the other side, `(m+1)⋯(m+k) ≤ M(m, k) * C_k`, by
  induction on `k`: with `a = m+k+1` and `L = M(m, k)`, `lcm(a, L) * gcd(a, L) = a * L`, and
  `gcd(a, L)` divides `∏ gcd(a, x)` over the window, which divides `∏ (a - x) ≤ k^k`. Hence
  `(m+1)^k ≤ (n+k)^k * C_k < (m+1)^k`.
* `H1` (open core): `n + k ≤ m < C_k * (n + k)` and every prime factor of `M(m, k)` is at most
  `n + k`.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1

open Finset

/-- Open core: blocks at bounded ratio `m < k^(k*k) * (n + k)` whose upper LCM is
`(n + k)`-smooth. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 6 ≤ k → m ≥ n + k → m < k ^ (k * k) * (n + k) →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Large gap: once `m ≥ k^(k*k) * (n + k)`, the two LCMs differ for every `k ≥ 1`. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 1 ≤ k → k ^ (k * k) * (n + k) ≤ m →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- A prime factor of `M(m, k)` larger than `n + k` does not divide `M(n, k)`. -/
lemma ne_of_large_prime (m n k p : ℕ) (hp : p.Prime) (hpn : n + k < p)
    (hpm : p ∣ Finset.lcmInterval m k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro heq
  rw [heq] at hpm
  have hdvd : Finset.lcmInterval n k ∣ ∏ x ∈ Ioc n (n + k), x :=
    Finset.lcm_dvd (fun _ hx => Finset.dvd_prod_of_mem _ hx)
  obtain ⟨x, hx, hpx⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp (hpm.trans hdvd)
  rw [Finset.mem_Ioc] at hx
  have := Nat.le_of_dvd (by omega) hpx
  omega

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R1.H2 := by
  intro h1 h2 m n k hk hm
  by_cases hbig : k ^ (k * k) * (n + k) ≤ m
  · exact h2 m n k (by omega) hbig
  by_cases hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k
  · exact h1 m n k hk hm (by omega) hsmooth
  push_neg at hsmooth
  obtain ⟨p, hp, hpm, hpn⟩ := hsmooth
  exact ne_of_large_prime m n k p hp hpn hpm

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1
