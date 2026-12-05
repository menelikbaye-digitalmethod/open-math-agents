import Mathlib

/-!
# A Dirichlet series built from second differences of summed prime gaps

Source: https://mathoverflow.net/questions/492886
Credit: @t1c1

With g n = p (n + 1) - p n the prime gaps, S1 n = g 1 + ... + g n and S2 n = S1 1 + ... + S1 n, the
asker forms T s = sum over n >= 1 of (S2 (n + 2) - 2 S2 (n + 1) + S2 n) / n ^ s and states that
T s = zeta (s - 2) H s with H analytic and nonzero on Re s > 1.5. `main` is that claim, with the
factorization asserted only on Re s > 3, where the series converges absolutely; this is the
weakest reading, so a disproof of `main` refutes every reading. T is `LSeries` of the second
difference, p 1 = 2 is the first prime, and zeta is `riemannZeta`.
-/

namespace OMA.S_mo_492886

/-- `p n` is the `n`-th prime, so `p 1 = 2` (`Nat.nth Nat.Prime` counts from `0`). -/
noncomputable def p (n : ℕ) : ℤ := Nat.nth Nat.Prime (n - 1)

/-- The prime gap `g n = p (n + 1) - p n`. -/
noncomputable def g (n : ℕ) : ℤ := p (n + 1) - p n

/-- `S1 n = g 1 + ... + g n`. -/
noncomputable def S1 (n : ℕ) : ℤ := ∑ i ∈ Finset.Icc 1 n, g i

/-- `S2 n = S1 1 + ... + S1 n`. -/
noncomputable def S2 (n : ℕ) : ℤ := ∑ i ∈ Finset.Icc 1 n, S1 i

/-- The second difference `S2 (n + 2) - 2 S2 (n + 1) + S2 n`. -/
noncomputable def D2S2 (n : ℕ) : ℤ := S2 (n + 2) - 2 * S2 (n + 1) + S2 n

/-- The Dirichlet series `T s = sum over n >= 1 of D2S2 n / n ^ s`. -/
noncomputable def T (s : ℂ) : ℂ := LSeries (fun n => (D2S2 n : ℂ)) s

theorem main : ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {s : ℂ | 3 / 2 < s.re} ∧
    (∀ s : ℂ, 3 / 2 < s.re → H s ≠ 0) ∧
    ∀ s : ℂ, 3 < s.re → T s = riemannZeta (s - 2) * H s := by
  sorry

end OMA.S_mo_492886
