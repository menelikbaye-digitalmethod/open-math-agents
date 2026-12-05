import OMAReductions.R_Erdos396_erdos_396_R4

-- Reduction Erdos396.erdos_396.R4.H2.R2 of step Erdos396.erdos_396.R4.H2
-- Credit: @thehimalayanleo

/-!
# Kummer carry form of the large-prime condition

Step `R4.H2` asks for `n > k` with `p ^ (k + 1) ∣ n + 1` for the primes `p ≤ k + 1`, and with
`v_p(n - i) ≤ v_p(C(2n, n))` for every prime `p > k + 1` and `i ≤ k`. This splits it into:
- `H1`: Kummer's theorem for the central binomial coefficient: `v_p(C(2n, n))` is the number of
  digit positions `j ≥ 1` (up to `log_p (2n)`) where adding `n + n` in base `p` carries,
  i.e. `p ^ j ≤ 2 * (n % p ^ j)`.
- `H2`: the same existence statement with the valuation of `C(2n, n)` replaced by that carry
  count, a purely digit-level condition on `n` that no longer mentions binomial coefficients.
-/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R2

/-- Kummer's theorem for `C(2n, n)`: its `p`-adic valuation counts the carries of `n + n`. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    (Nat.centralBinom n).factorization p =
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- The existence statement of `R4.H2` with the central binomial valuation in carry form. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4.H2 := by
  intro h1 h2 k
  obtain ⟨n, hkn, hsmall, hlarge⟩ := h2 k
  refine ⟨n, hkn, hsmall, fun p hp hpk i hi => ?_⟩
  rw [h1 p n hp]
  exact hlarge p hp hpk i hi

end OMA.R_Erdos396_erdos_396_R4_H2_R2
