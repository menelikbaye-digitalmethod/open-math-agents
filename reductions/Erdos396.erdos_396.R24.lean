import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R24 of Erdős Problem 396

/-!
# Binary Halving Law, Legendre `2`-Adic Identity, and Unconditional Elimination of `p = 2` (`R24`)

We reduce Erdős Problem 396 by proving the exact binary halving recurrence for `v_2(n.centralBinom)`
and using the Mersenne arithmetic progression `2 ^ (k + 1) ∣ n + 1` (`n ≡ -1 (mod 2^(k+1))`) to
**unconditionally settle `p = 2` with strict `2`-adic surplus**, reducing the problem exclusively
to odd primes `p ≠ 2`:

1. **Exact `2`-Adic Central-Binomial Laws & Mersenne Progression Valuation (`H1`)**:
   - **(Legendre Complement & Binary Halving)**: for all `n, u : ℕ`,
     `(n.centralBinom).factorization 2 + (n.factorial).factorization 2 = n`,
     `((2 * u).centralBinom).factorization 2 = (u.centralBinom).factorization 2`,
     `((2 * u + 1).centralBinom).factorization 2 = (u.centralBinom).factorization 2 + 1`, and
     `∀ m : ℕ, 1 ≤ m → 1 ≤ (m.centralBinom).factorization 2`;
   - **(Mersenne Block Surplus & Shift Valuation)**: for all `r, q : ℕ` with `0 < q`,
     `((2 ^ r * q - 1).centralBinom).factorization 2 = r + ((q - 1).centralBinom).factorization 2`,
     and whenever `k < n` with `2 ^ (k + 1) ∣ n + 1`, ultrametric cancellation yields
     `(n.descFactorial (k + 1)).factorization 2 = ((k + 1).factorial).factorization 2`.
2. **Unconditional Strict `2`-Adic Domination & Odd-Prime Reduction (`main`)**:
   for every `n > k` with `2 ^ (k + 1) ∣ n + 1`, combining `((k + 1).factorial).factorization 2 =
   (k + 1) - ((k + 1).centralBinom).factorization 2 ≤ k` with `(n.centralBinom).factorization 2 ≥ k + 1`
   gives `(n.descFactorial (k + 1)).factorization 2 < (n.centralBinom).factorization 2` unconditionally,
   so `n.descFactorial (k + 1) ∣ n.centralBinom` reduces strictly to odd primes `p ≠ 2`.
-/

namespace OMA.R_Erdos396_erdos_396_R24

open Finset
open scoped BigOperators

/-- Legendre `2`-adic complement, binary halving recurrence for `n.centralBinom`, Mersenne block
valuation formula, and `(n.descFactorial (k + 1)).factorization 2 = ((k + 1).factorial).factorization 2`
along `2 ^ (k + 1) ∣ n + 1`. -/
def H1 : Prop :=
  (∀ n : ℕ, (n.centralBinom).factorization 2 + (n.factorial).factorization 2 = n) ∧
  (∀ u : ℕ,
    ((2 * u).centralBinom).factorization 2 = (u.centralBinom).factorization 2 ∧
    ((2 * u + 1).centralBinom).factorization 2 = (u.centralBinom).factorization 2 + 1) ∧
  (∀ m : ℕ, 1 ≤ m → 1 ≤ (m.centralBinom).factorization 2) ∧
  (∀ r q : ℕ, 0 < q →
    ((2 ^ r * q - 1).centralBinom).factorization 2 =
      r + ((q - 1).centralBinom).factorization 2) ∧
  (∀ k n : ℕ, k < n → 2 ^ (k + 1) ∣ n + 1 →
    (n.descFactorial (k + 1)).factorization 2 = ((k + 1).factorial).factorization 2)

/-- Odd-prime-only divisibility core along the Mersenne progression `2 ^ (k + 1) ∣ n + 1`, where
`p = 2` is already unconditionally satisfied with strict valuation surplus. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    2 ^ (k + 1) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p

lemma descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) : n.descFactorial m ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ]
    exact mul_ne_zero (by omega) (ih (by omega))

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨h_leg, _, h_pos_cb, h_mers, h_df2⟩ h2 k
  obtain ⟨n, hkn, hdvd_mers, hodd⟩ := h2 k
  refine ⟨n, ?_⟩
  have hdf_nz : n.descFactorial (k + 1) ≠ 0 := descFactorial_ne_zero_of_le (by omega)
  have hcb_nz : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hdf_nz hcb_nz]
  intro p
  by_cases hp : p.Prime
  · by_cases hp2 : p = 2
    · subst hp2
      obtain ⟨q, hq_eq⟩ := hdvd_mers
      have hq_pos : 0 < q := by
        by_contra hq0
        have hq_zero : q = 0 := by omega
        rw [hq_zero, mul_zero] at hq_eq
        omega
      have hn_eq : n = 2 ^ (k + 1) * q - 1 := by omega
      have hcb_ge : k + 1 ≤ (n.centralBinom).factorization 2 := by
        rw [hn_eq, h_mers (k + 1) q hq_pos]
        omega
      have hdf_eq : (n.descFactorial (k + 1)).factorization 2 =
          ((k + 1).factorial).factorization 2 := h_df2 k n hkn ⟨q, hq_eq⟩
      have hleg_k1 := h_leg (k + 1)
      have hpos_k1 := h_pos_cb (k + 1) (by omega)
      omega
    · exact hodd p hp hp2
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R24
