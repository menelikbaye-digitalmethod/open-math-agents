import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R33 of Erdős Problem 396

/-!
# Kummer Trailing-Digit Carry Horizon, Mirror Factorial Valuation, and `n ≡ -1` Small-Prime Absorption (`R33`)

We reduce Erdős Problem 396 via **Kummer's trailing `(p - 1)`-digit carry theorem** and the **exact
mirror factorial valuation identity** for windows anchored below `n + 1 ≡ 0 (mod p ^ e)`:

1. **Trailing-Digit Carry Floor & Mirror Factorial Identity (`H1`)**:
   - **(Kummer Carry Floor)**: for every prime `p` and exponent `e : ℕ`, whenever `p ^ e ∣ n + 1`,
     all `e` lowest base-`p` digits of `n` equal `p - 1` and generate `e` guaranteed carries in
     `n + n`, giving `e ≤ (n.centralBinom).factorization p`;
   - **(Exact Mirror Factorial Valuation)**: whenever `p` is prime, `k + 1 < p ^ e`, and
     `p ^ e ∣ n + 1`, one has `k < n` and exact termwise reflection `(n - i).factorization p = (i + 1).factorization p`
     for all `i ≤ k`, hence
     `(n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p`;
   - **(Arbitrary-Cutoff `B` Small-Prime Absorption)**: consequently, for any cutoff `B ≥ 2`, if
     `p ^ (max ((k + 1).factorial.factorization p) (Nat.log p (k + 1) + 1)) ∣ n + 1` for every prime
     `p ≤ B`, then `k < n` and `(n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p`
     holds **automatically** for every prime `p ≤ B`.
2. **Reduction to Large Primes `p > B` Above a Chosen `n ≡ -1` Progression (`main`)**:
   choosing a cutoff `B ≥ 2` and `n` in the `n ≡ -1` prime-power progression settles all primes
   `p ≤ B` unconditionally, leaving only primes `p > B`.
-/

namespace OMA.R_Erdos396_erdos_396_R33

/-- Kummer trailing-digit carry floor `e ≤ (n.centralBinom).factorization p`, mirror factorial
valuation `(n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p` whenever
`k + 1 < p ^ e` and `p ^ e ∣ n + 1`, and automatic small-prime payment up to any `B ≥ 2`. -/
def H1 : Prop :=
  (∀ n p e : ℕ, p.Prime → p ^ e ∣ n + 1 →
    e ≤ (n.centralBinom).factorization p) ∧
  (∀ k n p e : ℕ, p.Prime → k + 1 < p ^ e → p ^ e ∣ n + 1 →
    k < n ∧ (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p) ∧
  (∀ k B n : ℕ, 2 ≤ B →
    (∀ p : ℕ, p.Prime → p ≤ B →
      p ^ (max ((k + 1).factorial.factorization p) (Nat.log p (k + 1) + 1)) ∣ n + 1) →
    k < n ∧
    ∀ p : ℕ, p.Prime → p ≤ B →
      (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p)

/-- Existence of a prime cutoff `B ≥ 2` and `n` in the `n ≡ -1` small-prime progression satisfying
valuation dominance for primes `p > B`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B n : ℕ,
    2 ≤ B ∧
    (∀ p : ℕ, p.Prime → p ≤ B →
      p ^ (max ((k + 1).factorial.factorization p) (Nat.log p (k + 1) + 1)) ∣ n + 1) ∧
    ∀ p : ℕ, p.Prime → B < p →
      (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p

lemma descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) : n.descFactorial m ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ]
    exact mul_ne_zero (by omega) (ih (by omega))

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, _, h_abs⟩ h2 k
  obtain ⟨B, n, hB2, hprog, hhigh⟩ := h2 k
  obtain ⟨hkn, hlow⟩ := h_abs k B n hB2 hprog
  refine ⟨n, ?_⟩
  have hdf_nz : n.descFactorial (k + 1) ≠ 0 := descFactorial_ne_zero_of_le (by omega)
  have hcb_nz : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hdf_nz hcb_nz]
  intro p
  by_cases hp : p.Prime
  · by_cases hple : p ≤ B
    · exact hlow p hp hple
    · exact hhigh p hp (lt_of_not_ge hple)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R33
