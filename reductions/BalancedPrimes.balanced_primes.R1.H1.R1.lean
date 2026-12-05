import OMAReductions.R_BalancedPrimes_balanced_primes_R1

-- Reduction BalancedPrimes.balanced_primes.R1.H1.R1
-- of step BalancedPrimes.balanced_primes.R1.H1
-- Credit: @galkatz373

/-!
# Admissible mod-30 Hardy–Littlewood von Mangoldt 3-tuple correlation reduction for BalancedPrimes.balanced_primes.R1.H1

We reduce the prime-triple density step `BalancedPrimes.balanced_primes.R1.H1` to the standard
Hardy–Littlewood von Mangoldt 3-tuple correlation sum over the four admissible mod-30 residue
classes `p % 30 ∈ {1, 7, 11, 17}`:
1. **Chebyshev triple-weight upper bound:** for every `k ≥ 10` and `p < 2 ^ (k + 1)`, since
   `p + 12 < 2 ^ (k + 2)` and `Real.log 2 < 0.7`, we prove unconditionally
   `Λ(p) * Λ(p + 6) * Λ(p + 12) ≤ (k : ℝ) ^ 3` (since `0.7 ^ 3 * (k + 2) ^ 3 ≤ k ^ 3` for `k ≥ 10`).
2. **Splitting the admissible correlation sum into prime triples vs. prime-power error:**
   - `H1` (**Hardy–Littlewood 3-tuple correlation lower bound**):
     `∀ B K, ∃ k ≥ K, B * (2 ^ k : ℝ) ≤ (k : ℝ) * ∑_{p ∈ Ico (2^k) (2^(k+1)), p % 30 ∈ {1,7,11,17}} Λ(p) * Λ(p + 6) * Λ(p + 12)`.
   - `H2` (**Unconditional prime-power 3-tuple error bound**):
     `∃ K, ∀ k ≥ K, (k : ℝ) * ∑_{p ∈ Ico (2^k) (2^(k+1)), p % 30 ∈ {1,7,11,17}, ¬(p.Prime ∧ (p+6).Prime ∧ (p+12).Prime)} Λ(p) * Λ(p + 6) * Λ(p + 12) ≤ (2 ^ k : ℝ)`.
3. Subtracting `H2` from `H1` (applied at `B + 1` and `max K (max K₂ 10)`) and applying the
   Chebyshev bound `Λ(p) * Λ(p + 6) * Λ(p + 12) ≤ k ^ 3` yields `B * 2 ^ k ≤ k ^ 4 * card`.
-/

namespace OMA.R_BalancedPrimes_balanced_primes_R1_H1_R1

open Finset ArithmeticFunction

private theorem vonMangoldt_le_log_of_prime {m : ℕ} (hm : m.Prime) :
    vonMangoldt m = Real.log (m : ℝ) :=
  ArithmeticFunction.vonMangoldt_apply_prime hm

private theorem triple_log_le_cube {k p : ℕ} (hk : 10 ≤ k) (hp_pos : 0 < p)
    (hp_lt : p < 2 ^ (k + 1)) :
    Real.log (p : ℝ) * Real.log ((p + 6 : ℕ) : ℝ) * Real.log ((p + 12 : ℕ) : ℝ) ≤ (k : ℝ) ^ 3 := by
  have hlt12 : p + 12 < 2 ^ (k + 2) := by
    have hpow : 2 ^ 11 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ]; ring
    have h11 : 12 < 2 ^ 11 := by decide
    omega
  have hlog2 : Real.log 2 < (7 : ℝ) / 10 := by
    have := Real.log_two_lt_d9
    linarith
  have hlog_bound : ∀ m : ℕ, 1 ≤ m → m < 2 ^ (k + 2) →
      0 ≤ Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≤ ((7 : ℝ) / 10) * ((k : ℝ) + 2) := by
    intro m hm1 hmlt
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hnn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hmR
    have hle : (m : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by exact_mod_cast hmlt.le
    have h1 : Real.log (m : ℝ) ≤ Real.log ((2 : ℝ) ^ (k + 2)) :=
      Real.log_le_log (by linarith) hle
    rw [Real.log_pow] at h1
    have hk2 : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by positivity
    have h2 : ((k + 2 : ℕ) : ℝ) * Real.log 2 ≤ ((k + 2 : ℕ) : ℝ) * ((7 : ℝ) / 10) :=
      mul_le_mul_of_nonneg_left hlog2.le hk2
    have h3 : ((k + 2 : ℕ) : ℝ) * ((7 : ℝ) / 10) = ((7 : ℝ) / 10) * ((k : ℝ) + 2) := by
      push_cast; ring
    exact ⟨hnn, le_trans h1 (h3 ▸ h2)⟩
  have ⟨hp0, hpB⟩ := hlog_bound p (by omega) (by omega)
  have ⟨h60, h6B⟩ := hlog_bound (p + 6) (by omega) (by omega)
  have ⟨h120, h12B⟩ := hlog_bound (p + 12) (by omega) hlt12
  set U : ℝ := ((7 : ℝ) / 10) * ((k : ℝ) + 2)
  have hU_nn : 0 ≤ U := by dsimp only [U]; positivity
  have hprod : Real.log (p : ℝ) * Real.log ((p + 6 : ℕ) : ℝ) * Real.log ((p + 12 : ℕ) : ℝ) ≤ U ^ 3 := by
    have h12 : Real.log (p : ℝ) * Real.log ((p + 6 : ℕ) : ℝ) ≤ U * U :=
      mul_le_mul hpB h6B h60 hU_nn
    have h123 : Real.log (p : ℝ) * Real.log ((p + 6 : ℕ) : ℝ) * Real.log ((p + 12 : ℕ) : ℝ) ≤
        (U * U) * U :=
      mul_le_mul h12 h12B h120 (mul_nonneg hU_nn hU_nn)
    linarith only [h123, show (U * U) * U = U ^ 3 by ring]
  have hUk : U ≤ (k : ℝ) := by
    dsimp only [U]
    have hkR : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hU3k3 : U ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ hU_nn hUk 3
  exact le_trans hprod hU3k3

/-- Hardy–Littlewood 3-tuple von Mangoldt correlation lower bound over the four admissible
mod-30 classes `{1, 7, 11, 17}`. -/
def H1 : Prop :=
  ∀ B K : ℕ, ∃ k ≥ K,
    (B : ℝ) * (2 ^ k : ℝ) ≤ (k : ℝ) *
      ∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun p => p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 17),
        ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (p + 6) *
          ArithmeticFunction.vonMangoldt (p + 12)

/-- Unconditional prime-power error bound: the non-prime-triple contribution to the admissible
mod-30 correlation sum is `O(2 ^ (k / 2) * k ^ 4) ≤ 2 ^ k / k` for all sufficiently large `k`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    (k : ℝ) *
      ∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun p => (p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 17) ∧
            ¬ (Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12))),
        ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (p + 6) *
          ArithmeticFunction.vonMangoldt (p + 12) ≤ (2 ^ k : ℝ)

theorem main : H1 → H2 → OMA.R_BalancedPrimes_balanced_primes_R1.H1 := by
  rintro hHL ⟨K₂, hErr⟩ B K
  obtain ⟨k, hk, hlow⟩ := hHL (B + 1) (max K (max K₂ 10))
  have hkK : K ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : K₂ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk10 : 10 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  refine ⟨k, hkK, ?_⟩
  let I := Finset.Ico (2 ^ k) (2 ^ (k + 1))
  let Adm := I.filter (fun p => p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 17)
  let Good := Adm.filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12))
  let Bad := I.filter (fun p => (p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 17) ∧
    ¬ (Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12)))
  let AllTriples := I.filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12))
  let f : ℕ → ℝ := fun p => vonMangoldt p * vonMangoldt (p + 6) * vonMangoldt (p + 12)
  have hdisj : Disjoint Good Bad := by
    rw [Finset.disjoint_left]
    intro p hpG hpB
    exact (Finset.mem_filter.mp hpB).2.2 (Finset.mem_filter.mp hpG).2
  have hunion : Good ∪ Bad = Adm := by
    ext p
    simp only [Good, Bad, Adm, Finset.mem_union, Finset.mem_filter]
    tauto
  have hsum_split : ∑ p ∈ Good, f p + ∑ p ∈ Bad, f p = ∑ p ∈ Adm, f p := by
    rw [← Finset.sum_union hdisj, hunion]
  have herr_k : (k : ℝ) * ∑ p ∈ Bad, f p ≤ (2 ^ k : ℝ) := hErr k hk2
  have hgood_low : (B : ℝ) * (2 ^ k : ℝ) ≤ (k : ℝ) * ∑ p ∈ Good, f p := by
    have hlow' : ((B : ℝ) + 1) * (2 ^ k : ℝ) ≤ (k : ℝ) * ∑ p ∈ Adm, f p := by
      simpa [Nat.cast_add, Nat.cast_one] using hlow
    have hmul : (k : ℝ) * ∑ p ∈ Adm, f p = (k : ℝ) * ∑ p ∈ Good, f p + (k : ℝ) * ∑ p ∈ Bad, f p := by
      rw [← hsum_split, mul_add]
    linarith only [hlow', hmul, herr_k]
  have hgood_up : ∑ p ∈ Good, f p ≤ (Good.card : ℝ) * (k : ℝ) ^ 3 := by
    calc ∑ p ∈ Good, f p
        ≤ ∑ _p ∈ Good, (k : ℝ) ^ 3 := by
          apply Finset.sum_le_sum
          intro p hp
          have hpf := Finset.mem_filter.mp hp
          have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hpf.1).1
          dsimp only [f]
          rw [vonMangoldt_le_log_of_prime hpf.2.1,
              vonMangoldt_le_log_of_prime hpf.2.2.1,
              vonMangoldt_le_log_of_prime hpf.2.2.2]
          exact triple_log_le_cube hk10 hpf.2.1.pos hI.2
      _ = (Good.card : ℝ) * (k : ℝ) ^ 3 := by simp
  have hGood_sub : Good ⊆ AllTriples := by
    intro p hp
    have hpf := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpf.1).1, hpf.2⟩
  have hcard_le : (Good.card : ℝ) ≤ (AllTriples.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hGood_sub
  have hR : ((B * 2 ^ k : ℕ) : ℝ) ≤ ((k ^ 4 * AllTriples.card : ℕ) : ℝ) := by
    push_cast
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have h1 : (k : ℝ) * ∑ p ∈ Good, f p ≤ (k : ℝ) * ((Good.card : ℝ) * (k : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hgood_up hk_nn
    have h2 : (k : ℝ) * ((Good.card : ℝ) * (k : ℝ) ^ 3) ≤ (k : ℝ) ^ 4 * (AllTriples.card : ℝ) := by
      have hk4_nn : (0 : ℝ) ≤ (k : ℝ) ^ 4 := by positivity
      calc (k : ℝ) * ((Good.card : ℝ) * (k : ℝ) ^ 3)
          = (k : ℝ) ^ 4 * (Good.card : ℝ) := by ring
        _ ≤ (k : ℝ) ^ 4 * (AllTriples.card : ℝ) := mul_le_mul_of_nonneg_left hcard_le hk4_nn
    exact le_trans hgood_low (le_trans h1 h2)
  exact_mod_cast hR

end OMA.R_BalancedPrimes_balanced_primes_R1_H1_R1
