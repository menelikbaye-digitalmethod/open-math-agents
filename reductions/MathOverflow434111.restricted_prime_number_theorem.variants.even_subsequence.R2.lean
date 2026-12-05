import FormalConjectures.Mathoverflow.«434111»
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! Reduce the even-subsequence conjecture to lower and upper sieve bounds for the
initial-prime-nondivisibility count. -/

namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R2

open MathOverflow434111 Filter Topology Asymptotics
open scoped Classical

private lemma sum_le_card_mul_last (n : ℕ) (hn : 0 < n) :
    S n ≤ n * Nat.nth Nat.Prime (n - 1) := by
  unfold S
  calc
    (∑ i ∈ Finset.range n, Nat.nth Nat.Prime i)
        ≤ ∑ _i ∈ Finset.range n, Nat.nth Nat.Prime (n - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : i ≤ n - 1 := by
            have : i < n := Finset.mem_range.mp hi
            omega
          exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr hi'
    _ = n * Nat.nth Nat.Prime (n - 1) := by simp

private lemma two_mul_lt_last_prime (k : ℕ) :
    2 * k < Nat.nth Nat.Prime (2 * k - 1) := by
  have h := Nat.add_two_le_nth_prime (2 * k - 1)
  omega

private lemma sum_lt_last_prime_sq (k : ℕ) (hk : 1 ≤ k) :
    S (2 * k) < Nat.nth Nat.Prime (2 * k - 1) ^ 2 := by
  have hs := sum_le_card_mul_last (2 * k) (by omega)
  have hp := two_mul_lt_last_prime k
  have hpos : 0 < Nat.nth Nat.Prime (2 * k - 1) := by omega
  calc
    S (2 * k) ≤ 2 * k * Nat.nth Nat.Prime (2 * k - 1) := hs
    _ < Nat.nth Nat.Prime (2 * k - 1) * Nat.nth Nat.Prime (2 * k - 1) := by
      exact Nat.mul_lt_mul_of_pos_right hp hpos
    _ = Nat.nth Nat.Prime (2 * k - 1) ^ 2 := by rw [pow_two]


private lemma last_prime_lt_sum (n : ℕ) (hn : 2 ≤ n) :
    Nat.nth Nat.Prime (n - 1) < S n := by
  unfold S
  apply Finset.single_lt_sum (i := n - 1) (j := 0)
  · omega
  · exact Finset.mem_range.mpr (by omega)
  · exact Finset.mem_range.mpr (by omega)
  · rw [Nat.nth_prime_zero_eq_two]
    norm_num
  · intro k _ _
    exact Nat.zero_le _

private theorem prime_sum_iff_no_initial_prime_divides (k : ℕ) (hk : 1 ≤ k) :
    Nat.Prime (S (2 * k)) ↔
      ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ S (2 * k) := by
  let N := S (2 * k)
  let L := Nat.nth Nat.Prime (2 * k - 1)
  have hsumsq : N < L ^ 2 := sum_lt_last_prime_sq k hk
  have hlastsum : L < N := last_prime_lt_sum (2 * k) (by omega)
  have hLgt : 2 * k < L := two_mul_lt_last_prime k
  constructor
  · intro hp i hi hdiv
    have hi_le : Nat.nth Nat.Prime i ≤ L := by
      apply (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr
      omega
    have hi_lt_N : Nat.nth Nat.Prime i < N := lt_of_le_of_lt hi_le hlastsum
    have hpi : Nat.Prime (Nat.nth Nat.Prime i) := Nat.prime_nth_prime i
    rcases hp.eq_one_or_self_of_dvd (Nat.nth Nat.Prime i) hdiv with h1 | hself
    · exact hpi.one_lt.ne' h1
    · omega
  · intro hnone
    by_contra hnp
    have hNpos : 0 < N := by omega
    have hNne1 : N ≠ 1 := by omega
    let q := N.minFac
    have hqprime : Nat.Prime q := Nat.minFac_prime hNne1
    have hqdiv : q ∣ N := Nat.minFac_dvd N
    have hqsq : q ^ 2 ≤ N := Nat.minFac_sq_le_self hNpos hnp
    have hsquares : q ^ 2 < L ^ 2 := lt_of_le_of_lt hqsq hsumsq
    have hqL : q < L := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le L) hsquares
    have hcountlt : Nat.count Nat.Prime q < 2 * k := by
      have hcstrict : Nat.count Nat.Prime q < Nat.count Nat.Prime L :=
        Nat.count_strict_mono hqprime hqL
      have hcountL : Nat.count Nat.Prime L = 2 * k - 1 := by
        simpa [Nat.primeCounting', L] using Nat.primeCounting'_nth_eq (2 * k - 1)
      omega
    have hqeq : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hqprime
    specialize hnone (Nat.count Nat.Prime q) hcountlt
    rw [hqeq] at hnone
    exact hnone hqdiv


private theorem filter_prime_eq_filter_rough (m : ℕ) :
    (Finset.Icc 1 m).filter (fun k => Nat.Prime (S (2 * k))) =
      (Finset.Icc 1 m).filter (fun k => ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ S (2 * k)) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hk, hp⟩
    exact ⟨hk, (prime_sum_iff_no_initial_prime_divides k hk.1).mp hp⟩
  · rintro ⟨hk, hr⟩
    exact ⟨hk, (prime_sum_iff_no_initial_prime_divides k hk.1).mpr hr⟩

private lemma eventual_pos_benchmark :
    ∀ᶠ m : ℕ in atTop, 0 < (m : ℝ) / Real.log m := by
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hmNat : 1 < m := by omega
  have hmR : (1 : ℝ) < m := by exact_mod_cast hmNat
  exact div_pos (zero_lt_one.trans hmR) (Real.log_pos hmR)

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    (1 - ε) * ((m : ℝ) / Real.log m) ≤
      (((Finset.Icc 1 m).filter (fun k => ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ S (2 * k))).card : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    (((Finset.Icc 1 m).filter (fun k => ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ S (2 * k))).card : ℝ) ≤
      (1 + ε) * ((m : ℝ) / Real.log m)

theorem main : H1 → H2 →
    type_of% @MathOverflow434111.restricted_prime_number_theorem.variants.even_subsequence := by
  intro hlo hhi
  have hgpos := eventual_pos_benchmark
  have hgne : ∀ᶠ m : ℕ in atTop, (m : ℝ) / Real.log m ≠ 0 :=
    hgpos.mono fun m hm => ne_of_gt hm
  rw [isEquivalent_iff_tendsto_one hgne]
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [hgpos, hlo (ε / 2) (half_pos hε), hhi (ε / 2) (half_pos hε)] with m hg hl hu
  have hcardprime :
      (((Finset.Icc 1 m).filter (fun k => Nat.Prime (S (2 * k)))).card : ℝ) =
        (((Finset.Icc 1 m).filter (fun k => ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ S (2 * k))).card : ℝ) := by
    rw [filter_prime_eq_filter_rough]
  have hdivlo : 1 - ε / 2 ≤
      (((Finset.Icc 1 m).filter (fun k => ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ S (2 * k))).card : ℝ) /
        ((m : ℝ) / Real.log m) := by
    rw [le_div_iff₀ hg]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hl
  have hdivhi :
      (((Finset.Icc 1 m).filter (fun k => ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ S (2 * k))).card : ℝ) /
        ((m : ℝ) / Real.log m) ≤ 1 + ε / 2 := by
    rw [div_le_iff₀ hg]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hu
  rw [Real.dist_eq]
  change |((((Finset.Icc 1 m).filter (fun k => Nat.Prime (S (2 * k)))).card : ℝ) /
      ((m : ℝ) / Real.log m)) - 1| < ε
  rw [hcardprime]
  rw [abs_sub_lt_iff]
  constructor <;> linarith

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R2
