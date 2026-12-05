import OMAStatements.S_oeis_a000928
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Reduction oeis-a000928.R1 of Siegel's regular-prime density conjecture
-- Uses Bonferroni inequalities and the Poisson(1/2) method of moments to reduce
-- regularCount(x) / pi(x) -> exp(-1/2) to the convergence of the even (r >= 2)
-- and odd (r >= 1) factorial moments of the irregularity index i(p) to (1/2)^r / r!.

open Filter Topology Finset

namespace OMA.R_oeis_a000928_R1

/-- Even factorial moments (r >= 2) of the irregularity index converge to (1/2)^r / r!. -/
def H1 : Prop := ∀ r : ℕ, 0 < r → Even r →
  Tendsto (fun x : ℕ =>
    (∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
      ((((Finset.Icc 2 (p - 3)).filter fun k =>
        Even k ∧ (p : ℤ) ∣ (bernoulli k).num).card.choose r : ℕ) : ℝ)) /
      (Nat.primeCounting x : ℝ))
    atTop (𝓝 ((1 / 2 : ℝ) ^ r / (r.factorial : ℝ)))

/-- Odd factorial moments (r >= 1) of the irregularity index converge to (1/2)^r / r!. -/
def H2 : Prop := ∀ r : ℕ, Odd r →
  Tendsto (fun x : ℕ =>
    (∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
      ((((Finset.Icc 2 (p - 3)).filter fun k =>
        Even k ∧ (p : ℤ) ∣ (bernoulli k).num).card.choose r : ℕ) : ℝ)) /
      (Nat.primeCounting x : ℝ))
    atTop (𝓝 ((1 / 2 : ℝ) ^ r / (r.factorial : ℝ)))

/-- Alternating sum of binomial coefficients for `n + 1`:
`∑ r ∈ range (K + 1), (-1)^r * (n + 1).choose r = (-1)^K * n.choose K`. -/
lemma alt_sum_choose (n K : ℕ) :
    ∑ r ∈ Finset.range (K + 1), ((-1 : ℝ) ^ r) * (((n + 1).choose r : ℕ) : ℝ) =
      ((-1 : ℝ) ^ K) * ((n.choose K : ℕ) : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    rw [pow_succ]
    ring

/-- Bonferroni upper bound: for any `n` and `M`, `1_{n = 0} ≤ ∑_{r=0}^{2M} (-1)^r C(n, r)`. -/
lemma bonferroni_upper (n M : ℕ) :
    (if n = 0 then (1 : ℝ) else 0) ≤
      ∑ r ∈ Finset.range (2 * M + 1), ((-1 : ℝ) ^ r) * ((n.choose r : ℕ) : ℝ) := by
  cases n with
  | zero =>
    rw [if_pos rfl, Finset.sum_eq_single 0]
    · simp
    · intro r _ hr
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hr)]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n), alt_sum_choose n (2 * M)]
    rw [Even.neg_one_pow ⟨M, by omega⟩, one_mul]
    exact Nat.cast_nonneg _

/-- Bonferroni lower bound: for any `n` and `M`, `∑_{r=0}^{2M+1} (-1)^r C(n, r) ≤ 1_{n = 0}`. -/
lemma bonferroni_lower (n M : ℕ) :
    ∑ r ∈ Finset.range (2 * M + 2), ((-1 : ℝ) ^ r) * ((n.choose r : ℕ) : ℝ) ≤
      (if n = 0 then (1 : ℝ) else 0) := by
  cases n with
  | zero =>
    rw [if_pos rfl, Finset.sum_eq_single 0]
    · simp
    · intro r _ hr
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hr)]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n), alt_sum_choose n (2 * M + 1)]
    rw [Odd.neg_one_pow ⟨M, by omega⟩, neg_one_mul]
    exact neg_nonpos.mpr (Nat.cast_nonneg _)

/-- `Nat.primeCounting x` equals the cardinality of primes in `Finset.range (x + 1)`. -/
lemma primeCounting_eq_card (x : ℕ) :
    Nat.primeCounting x = ((Finset.range (x + 1)).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-- `Nat.primeCounting x` is positive for `x ≥ 2`. -/
lemma primeCounting_pos {x : ℕ} (hx : 2 ≤ x) : 0 < Nat.primeCounting x := by
  rw [primeCounting_eq_card]
  exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩

/-- For `x ≥ 2`, the 0-th factorial moment equals `1`. -/
lemma moment_zero_tendsto :
    Tendsto (fun x : ℕ =>
      (∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
        ((((Finset.Icc 2 (p - 3)).filter fun k =>
          Even k ∧ (p : ℤ) ∣ (bernoulli k).num).card.choose 0 : ℕ) : ℝ)) /
        (Nat.primeCounting x : ℝ))
      atTop (𝓝 ((1 / 2 : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ))) := by
  simp only [Nat.choose_zero_right, Nat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one,
    pow_zero, Nat.factorial_zero, div_one]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hpos : (Nat.primeCounting x : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (primeCounting_pos hx).ne'
  rw [← primeCounting_eq_card x, div_self hpos]

/-- The partial sums `∑_{r=0}^{K-1} (-1)^r * (1/2)^r / r!` converge to `exp(-1/2)`. -/
lemma partial_sums_tendsto_exp :
    Tendsto (fun K : ℕ =>
      ∑ r ∈ Finset.range K, ((-1 : ℝ) ^ r) * ((1 / 2 : ℝ) ^ r / (r.factorial : ℝ)))
      atTop (𝓝 (Real.exp (-1 / 2))) := by
  have hsum : HasSum (fun r : ℕ => (-1 / 2 : ℝ) ^ r / (r.factorial : ℝ)) (Real.exp (-1 / 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-1 / 2 : ℝ)
  have hts := hsum.tendsto_sum_nat
  refine hts.congr fun K => Finset.sum_congr rfl fun r _ => ?_
  rw [show (-1 / 2 : ℝ) = (-1 : ℝ) * (1 / 2 : ℝ) by ring, mul_pow, mul_div_assoc]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000928.main := by
  classical
  intro heven hodd
  have hall : ∀ r : ℕ,
      Tendsto (fun x : ℕ =>
        (∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
          ((((Finset.Icc 2 (p - 3)).filter fun k =>
            Even k ∧ (p : ℤ) ∣ (bernoulli k).num).card.choose r : ℕ) : ℝ)) /
          (Nat.primeCounting x : ℝ))
        atTop (𝓝 ((1 / 2 : ℝ) ^ r / (r.factorial : ℝ))) := by
    intro r
    by_cases hr0 : r = 0
    · subst hr0; exact moment_zero_tendsto
    · rcases Nat.even_or_odd r with he | ho
      · exact heven r (Nat.pos_of_ne_zero hr0) he
      · exact hodd r ho
  -- For any K, the alternating sum of moments up to K converges to the K-th partial sum of exp(-1/2).
  have halt : ∀ K : ℕ,
      Tendsto (fun x : ℕ =>
        ∑ r ∈ Finset.range K,
          ((-1 : ℝ) ^ r) *
            ((∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
              ((((Finset.Icc 2 (p - 3)).filter fun k =>
                Even k ∧ (p : ℤ) ∣ (bernoulli k).num).card.choose r : ℕ) : ℝ)) /
              (Nat.primeCounting x : ℝ)))
        atTop (𝓝 (∑ r ∈ Finset.range K, ((-1 : ℝ) ^ r) * ((1 / 2 : ℝ) ^ r / (r.factorial : ℝ)))) := by
    intro K
    exact tendsto_finset_sum _ fun r _ => tendsto_const_nhds.mul (hall r)
  -- Express regularCount x as a sum of indicators over primes <= x.
  have hreg_eq : ∀ x : ℕ, (OMA.S_oeis_a000928.regularCount x : ℝ) =
      ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
        if ((Finset.Icc 2 (p - 3)).filter fun k =>
          Even k ∧ (p : ℤ) ∣ (bernoulli k).num).card = 0 then (1 : ℝ) else 0 := by
    intro x
    rw [OMA.S_oeis_a000928.regularCount, Finset.sum_boole]
    congr 1
    congr 1
    ext p
    simp only [Finset.mem_filter, OMA.S_oeis_a000928.IsIrregular, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, not_exists, not_and]
    tauto
  -- Prove convergence to exp(-1/2) via Metric.tendsto_atTop.
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp partial_sums_tendsto_exp (ε / 2) (half_pos hε)
  let M := K₀
  have hhi_dist : dist (∑ r ∈ Finset.range (2 * M + 1),
      ((-1 : ℝ) ^ r) * ((1 / 2 : ℝ) ^ r / (r.factorial : ℝ))) (Real.exp (-1 / 2)) < ε / 2 :=
    hK₀ (2 * M + 1) (by omega)
  have hlo_dist : dist (∑ r ∈ Finset.range (2 * M + 2),
      ((-1 : ℝ) ^ r) * ((1 / 2 : ℝ) ^ r / (r.factorial : ℝ))) (Real.exp (-1 / 2)) < ε / 2 :=
    hK₀ (2 * M + 2) (by omega)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (halt (2 * M + 1)) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (halt (2 * M + 2)) (ε / 2) (half_pos hε)
  refine ⟨max 2 (max N₁ N₂), fun x hx => ?_⟩
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : N₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx2' : N₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hpi_pos : (0 : ℝ) < (Nat.primeCounting x : ℝ) :=
    Nat.cast_pos.mpr (primeCounting_pos hx2)
  -- Swap sums to apply Bonferroni bounds pointwise.
  have hswap : ∀ K : ℕ,
      (∑ r ∈ Finset.range K,
        ((-1 : ℝ) ^ r) *
          ((∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
            ((((Finset.Icc 2 (p - 3)).filter fun k =>
              Even k ∧ (p : ℤ) ∣ (bernoulli k).num).card.choose r : ℕ) : ℝ)) /
            (Nat.primeCounting x : ℝ))) =
      (∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
        ∑ r ∈ Finset.range K,
          ((-1 : ℝ) ^ r) *
            ((((Finset.Icc 2 (p - 3)).filter fun k =>
              Even k ∧ (p : ℤ) ∣ (bernoulli k).num).card.choose r : ℕ) : ℝ)) /
        (Nat.primeCounting x : ℝ) := by
    intro K
    calc (∑ r ∈ Finset.range K, ((-1 : ℝ) ^ r) * ((∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
            ((((Finset.Icc 2 (p - 3)).filter fun k =>
              Even k ∧ (p : ℤ) ∣ (bernoulli k).num).card.choose r : ℕ) : ℝ)) /
            (Nat.primeCounting x : ℝ)))
        = ∑ r ∈ Finset.range K, ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
            (((-1 : ℝ) ^ r) * ((((Finset.Icc 2 (p - 3)).filter fun k =>
              Even k ∧ (p : ℤ) ∣ (bernoulli k).num).card.choose r : ℕ) : ℝ)) /
              (Nat.primeCounting x : ℝ) := by
          apply Finset.sum_congr rfl; intro r _
          rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
      _ = ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, ∑ r ∈ Finset.range K,
            (((-1 : ℝ) ^ r) * ((((Finset.Icc 2 (p - 3)).filter fun k =>
              Even k ∧ (p : ℤ) ∣ (bernoulli k).num).card.choose r : ℕ) : ℝ)) /
              (Nat.primeCounting x : ℝ) := Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl; intro p _
          rw [Finset.sum_div]
  have hle_hi : (OMA.S_oeis_a000928.regularCount x : ℝ) / (Nat.primeCounting x : ℝ) ≤
      ∑ r ∈ Finset.range (2 * M + 1),
        ((-1 : ℝ) ^ r) *
          ((∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
            ((((Finset.Icc 2 (p - 3)).filter fun k =>
              Even k ∧ (p : ℤ) ∣ (bernoulli k).num).card.choose r : ℕ) : ℝ)) /
            (Nat.primeCounting x : ℝ)) := by
    rw [hreg_eq x, hswap (2 * M + 1)]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun p _ => bonferroni_upper _ M) hpi_pos.le
  have hge_lo : ∑ r ∈ Finset.range (2 * M + 2),
        ((-1 : ℝ) ^ r) *
          ((∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
            ((((Finset.Icc 2 (p - 3)).filter fun k =>
              Even k ∧ (p : ℤ) ∣ (bernoulli k).num).card.choose r : ℕ) : ℝ)) /
            (Nat.primeCounting x : ℝ)) ≤
      (OMA.S_oeis_a000928.regularCount x : ℝ) / (Nat.primeCounting x : ℝ) := by
    rw [hreg_eq x, hswap (2 * M + 2)]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun p _ => bonferroni_lower _ M) hpi_pos.le
  have hd1 := hN₁ x hx1
  have hd2 := hN₂ x hx2'
  rw [Real.dist_eq] at hd1 hd2 hhi_dist hlo_dist ⊢
  rw [abs_lt] at hd1 hd2 hhi_dist hlo_dist ⊢
  constructor <;> linarith

end OMA.R_oeis_a000928_R1
