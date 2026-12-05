import OMAReductions.R_Erdos1052_erdos_1052_R9

/-!
# Erdős 1052: Second-Order Exponential Reciprocal-Sum Floor on the Small Harmonic Cluster (`R9.H2.R5`)

In `OMA.R_Erdos1052_erdos_1052_R9.H2`, every unitary perfect number `n` with `5 ≤ padicValNat 2 n`
carries the small prime-power cluster `S_small(n) = {p ∈ n.primeFactors | p ^ v_p(n) ≤ 4 * v_2(n)}`
whose Euler product satisfies `5 / 4 ≤ ∏ p ∈ S_small(n), (1 + (p ^ v_p(n))⁻¹)`.

Since `4 * a < 2 ^ a` for all `5 ≤ a`, every `p ∈ S_small(n)` is an odd prime (`p ≥ 3`), so each
reciprocal `x = (p ^ v_p(n) : ℝ)⁻¹` lies in `[0, 1 / 2]`. Isolating the second-order real-analytic
exponential product-to-sum inequality (`H1`: if `∀ p ∈ S, 0 ≤ f p ≤ 1 / 2` and
`5 / 4 ≤ ∏ p ∈ S, (1 + f p)`, then `2 / 9 < ∑ p ∈ S, (f p - (f p) ^ 2 / 3)`), we unconditionally
enrich `R9.H2` with:
1. oddness of every prime in `S_small(n)`,
2. the second-order reciprocal-sum floor `2 / 9 < ∑ p ∈ S_small(n), ((p^e)⁻¹ - ((p^e)⁻¹)^2 / 3)`, and
3. the first-order reciprocal-sum floor `2 / 9 < ∑ p ∈ S_small(n), (p^e)⁻¹`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R9_H2_R5

open scoped BigOperators

/-- Second-order real-analytic product-to-sum inequality (`1 + x ≤ exp(x - x^2 / 3)` on `[0, 1/2]`
combined with `exp(2 / 9) < 5 / 4`). -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (f : ℕ → ℝ),
    (∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1 / 2) →
    (5 / 4 : ℝ) ≤ ∏ p ∈ S, (1 + f p) →
    (2 / 9 : ℝ) < ∑ p ∈ S, (f p - (f p) ^ 2 / 3)

/-- Core: bounding `v_2(n)` for unitary perfect numbers with `5 ≤ v_2(n)`, enriched with the
oddness of the small cluster and both the second-order and first-order reciprocal-sum floors
`2 / 9 < ∑ (p^e)⁻¹ - (p^e)⁻² / 3`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ padicValNat 2 n →
    (∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d) ∧ 1 < d), ((d : ℝ))⁻¹ = 1) →
    ((5 / 4 : ℝ) ≤
      ∏ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p ≤ 4 * padicValNat 2 n),
        (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹)) →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ 4 * padicValNat 2 n) →
    (∀ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p ≤ 4 * padicValNat 2 n), p ≠ 2) →
    ((2 / 9 : ℝ) <
      ∑ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p ≤ 4 * padicValNat 2 n),
        (((p ^ n.factorization p : ℕ) : ℝ)⁻¹ -
          (((p ^ n.factorization p : ℕ) : ℝ)⁻¹) ^ 2 / 3)) →
    ((2 / 9 : ℝ) <
      ∑ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p ≤ 4 * padicValNat 2 n),
        ((p ^ n.factorization p : ℕ) : ℝ)⁻¹) →
    padicValNat 2 n ≤ A

lemma four_mul_lt_two_pow {a : ℕ} (ha : 5 ≤ a) : 4 * a < 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    omega

lemma two_not_mem_small_cluster {n : ℕ} (ha : 5 ≤ padicValNat 2 n) :
    ∀ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p ≤ 4 * padicValNat 2 n),
      p ≠ 2 := by
  intro p hp h2
  subst h2
  rw [Finset.mem_filter] at hp
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac2 : n.factorization 2 = padicValNat 2 n :=
    Nat.factorization_def n Nat.prime_two
  have hlt : 4 * padicValNat 2 n < 2 ^ padicValNat 2 n := four_mul_lt_two_pow ha
  rw [hfac2] at hp
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R9.H2 := by
  intro hAnalytic ⟨A, hCore⟩
  refine ⟨A, fun n hn ha5 heg hprod hsimple => ?_⟩
  set S := n.primeFactors.filter (fun p => p ^ n.factorization p ≤ 4 * padicValNat 2 n)
  have hno2 : ∀ p ∈ S, p ≠ 2 := two_not_mem_small_cluster ha5
  have hbounds : ∀ p ∈ S,
      0 ≤ ((p ^ n.factorization p : ℕ) : ℝ)⁻¹ ∧
      ((p ^ n.factorization p : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
    intro p hp
    have hp_mem : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_ne2 : p ≠ 2 := hno2 p hp
    have hp_ge3 : 3 ≤ p := by
      have := hp_pr.two_le
      omega
    have he_pos : 1 ≤ n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp_pr hn.2.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
    have hpow_ge3 : 3 ≤ p ^ n.factorization p := by
      calc
        3 ≤ p := hp_ge3
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hp_pr.pos he_pos
    have hpow_r : (2 : ℝ) ≤ ((p ^ n.factorization p : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ p ^ n.factorization p)
    refine ⟨by positivity, ?_⟩
    rw [one_div]
    exact inv_anti₀ (by norm_num : (0 : ℝ) < 2) hpow_r
  have hfloor2 : (2 / 9 : ℝ) <
      ∑ p ∈ S, (((p ^ n.factorization p : ℕ) : ℝ)⁻¹ -
        (((p ^ n.factorization p : ℕ) : ℝ)⁻¹) ^ 2 / 3) :=
    hAnalytic S (fun p => ((p ^ n.factorization p : ℕ) : ℝ)⁻¹) hbounds hprod
  have hfloor1 : (2 / 9 : ℝ) < ∑ p ∈ S, ((p ^ n.factorization p : ℕ) : ℝ)⁻¹ := by
    refine lt_of_lt_of_le hfloor2 ?_
    refine Finset.sum_le_sum fun p _ => ?_
    have hsq : 0 ≤ (((p ^ n.factorization p : ℕ) : ℝ)⁻¹) ^ 2 / 3 := by positivity
    linarith
  exact hCore n hn ha5 heg hprod hsimple hno2 hfloor2 hfloor1

end OMA.R_Erdos1052_erdos_1052_R9_H2_R5
