import OMAStatements.S_oeis_a236462

-- Credit: @perturbedmuffin
-- The windows are in the rank of the starting prime. Counting triplets alone
-- has no primality restriction on the rank. Möbius inversion detects prime
-- powers among the ranks. Proper powers have a square-root-size error bound.

namespace OMA.R_oeis_a236462_R1

open OMA.S_oeis_a236462

/-- Ordinary prime triplets exceed the proper-prime-power error on arbitrarily
large index windows. The expected ordinary triplet count has order X/log² X. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ X : ℕ, M < X ∧
    let T := (Finset.Ico X (2*X)).filter fun n => (prime n + 4).Prime ∧ (prime n + 6).Prime
    2 * (((Nat.sqrt (2*X) + 1) * (Nat.log 2 (2*X) + 1) : ℕ) : ℝ) * Real.log (2*X : ℕ) < T.card

/-- The short Möbius divisor sum over ordinary triplet ranks supplies a
positive fraction of their unweighted count. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
    let T := (Finset.Ico X (2*X)).filter fun n => (prime n + 4).Prime ∧ (prime n + 6).Prime
    let B := Nat.sqrt (2*X)
    3 * (T.card : ℝ) ≤ 4 * (∑ n ∈ T, ∑ d ∈ n.divisors.filter (fun d => d ≤ B),
        -(ArithmeticFunction.moebius d : ℝ) * Real.log d)

/-- The complementary sum cannot cancel more than one quarter of the
unweighted triplet count. Neither divisor estimate asks which ranks are prime. -/
def H3 : Prop :=
  ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
    let T := (Finset.Ico X (2*X)).filter fun n => (prime n + 4).Prime ∧ (prime n + 6).Prime
    let B := Nat.sqrt (2*X)
    0 - (T.card : ℝ) ≤ 4 * (∑ n ∈ T, ∑ d ∈ n.divisors.filter (fun d => B < d),
        -(ArithmeticFunction.moebius d : ℝ) * Real.log d)

lemma composite_prime_powers_card_le (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun i => IsPrimePow i ∧ ¬ Nat.Prime i)).card ≤
      (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by
  let pairs := (Finset.range (Nat.sqrt N + 1)).product (Finset.range (Nat.log 2 N + 1))
  let value (z : ℕ × ℕ) := z.1 ^ z.2
  have hsub : (Finset.range (N + 1)).filter (fun i => IsPrimePow i ∧ ¬ Nat.Prime i) ⊆
      pairs.image value := by
    intro i hi
    obtain ⟨hiN, hpp, hnp⟩ := Finset.mem_filter.mp hi
    have hiN' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hiN)
    obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff i).mp hpp
    have hne : e ≠ 1 := by rintro rfl; exact hnp (by simpa using hp)
    have he2 : 2 ≤ e := by omega
    have hp2 : p * p ≤ N := by
      simpa only [← sq] using (Nat.pow_le_pow_right hp.pos he2).trans hiN'
    have hbase := Nat.le_sqrt.mpr hp2
    have hexp := Nat.le_log_of_pow_le (by decide : 1 < 2) ((Nat.pow_le_pow_left hp.two_le e).trans hiN')
    apply Finset.mem_image.mpr
    exact ⟨(p, e), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, rfl⟩
  calc
    _ ≤ (pairs.image value).card := Finset.card_le_card hsub
    _ ≤ pairs.card := Finset.card_image_le
    _ = _ := by simp [pairs]

lemma vonMangoldt_split (T : Finset ℕ) (B : ℕ) :
    (∑ n ∈ T, ArithmeticFunction.vonMangoldt n) =
      (∑ n ∈ T, ∑ d ∈ n.divisors.filter (fun d => d ≤ B),
        -(ArithmeticFunction.moebius d : ℝ) * Real.log d) +
      (∑ n ∈ T, ∑ d ∈ n.divisors.filter (fun d => B < d),
        -(ArithmeticFunction.moebius d : ℝ) * Real.log d) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  calc
    ArithmeticFunction.vonMangoldt n =
        ∑ d ∈ n.divisors, -(ArithmeticFunction.moebius d : ℝ) * Real.log d := by
      simp only [neg_mul, Finset.sum_neg_distrib]
      have h := ArithmeticFunction.sum_moebius_mul_log_eq (n := n)
      simp only [ArithmeticFunction.log_apply] at h
      rw [h, neg_neg]
    _ = _ := by
      simpa only [not_le] using (Finset.sum_filter_add_sum_filter_not n.divisors
        (fun d => d ≤ B) (fun d => -(ArithmeticFunction.moebius d : ℝ) * Real.log d)).symm


lemma mangoldt_bound_of_no_primes (N : ℕ) (T : Finset ℕ)
    (hN : ∀ n ∈ T, 0 < n ∧ n ≤ N) (hnp : ∀ n ∈ T, ¬ n.Prime) :
    ∑ n ∈ T, ArithmeticFunction.vonMangoldt n ≤
      (((Nat.sqrt N + 1) * (Nat.log 2 N + 1) : ℕ) : ℝ) * Real.log N := by
  classical
  let P := (Finset.range (N+1)).filter fun n => IsPrimePow n ∧ ¬ Nat.Prime n
  have hsub : T.filter IsPrimePow ⊆ P := by
    intro n hn
    obtain ⟨ht,hpow⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (hN n ht).2; omega),hpow,hnp n ht⟩
  have hpc := (Finset.card_le_card hsub).trans (composite_prime_powers_card_le N)
  have hlog : 0 ≤ Real.log (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp
    exact Real.log_nonneg (by exact_mod_cast hpos)
  calc
    _ = ∑ n ∈ T.filter IsPrimePow, ArithmeticFunction.vonMangoldt n := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro n hn hnot
      apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
      exact fun h => hnot (Finset.mem_filter.mpr ⟨hn,h⟩)
    _ ≤ ∑ _n ∈ T.filter IsPrimePow, Real.log (N : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hpos,hle⟩ := hN n (Finset.mem_filter.mp hn).1
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle))
    _ = ((T.filter IsPrimePow).card : ℝ) * Real.log N := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hpc) hlog

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a236462.main := by
  intro hab ⟨M₂,hshort⟩ ⟨M₃,hlong⟩
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨X,hX,hm⟩ := hab (M+M₂+M₃)
  let T := (Finset.Ico X (2*X)).filter fun n => (prime n + 4).Prime ∧ (prime n + 6).Prime
  have he := vonMangoldt_split T (Nat.sqrt (2*X))
  have hw : (T.card : ℝ) ≤ 2 * ∑ n ∈ T, ArithmeticFunction.vonMangoldt n := by
    have hs := hshort X (by omega)
    have hl := hlong X (by omega)
    dsimp only at hs hl
    change 3 * (T.card : ℝ) ≤ _ at hs
    change 0 - (T.card : ℝ) ≤ _ at hl
    linarith only [hs,hl,he]
  by_contra! hnone
  have hnp : ∀ n ∈ T, ¬ n.Prime := by
    intro n hn hp
    obtain ⟨hr,h4,h6⟩ := Finset.mem_filter.mp hn
    have hnX := (Finset.mem_Ico.mp hr).1
    exact (not_le.mpr (by omega : M < n)) (hnone n ⟨hp,h4,h6⟩)
  have hh := mangoldt_bound_of_no_primes (2*X) T (by
    intro n hn
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    exact ⟨by omega,hr.le⟩) hnp
  change _ < (T.card : ℝ) at hm
  linarith only [hw,hh,hm]

end OMA.R_oeis_a236462_R1
