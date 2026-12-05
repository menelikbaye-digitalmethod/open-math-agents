import OMAReductions.R_OeisA17666_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Reduction OeisA17666.conjecture.R1.H2.R1.H2.R1.H1.R1 of step OeisA17666.conjecture.R1.H2.R1.H2.R1.H1
-- Credit: @Alewawa

/-! Bounds on the prime support of odd square multiply perfect numbers. -/

namespace OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma BigOperators

private def ratio (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem one_le_ratio {p : ℕ} (hp : 2 ≤ p) : 1 ≤ ratio p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  rw [ratio, le_div_iff₀ (by linarith)]
  linarith

private theorem ratio_pos {p : ℕ} (hp : 2 ≤ p) : 0 < ratio p :=
  zero_lt_one.trans_le (one_le_ratio hp)

private theorem ratio_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    ratio q ≤ ratio p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  rw [ratio, ratio, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [hpq']

private theorem prime_power_bound {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((σ 1 (p ^ e) : ℕ) : ℚ) / (p : ℚ) ^ e ≤ ratio p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hgeom := geom_sum_mul_add ((p : ℚ) - 1) (e + 1)
  rw [sub_add_cancel, pow_succ] at hgeom
  rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
  push_cast
  rw [ratio, div_le_div_iff₀ (by positivity) (by linarith)]
  linarith only [hgeom]

private theorem index_bound {n k : ℕ} (hn : n ≠ 0) (hs : σ 1 n = k * n) :
    (k : ℚ) ≤ ∏ p ∈ n.primeFactors, ratio p := by
  have hpos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  calc
    (k : ℚ) = ((σ 1 n : ℕ) : ℚ) / (n : ℚ) := by
      rw [hs, Nat.cast_mul, mul_div_cancel_right₀ _ hpos.ne']
    _ = ∏ p ∈ n.primeFactors,
        ((σ 1 (p ^ n.factorization p) : ℕ) : ℚ) / (p : ℚ) ^ n.factorization p := by
      rw [Finset.prod_div_distrib]
      congr 1
      · rw [isMultiplicative_sigma.multiplicative_factorization _ hn,
          Nat.prod_factorization_eq_prod_primeFactors, Nat.cast_prod]
      · have h := congrArg (fun x : ℕ => (x : ℚ)) (Nat.prod_primeFactors_pow_factorization hn)
        simpa only [Nat.cast_prod, Nat.cast_pow] using h
    _ ≤ ∏ p ∈ n.primeFactors, ratio p := by
      apply Finset.prod_le_prod
      · intro p hp
        positivity
      · intro p hp
        exact prime_power_bound (Nat.prime_of_mem_primeFactors hp) _

private def primesThrough (lo hi : ℕ) : Finset ℕ :=
  (Finset.range (hi + 1)).filter fun p => lo ≤ p ∧ p.Prime

private theorem prod_le_primesThrough {S : Finset ℕ} {lo hi : ℕ}
    (hlo : 2 ≤ lo) (hhi : 2 ≤ hi + 1)
    (hS : ∀ p ∈ S, lo ≤ p ∧ p.Prime)
    (hcard : S.card ≤ (primesThrough lo hi).card) :
    (∏ p ∈ S, ratio p) ≤ ∏ p ∈ primesThrough lo hi, ratio p := by
  let T := primesThrough lo hi
  let c := ratio (hi + 1)
  have hlarge : ∀ p ∈ S \ T, ratio p ≤ c := by
    intro p hp
    obtain ⟨hpS, hpT⟩ := Finset.mem_sdiff.mp hp
    have hgt : hi + 1 ≤ p := by
      by_contra! hlt
      exact hpT (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hS p hpS⟩)
    exact ratio_antitone hhi hgt
  have hsmall : ∀ p ∈ T \ S, c ≤ ratio p := by
    intro p hp
    have hpT := (Finset.mem_sdiff.mp hp).1
    obtain ⟨hlt, hpLo, _⟩ := Finset.mem_filter.mp hpT
    exact ratio_antitone (hlo.trans hpLo) (Finset.mem_range.mp hlt).le
  have hdiff : (S \ T).card ≤ (T \ S).card :=
    Finset.card_sdiff_le_card_sdiff_iff.mpr hcard
  have hrest : (∏ p ∈ S \ T, ratio p) ≤ ∏ p ∈ T \ S, ratio p := calc
    (∏ p ∈ S \ T, ratio p) ≤ ∏ _p ∈ S \ T, c :=
      Finset.prod_le_prod
        (fun p hp => (ratio_pos (hlo.trans (hS p (Finset.mem_sdiff.mp hp).1).1)).le) hlarge
    _ ≤ ∏ _p ∈ T \ S, c := by
      simp only [Finset.prod_const]
      exact pow_le_pow_right₀ (one_le_ratio hhi) hdiff
    _ ≤ ∏ p ∈ T \ S, ratio p :=
      Finset.prod_le_prod (fun _ _ => (ratio_pos hhi).le) hsmall
  change (∏ p ∈ S, ratio p) ≤ ∏ p ∈ T, ratio p
  rw [← Finset.prod_inter_mul_prod_sdiff S T, ← Finset.prod_inter_mul_prod_sdiff T S,
    Finset.inter_comm T S]
  refine mul_le_mul_of_nonneg_left hrest (Finset.prod_nonneg fun p hp => ?_)
  exact (ratio_pos (hlo.trans (hS p (Finset.mem_inter.mp hp).1).1)).le

private theorem card_bound {n k lo hi r : ℕ} {a : ℚ}
    (hn : n ≠ 0) (hs : σ 1 n = k * n)
    (hlo : 2 ≤ lo) (hhi : 2 ≤ hi + 1)
    (hprimes : ∀ p ∈ n.primeFactors, lo ≤ p)
    (hcard : (primesThrough lo hi).card = r)
    (hprod : (∏ p ∈ primesThrough lo hi, ratio p) < a)
    (ha : a ≤ (k : ℚ)) : r + 1 ≤ n.primeFactors.card := by
  by_contra! h
  have hle := prod_le_primesThrough hlo hhi
    (fun p hp => ⟨hprimes p hp, Nat.prime_of_mem_primeFactors hp⟩)
    (by rw [hcard]; omega)
  exact (not_lt_of_ge ha) ((index_bound hn hs).trans_lt (hle.trans_lt hprod))

private theorem prime_ge_three {n p : ℕ} (hodd : Odd n) (hp : p ∈ n.primeFactors) :
    3 ≤ p := by
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have hoddp := OMA.OddMultiperfect.prime_divisor_odd hodd hp
  rw [Nat.odd_iff] at hoddp
  omega

/-- Triperfect odd squares whose root is divisible by three. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 3 ∣ m → 8 ≤ m.primeFactors.card → σ 1 (m ^ 2) ≠ 3 * m ^ 2

/-- Triperfect odd squares whose root is not divisible by three. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → ¬ 3 ∣ m → 33 ≤ m.primeFactors.card → σ 1 (m ^ 2) ≠ 3 * m ^ 2

/-- Odd square multiperfect numbers with index at least five and at least 54 prime factors. -/
def H3 : Prop :=
  ∀ m k : ℕ, Odd m → Odd k → 5 ≤ k → 54 ≤ m.primeFactors.card →
    σ 1 (m ^ 2) ≠ k * m ^ 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 n k hn hnOdd hk _ hkOdd hSquare hs
  obtain ⟨m, rfl⟩ := hSquare
  have hn0 : m ^ 2 ≠ 0 := by omega
  have hmOdd : Odd m := (Nat.odd_pow_iff (by decide)).mp hnOdd
  have hsupport : (m ^ 2).primeFactors = m.primeFactors := Nat.primeFactors_pow _ (by decide)
  by_cases hk3 : k = 3
  · subst k
    by_cases hm3 : 3 ∣ m
    · apply h1 m hmOdd hm3 _ hs
      rw [← hsupport]
      exact card_bound (lo := 3) (hi := 19) (r := 7) (a := 3) hn0 hs
        (by decide) (by decide) (fun _ hp => prime_ge_three hnOdd hp)
        (by decide) (by decide +kernel) (by norm_num)
    · apply h2 m hmOdd hm3 _ hs
      rw [← hsupport]
      refine card_bound (lo := 5) (hi := 139) (r := 32) (a := 3) hn0 hs
        (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by norm_num)
      intro p hp
      have hp3 := prime_ge_three hnOdd hp
      have hpOdd := Nat.odd_iff.mp (OMA.OddMultiperfect.prime_divisor_odd hnOdd hp)
      have hpne : p ≠ 3 := by
        intro he
        subst p
        rw [hsupport] at hp
        exact hm3 (Nat.dvd_of_mem_primeFactors hp)
      omega
  · have hk5 : 5 ≤ k := by
      rw [Nat.odd_iff] at hkOdd
      omega
    apply h3 m k hmOdd hkOdd hk5 _ hs
    rw [← hsupport]
    exact card_bound (lo := 3) (hi := 251) (r := 53) (a := 5) hn0 hs
      (by decide) (by decide) (fun _ hp => prime_ge_three hnOdd hp)
      (by decide) (by decide +kernel) (by exact_mod_cast hk5)

end OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1
