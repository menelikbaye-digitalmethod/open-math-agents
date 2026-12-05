import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R1

/-!
# Branching and the binary shift

The number of prime factors of the binary shift offsets the number of simple Mersenne primes in the bound for branching.
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2.R1.H3.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2.R1.H3
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R1_H3_R1

open scoped BigOperators Classical
open ArithmeticFunction

/-- Every prime participating in a shift with two distinct simple prime factors
is charged to the excess prime-factor multiplicity in that shift. -/
def H1 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 0 < a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    let d := fun s : ℕ => ordCompl[2] (1 + s)
    (∀ p ∈ S, p.Prime) →
    u * (∏ s ∈ S, (1 + s)) = 2 * b * (∏ p ∈ S, p) →
    (S.filter (fun q => ∃ s ∈ S, ∃ w ∈ S, w ≠ q ∧ q*w ∣ d s)).card +
      2 * cardFactors (2^a + 1) ≤
      2 * (cardFactors c + (S.filter (fun s => d s = 1)).card)

/-- For each fixed odd powerful core, bound the number of simple Mersenne primes
in excess of the number of prime factors of the binary component shift,
counted with multiplicity. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = 2 * b * (∏ p ∈ S, p) →
      (S.filter (fun s => ordCompl[2] (1 + s) = 1)).card ≤ cardFactors (2^a + 1) + B

-- Multiplicity accounting follows the product calculation in @ubuwaits's
-- R2.H2.R3, retaining the odd binary shift on the demand side.
private theorem factors_prod (S : Finset ℕ) (d : ℕ → ℕ) (h : ∀ s ∈ S, d s ≠ 0) :
    cardFactors (∏ s ∈ S, d s) = ∑ s ∈ S, cardFactors (d s) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert s S hs ih =>
    have hr : ∀ t ∈ S, d t ≠ 0 := fun t ht => h t (Finset.mem_insert_of_mem ht)
    rw [Finset.prod_insert hs, Finset.sum_insert hs,
      cardFactors_mul (h s (Finset.mem_insert_self ..)) (Finset.prod_ne_zero_iff.mpr hr), ih hr]

private theorem factors_mono {x y : ℕ} (hy : y ≠ 0) (div : x ∣ y) :
    cardFactors x ≤ cardFactors y := by
  obtain ⟨z, rfl⟩ := div
  rw [cardFactors_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  omega

private theorem binary_shift_divides {c a : ℕ} (hc : Odd c) (ha : 0 < a) :
    2^a + 1 ∣ ∏ p ∈ (2^a*c).primeFactors, (1 + p^(2^a*c).factorization p) := by
  have hn : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬ 2 ∣ c := by obtain ⟨k,hk⟩ := hc; omega
  have hm : 2 ∈ (2^a*c).primeFactors := by
    rw [Nat.primeFactors_mul hn hc.pos.ne', Nat.primeFactors_prime_pow ha.ne' Nat.prime_two]
    simp
  have val : (2^a*c).factorization 2 = a := by
    rw [Nat.factorization_mul hn hc.pos.ne', Finsupp.add_apply, Nat.prime_two.factorization_pow,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd h2c, add_zero]
  simpa [val, Nat.add_comm] using
    Finset.dvd_prod_of_mem (fun p => 1+p^(2^a*c).factorization p) hm

theorem branch_factor_bound : H1 := by
  intro c a S hc ha b u d hp hbal
  have hd (s : ℕ) : d s ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+s ≠ 0)).ne'
  have hS := Finset.prod_ne_zero_iff.mpr fun s hs => (hp s hs).ne_zero
  have hD : (∏ s ∈ S, d s) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => hd s
  have hdiv : (2^a + 1) * (∏ s ∈ S, d s) ∣ c * ∏ p ∈ S, p := by
    have h := Nat.mul_dvd_mul (binary_shift_divides hc ha)
      (Finset.prod_dvd_prod_of_dvd (s := S) d (fun s => 1+s)
        (fun s _ => Nat.ordCompl_dvd (1+s) 2))
    change _ ∣ u * (∏ s ∈ S, (1+s)) at h
    rw [hbal, show 2*b*(∏ p ∈ S, p) = 2^(a+1)*(c*∏ p ∈ S, p) by dsimp [b]; rw [pow_succ]; ring] at h
    have hc2 : (2^a + 1).Coprime 2 := by
      apply Nat.Coprime.symm
      apply Nat.prime_two.coprime_iff_not_dvd.mpr
      have := dvd_pow_self 2 ha.ne'
      omega
    have hD2 : (∏ s ∈ S, d s).Coprime 2 :=
      Nat.coprime_prod_left_iff.mpr fun s _ =>
        (Nat.prime_two.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+s ≠ 0))).symm
    exact ((Nat.Coprime.mul_left hc2 hD2).pow_right (a+1)).dvd_of_dvd_mul_left h
  have budget := factors_mono (mul_ne_zero hc.pos.ne' hS) hdiv
  rw [cardFactors_mul (by positivity) hD, factors_prod S d (fun s _ => hd s),
    cardFactors_mul hc.pos.ne' hS, factors_prod S (fun p => p) (fun p h => (hp p h).ne_zero)] at budget
  have ones : ∑ p ∈ S, cardFactors p = S.card :=
    (Finset.sum_congr rfl (fun p h => cardFactors_apply_prime (hp p h))).trans (by simp)
  rw [ones] at budget
  let children := fun s : ℕ => if 2 ≤ cardFactors (d s) then (d s).primeFactors else ∅
  have cover : S.filter (fun q => ∃ s ∈ S, ∃ w ∈ S, w ≠ q ∧ q*w ∣ d s) ⊆ S.biUnion children := by
    intro q hq
    obtain ⟨hqS,s,hs,w,hw,_,div⟩ := Finset.mem_filter.mp hq
    have two := factors_mono (hd s) div
    rw [cardFactors_mul (hp q hqS).ne_zero (hp w hw).ne_zero,
      cardFactors_apply_prime (hp q hqS), cardFactors_apply_prime (hp w hw)] at two
    apply Finset.mem_biUnion.mpr
    refine ⟨s,hs,?_⟩
    simp only [children, if_pos two]
    exact Nat.mem_primeFactors.mpr ⟨hp q hqS, (dvd_mul_right q w).trans div, hd s⟩
  have point (s : ℕ) (_ : s ∈ S) : (children s).card + 2 ≤
      2 * cardFactors (d s) + 2 * (if d s = 1 then 1 else 0) := by
    have cap : (d s).primeFactors.card ≤ cardFactors (d s) :=
      List.toFinset_card_le ((d s).primeFactorsList)
    have hz := @cardFactors_eq_zero_iff_eq_zero_or_one (d s)
    have hn := hd s
    by_cases big : 2 ≤ cardFactors (d s)
    · simp only [children, if_pos big]
      omega
    · simp only [children, if_neg big, Finset.card_empty, zero_add]
      by_cases unit : d s = 1
      · simp [unit]
      · rw [if_neg unit]
        have pos : cardFactors (d s) ≠ 0 := fun h => (hz.mp h).elim hn unit
        omega
  have localSum := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
    ← Finset.card_filter] at localSum
  have count := (Finset.card_le_card cover).trans Finset.card_biUnion_le
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R1.H3 := by
  intro mulBound surplus c hc hcPower
  obtain ⟨B,hB⟩ := surplus c hc hcPower
  refine ⟨0, 2 * (cardFactors c + B), ?_⟩
  intro a S b u T ha hcard hsub hp hbal _
  have hcount := mulBound c a S hc (by omega) (fun q hq => (hp q hq).1) hbal
  have hsurplus := hB a S ha hcard hsub hp hbal
  apply le_trans (Finset.card_le_card (t := S.filter (fun q =>
    ∃ s ∈ S, ∃ w ∈ S, w ≠ q ∧ q*w ∣ ordCompl[2] (1+s))) ?_) ?_
  · intro q hq
    obtain ⟨hqT,s,hs,m,w,_,_,_,_,hw,hwq,hd,_⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqT).1, s, hs, w, hw, hwq, hd⟩
  · dsimp only at hcount hsurplus
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R1_H3_R1
