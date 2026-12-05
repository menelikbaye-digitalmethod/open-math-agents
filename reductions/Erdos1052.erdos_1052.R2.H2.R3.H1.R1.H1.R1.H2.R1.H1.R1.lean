import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Multiplicity

-- Reduction of step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H2.R1.H1.
-- Credit: @MacChan1203
-- Write m for the odd part of a and N for the integer 2^a + 1.
-- A prime common to m and N occurs to strictly higher multiplicity in c than in m.
-- The two remaining questions concern only primes of m outside N.

-- Seed divisibility and the valuation of the product over S are from PR 40152.
-- The parent divisor-count formulation is from PR 45278.

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1_H1_R1

/-- Bound the number of distinct prime divisors of m that do not divide N. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 < ordCompl[2] a → (¬ ∃ t : ℕ, a = 3 ^ t) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (((ordCompl[2] a).primeFactors).filter (fun q => ¬ q ∣ 2 ^ a + 1)).card ≤ K

/-- Bound each individual exponent among those prime divisors, uniformly in a and S. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 < ordCompl[2] a → (¬ ∃ t : ℕ, a = 3 ^ t) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ (ordCompl[2] a).primeFactors, ¬ q ∣ 2 ^ a + 1 →
        (ordCompl[2] a).factorization q ≤ K

/-- Stripping p from the exponent and applying LTE leaves one extra factor of p in the seed. -/
theorem seed_exponent_gap {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hs : p ∣ 2^a + 1) :
    (ordCompl[2] a).factorization p < (2^a + 1).factorization p := by
  have ho : Odd p := ((even_two.pow_of_ne_zero ha.ne').add_odd odd_one).of_dvd_nat hs
  have hp2 : p ≠ 2 := by obtain ⟨k,hk⟩ := ho; omega
  have : Fact p.Prime := ⟨hp⟩
  let t := a.factorization p
  let b := ordCompl[p] a
  have hsplit : b * p^t = a := by
    simpa only [b,t,mul_comm] using Nat.ordProj_mul_ordCompl_eq_self a p
  have hsmall : p ∣ 2^b + 1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hs
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at hz ⊢
    rw [← hsplit, pow_mul, ZMod.pow_card_pow] at hz
    exact hz
  have hnot : ¬ p ∣ 2^b := fun hd =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))
  have he := padicValNat.pow_add_pow ho hsmall hnot (ho.pow (n := t))
  rw [one_pow, ← pow_mul, hsplit, ← Nat.factorization_def _ hp,
    ← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp,
    Nat.factorization_pow_self hp] at he
  have hpos := hp.factorization_pos_of_dvd (by positivity : 2^b+1 ≠ 0) hsmall
  have hm := (Nat.factorization_le_iff_dvd (Nat.ordCompl_pos 2 ha.ne').ne' ha.ne').mpr
    (Nat.ordCompl_dvd a 2) p
  change (ordCompl[2] a).factorization p ≤ t at hm
  omega

/-- A repeated factor of the seed must be supplied by the fixed core. -/
theorem seed_prime_exponent_strict {a c p : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : c ≠ 0) (hP : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c)
    (hseed : 2^a+1 ∣ c * ∏ q ∈ S, q) (hm : p ∈ (ordCompl[2] a).primeFactors)
    (hs : p ∣ 2^a+1) : (ordCompl[2] a).factorization p < c.factorization p := by
  classical
  obtain ⟨hp, hpm, hm0⟩ := Nat.mem_primeFactors.mp hm
  have hv := hp.factorization_pos_of_dvd hm0 hpm
  have gap := seed_exponent_gap ha hp hs
  have hprod : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hP q hq).1.ne_zero
  have hle := (Nat.factorization_le_iff_dvd (by positivity) (mul_ne_zero hc hprod)).mpr hseed p
  rw [Nat.factorization_mul hc hprod, Finsupp.add_apply,
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1.factorization_prime_prod
      (fun q hq => (hP q hq).1)] at hle
  by_cases hmem : p ∈ S
  · have hpc : ¬ p ∣ c := fun hd => (hP p hmem).2 (dvd_mul_of_dvd_right hd _)
    rw [if_pos hmem, Nat.factorization_eq_zero_of_not_dvd hpc] at hle
    omega
  · rw [if_neg hmem, add_zero] at hle
    exact gap.trans_le hle

/-- Apply the divisor product formula separately to shared and remaining prime factors. -/
theorem strict_divisor_bound_of_seed {m N c A B : ℕ} (hm : m ≠ 0)
    (hseed : ∀ q ∈ m.primeFactors, q ∣ N → m.factorization q < c.factorization q)
    (hsupport : (m.primeFactors.filter (fun q => ¬ q ∣ N)).card ≤ A)
    (hpower : ∀ q ∈ m.primeFactors, ¬ q ∣ N → m.factorization q ≤ B) :
    m.divisors.card ≤ (∏ q ∈ c.primeFactors, c.factorization q) * (B + 1) ^ A := by
  let shared := m.primeFactors.filter (fun q => q ∣ N)
  let remaining := m.primeFactors.filter (fun q => ¬ q ∣ N)
  have hsub : shared ⊆ c.primeFactors := by
    intro q hq
    obtain ⟨hmq, hNq⟩ := Finset.mem_filter.mp hq
    have hmpos : 0 < m.factorization q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmq)
    exact Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (lt_trans hmpos (hseed q hmq hNq)))
  have hshared : (∏ q ∈ shared, (m.factorization q + 1)) ≤ ∏ q ∈ c.primeFactors, c.factorization q := by
    calc
      _ ≤ ∏ q ∈ shared, c.factorization q := by
        apply Finset.prod_le_prod'
        intro q hq
        obtain ⟨hmq, hNq⟩ := Finset.mem_filter.mp hq
        exact hseed q hmq hNq
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' hsub (by
        intro q hq _
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq))
  have hremaining : (∏ q ∈ remaining, (m.factorization q + 1)) ≤ (B+1)^A := by
    calc
      _ ≤ (B+1)^remaining.card := by
        apply Finset.prod_le_pow_card
        intro q hq
        obtain ⟨hmq, hNq⟩ := Finset.mem_filter.mp hq
        exact Nat.succ_le_succ (hpower q hmq hNq)
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hsupport
  calc
    m.divisors.card = (∏ q ∈ shared, (m.factorization q + 1)) *
        ∏ q ∈ remaining, (m.factorization q + 1) := by
      rw [Nat.card_divisors hm]
      exact (Finset.prod_filter_mul_prod_filter_not _ (fun q => q ∣ N) _).symm
    _ ≤ _ := Nat.mul_le_mul hshared hremaining

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro h₁ h₂ c hc hpowerful
  obtain ⟨A, hA⟩ := h₁ c hc hpowerful
  obtain ⟨B, hB⟩ := h₂ c hc hpowerful
  refine ⟨(∏ p ∈ c.primeFactors, c.factorization p) * (B + 1) ^ A, ?_⟩
  intro a S
  dsimp only
  intro ha hm hthree hcard hinc hpr hbalance
  have ha0 : 0 < a := by omega
  have hseed := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1.seed_dvd_core_mul_S ha0 hc hpr hbalance
  apply strict_divisor_bound_of_seed (by omega : ordCompl[2] a ≠ 0) (N := 2 ^ a + 1)
  · intro q hq hs
    exact seed_prime_exponent_strict ha0 hc.pos.ne' hpr hseed hq hs
  · exact hA a S ha hm hthree hcard hinc hpr hbalance
  · exact hB a S ha hm hthree hcard hinc hpr hbalance

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1_H1_R1
