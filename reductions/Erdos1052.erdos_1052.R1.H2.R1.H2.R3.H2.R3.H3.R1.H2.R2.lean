import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3_H3_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R3.H3.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R3.H3.R1.H2
-- Credit: @csjune

/-!
# Repeated prime divisors in a fixed ternary tower

Write the binary exponent as a = c * 3^j with 3 not dividing c. Every distinguished
prime z congruent to 17 modulo 24 already divides 2^c+1 with the same multiplicity.
The rational product constraint gives 2101 |S| + 6299 ≤ 4z, where S is the set of
repeated odd prime divisors of the unitary perfect number.

For fixed c, the sets of odd primes whose squares divide 2^(c*3^j)+1 increase with j.
If any one level exceeds the cardinal bound, no higher level is admissible.
Otherwise those sets stabilize. The two open tasks are a uniform bound for c and
a bound for j on fixed towers whose entire square-prime support occurs at a finite level.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3_H3_R1_H2_R2

open scoped Classical BigOperators
open Finset

private lemma signed_odd {p b m : ℕ} (hm : Odd m) :
    p ∣ b ^ m + 1 ↔ orderOf (-(b : ZMod p)) ∣ m := by
  rw [orderOf_dvd_iff_pow_eq_one, hm.neg_pow, ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination - h

/-- A prime equal to two modulo three sees the same root at every ternary level. -/
theorem root_at_base {p c j : ℕ} (hp : p.Prime) (hres : p % 3 = 2) :
    p ∣ 2 ^ (c * 3 ^ j) + 1 ↔ p ∣ 2 ^ c + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let b : ℕ := 2 ^ c
  have ho : Odd (3 ^ j : ℕ) := (by decide : Odd (3 : ℕ)).pow
  have h₁ := signed_odd (p := p) (b := b) ho
  have hbase : p ∣ b + 1 ↔ orderOf (-(b : ZMod p)) ∣ 1 := by
    simpa using (signed_odd (p := p) (b := b) (m := 1) (by decide))
  rw [pow_mul]
  change p ∣ b ^ (3 ^ j) + 1 ↔ p ∣ b + 1
  rw [h₁, hbase]
  constructor
  · intro hd
    have hne : -(b : ZMod p) ≠ 0 := by
      intro he
      have hev := orderOf_dvd_iff_pow_eq_one.mp hd
      rw [he, zero_pow ho.pos.ne'] at hev
      exact zero_ne_one hev
    have hcop : Nat.Coprime (3 ^ j) (p - 1) :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3 ∣ p - 1)).pow_left _
    simpa [hcop.gcd_eq_one] using Nat.dvd_gcd hd (ZMod.orderOf_dvd_card_sub_one hne)
  · exact fun h => h.trans (one_dvd _)

/-- The valuation too is unchanged at every odd prime in that residue class. -/
theorem valuation_at_base {p c j : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hres : p % 3 = 2) :
    (2 ^ (c * 3 ^ j) + 1).factorization p = (2 ^ c + 1).factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hd : p ∣ 2 ^ c + 1
  · have ho : Odd (3 ^ j : ℕ) := (by decide : Odd (3 : ℕ)).pow
    have hb : ¬p ∣ 2 ^ c := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hd)
    have h3 : ¬p ∣ 3 ^ j := fun h => (show p ≠ 3 by omega)
      ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
    have hval := padicValNat.pow_add_pow (hp.odd_of_ne_two h2) hd hb ho
    simp only [one_pow, ← pow_mul, ← Nat.factorization_def _ hp,
      Nat.factorization_eq_zero_of_not_dvd h3, add_zero] at hval
    exact hval
  · rw [Nat.factorization_eq_zero_of_not_dvd hd,
      Nat.factorization_eq_zero_of_not_dvd (fun h => hd ((root_at_base hp hres).mp h))]

private lemma sum_excess_le (S : Finset ℕ) (g : ℕ → ℚ) (hg : ∀ w ∈ S, 0 ≤ g w) :
    1+ ∑ w ∈ S, g w ≤ ∏ w ∈ S, (1 + g w) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
    have hu (w) (hw : w ∈ U) := hg w (mem_insert_of_mem hw)
    have hi := ih hu
    have hx0 := hg x (mem_insert_self x U)
    have hu0 := Finset.sum_nonneg hu
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hm := mul_le_mul_of_nonneg_left hi (show 0 ≤ 1 + g x by linarith)
    nlinarith [mul_nonneg hx0 hu0]

theorem total_excess (S : Finset ℕ) (hpos : ∀ w ∈ S, S.card + 3 ≤ w)
    (cap : ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - S.card)) ≤ 2101 / 2097) :
    ∑ w ∈ S, (((S.card : ℚ) + 3) / ((w : ℚ) - 2 - S.card)) ≤ 4 / 2097 := by
  let g (w : ℕ) := ((S.card : ℚ) + 3) / ((w : ℚ) - 2 - S.card)
  have pos (w) (hw : w ∈ S) : 0 < (w : ℚ) - 2 - S.card := by
    have h : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast hpos w hw
    linarith
  have g0 (w) (hw : w ∈ S) : 0 ≤ g w := div_nonneg (by positivity) (pos w hw).le
  have he : ∏ w ∈ S, (1 + g w) = ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - S.card)) := by
    apply Finset.prod_congr rfl
    intro w hw
    dsimp [g]
    field_simp [(pos w hw).ne']
    ring
  have hh := (sum_excess_le S g g0).trans (he.trans_le cap)
  change ∑ w ∈ S, g w ≤ 4 / 2097
  linarith

theorem one_root_budget {S : Finset ℕ} {z : ℕ} (hz : z ∈ S) (hpos : ∀ w ∈ S, S.card + 3 ≤ w)
    (cap : ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - S.card)) ≤ 2101 / 2097) :
    2101 * S.card + 6299 ≤ 4 * z := by
  have pos (w) (hw : w ∈ S) : 0 < (w : ℚ) - 2 - S.card := by
    have h : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast hpos w hw
    linarith
  have ha := Finset.single_le_sum (f := fun w : ℕ => ((S.card : ℚ) + 3) / ((w : ℚ) - 2 - S.card))
    (fun w hw => div_nonneg (by positivity) (pos w hw).le) hz
  have hb := (div_le_iff₀ (pos z hz)).mp (ha.trans (total_excess S hpos cap))
  have hc : 2101 * (S.card : ℚ) + 6299 ≤ 4 * z := by linarith
  exact_mod_cast hc

/-- Bounded monotone sequences of finite sets reach their entire union. -/
theorem stabilizes (F : ℕ → Finset ℕ) (hm : Monotone F) (B : ℕ) (hb : ∀ j, (F j).card ≤ B) :
    ∃ i, ∀ j, F j ⊆ F i := by
  induction B with
  | zero =>
    refine ⟨0, fun j => ?_⟩
    have he : F j = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hb j))
    rw [he]
    exact empty_subset _
  | succ B ih =>
    by_cases attains : ∃ i, (F i).card = B + 1
    · obtain ⟨i, hi⟩ := attains
      refine ⟨i, fun j => ?_⟩
      rcases le_total j i with h | h
      · exact hm h
      · exact (Finset.eq_of_subset_of_card_le (hm h) (hi ▸ hb j)).ge
    · apply ih
      intro j
      have h := hb j
      have ne : (F j).card ≠ B + 1 := fun e => attains ⟨j, e⟩
      omega

/-- A fixed three-free exponent only needs attention when all square primes in its
ternary tower already occur by one finite level. -/
theorem bounded_from_towers (G : ℕ → Prop) (K : ℕ → ℕ)
    (base : ∃ C : ℕ, ∀ a, G a → ordCompl[3] a ≤ C)
    (support : ∀ c j : ℕ, G (c * 3 ^ j) → ∃ S : Finset ℕ, S.card ≤ K c ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ 2 ^ (c * 3 ^ j) + 1 → p ∈ S)
    (stable : ∀ c i : ℕ,
      (∀ j p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ 2 ^ (c * 3 ^ j) + 1 → p ^ 2 ∣ 2 ^ (c * 3 ^ i) + 1) →
      ∃ J : ℕ, ∀ a, G a → ordCompl[3] a = c → a.factorization 3 ≤ J) :
    ∃ A : ℕ, ∀ a, G a → a ≤ A := by
  classical
  have row (c : ℕ) : ∃ J : ℕ, ∀ a, G a → ordCompl[3] a = c → a.factorization 3 ≤ J := by
    let F (j : ℕ) := (2 ^ (c * 3 ^ j) + 1).primeFactors.filter fun p => p ≠ 2 ∧ p ^ 2 ∣ 2 ^ (c * 3 ^ j) + 1
    have memF (j p : ℕ) : p ∈ F j ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ 2 ^ (c * 3 ^ j) + 1 := by
      constructor
      · intro hm
        obtain ⟨hf, h₂, hd⟩ := mem_filter.mp hm
        exact ⟨(Nat.mem_primeFactors.mp hf).1, h₂, hd⟩
      · rintro ⟨hp, h₂, hd⟩
        exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨hp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd, Nat.succ_ne_zero _⟩, h₂, hd⟩
    have mono : Monotone F := by
      intro i j hij p hp
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      obtain ⟨pp, h₂, hd⟩ := (memF i p).mp hp
      have ho : Odd ((3 : ℕ) ^ d) := (by decide : Odd (3 : ℕ)).pow
      have H := ho.nat_add_dvd_pow_add_pow (2 ^ (c * 3 ^ i)) 1
      have grow : 2 ^ (c * 3 ^ i) + 1 ∣ 2 ^ (c * 3 ^ (i + d)) + 1 := by
        simpa only [one_pow, ←pow_mul, pow_add, Nat.mul_assoc] using H
      exact (memF _ _).mpr ⟨pp, h₂, hd.trans grow⟩
    by_cases large : ∃ i, K c < (F i).card
    · obtain ⟨i, hi⟩ := large
      refine ⟨i, ?_⟩
      intro a ha hc
      have he : c * 3 ^ (a.factorization 3) = a := by
        rw [← hc, Nat.mul_comm]
        exact Nat.ordProj_mul_ordCompl_eq_self a 3
      obtain ⟨S, hS, hinc⟩ := support c (a.factorization 3) (he.symm ▸ ha)
      have sub : F (a.factorization 3) ⊆ S := by
        intro p hp
        obtain ⟨pp, h₂, hd⟩ := (memF _ _).mp hp
        exact hinc p pp h₂ hd
      by_contra! h
      exact hi.not_ge ((Finset.card_le_card ((mono h.le).trans sub)).trans hS)
    · obtain ⟨i, hi⟩ := stabilizes F mono (K c) (fun j =>
        le_of_not_gt fun h => large ⟨j, h⟩)
      apply stable c i
      intro j p pp h₂ hd
      exact ((memF i p).mp (hi j ((memF j p).mpr ⟨pp, h₂, hd⟩))).2.2
  obtain ⟨C, hC⟩ := base
  choose J hJ using row
  let e := (range (C + 1)).sup J
  refine ⟨C * 3 ^ e, ?_⟩
  intro a ha
  have hmem : ordCompl[3] a ∈ range (C + 1) := mem_range.mpr (Nat.lt_succ_of_le (hC a ha))
  have hb : a.factorization 3 ≤ e := (hJ _ a ha rfl).trans (Finset.le_sup hmem)
  calc
    a = ordCompl[3] a * 3 ^ (a.factorization 3) := by
      rw [Nat.mul_comm]; exact (Nat.ordProj_mul_ordCompl_eq_self a 3).symm
    _ ≤ _ := Nat.mul_le_mul (hC a ha) (Nat.pow_le_pow_right (by decide) hb)

/-- Bound the part of the exponent coprime to three over the original configurations. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (S : Finset ℕ), let a := padicValNat 2 n
    (Erdos1052.IsUnitaryPerfect n ∧ 0 < a ∧ 2 ^ a + 1 ∣ n / 2 ^ a ∧ ¬ Squarefree (n / 2 ^ a) ∧
     (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
     (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
     (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card))) ≤ 2101 / 2097 ∧
     4 ≤ a ∧ 4 ∣ a ∧ 3 ≤ ordCompl[2] a ∧ Odd (ordCompl[2] a) ∧ n.factorization 3 = 1 ∧
     2 ^ (2 ^ (a.factorization 2)) + 1 ∣ 2 ^ a + 1 ∧
     (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ a + 1 ∧ Even (n.factorization z)) ∧
     (24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ∧
     3 * 2 ^ (a.factorization 2) ≤ a ∧ (2 ^ (2 ^ (a.factorization 2)) + 1).primeFactors ⊆ n.primeFactors.erase 2) → ordCompl[3] a ≤ C

/-- At one fixed base, bound the ternary exponent only when no later level adds
an odd square prime to the set already seen at level i. -/
def H2 : Prop :=
  ∀ c i : ℕ, (∀ j p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ 2 ^ (c * 3 ^ j) + 1 → p ^ 2 ∣ 2 ^ (c * 3 ^ i) + 1) →
    ∃ J : ℕ, ∀ (n : ℕ) (S : Finset ℕ), let a := padicValNat 2 n
      (Erdos1052.IsUnitaryPerfect n ∧ 0 < a ∧ 2 ^ a + 1 ∣ n / 2 ^ a ∧ ¬ Squarefree (n / 2 ^ a) ∧
       (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
       (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
       (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card))) ≤ 2101 / 2097 ∧
       4 ≤ a ∧ 4 ∣ a ∧ 3 ≤ ordCompl[2] a ∧ Odd (ordCompl[2] a) ∧ n.factorization 3 = 1 ∧
       2 ^ (2 ^ (a.factorization 2)) + 1 ∣ 2 ^ a + 1 ∧
       (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ a + 1 ∧ Even (n.factorization z)) ∧
       (24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ∧
       3 * 2 ^ (a.factorization 2) ≤ a ∧ (2 ^ (2 ^ (a.factorization 2)) + 1).primeFactors ⊆ n.primeFactors.erase 2) → ordCompl[3] a = c → a.factorization 3 ≤ J

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3_H3_R1.H2 := by
  rintro ⟨C, hC⟩ hstable
  let good (n : ℕ) (S : Finset ℕ) : Prop := let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n ∧ 0 < a ∧ 2 ^ a + 1 ∣ n / 2 ^ a ∧ ¬ Squarefree (n / 2 ^ a) ∧
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
    (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card))) ≤ 2101 / 2097 ∧
    4 ≤ a ∧ 4 ∣ a ∧ 3 ≤ ordCompl[2] a ∧ Odd (ordCompl[2] a) ∧ n.factorization 3 = 1 ∧
    2 ^ (2 ^ (a.factorization 2)) + 1 ∣ 2 ^ a + 1 ∧
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ a + 1 ∧ Even (n.factorization z)) ∧
    (24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ∧
    3 * 2 ^ (a.factorization 2) ≤ a ∧ (2 ^ (2 ^ (a.factorization 2)) + 1).primeFactors ⊆ n.primeFactors.erase 2
  let G (a : ℕ) := ∃ (n : ℕ) (S : Finset ℕ), padicValNat 2 n = a ∧ good n S
  let K (c : ℕ) := (4 * (2 ^ c + 1) - 6299) / 2101
  have base : ∃ C : ℕ, ∀ a, G a → ordCompl[3] a ≤ C := by
    refine ⟨C, ?_⟩
    rintro _ ⟨n, S, rfl, hg⟩
    exact hC n S hg
  have support (c j) (hG : G (c * 3 ^ j)) : ∃ S : Finset ℕ, S.card ≤ K c ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ 2 ^ (c * 3 ^ j) + 1 → p ∈ S := by
    obtain ⟨n, S, he, hg⟩ := hG
    obtain ⟨_, _, hd, _, hs, hpos, hcap, _, _, _, _, _, _, hz, _, _, _⟩ := hg
    obtain ⟨z, hzS, hzp, _, hz24, hzd, _⟩ := hz
    have hsmall := (root_at_base (c := c) (j := j) hzp (by omega : z % 3 = 2)).mp (he ▸ hzd)
    have hzle := Nat.le_of_dvd (by positivity : 0 < 2 ^ c + 1) hsmall
    have limit := one_root_budget hzS (fun w hw => (hpos w hw).2) hcap
    have hpow : 2 ^ (padicValNat 2 n) ∣ n := by
      simpa only [Nat.factorization_def _ Nat.prime_two] using Nat.ordProj_dvd n 2
    have hn : 2 ^ (c * 3 ^ j) + 1 ∣ n := he ▸ hd.trans (Nat.div_dvd_of_dvd hpow)
    refine ⟨S, ?_, fun p hp h₂ hdiv => (hs p).mpr ⟨hp, h₂, hdiv.trans hn⟩⟩
    dsimp [K]
    omega
  have stable (c i) (h : ∀ j p : ℕ, p.Prime → p ≠ 2 →
      p ^ 2 ∣ 2 ^ (c * 3 ^ j) + 1 → p ^ 2 ∣ 2 ^ (c * 3 ^ i) + 1) :
      ∃ J : ℕ, ∀ a, G a → ordCompl[3] a = c → a.factorization 3 ≤ J := by
    obtain ⟨J, hJ⟩ := hstable c i h
    refine ⟨J, ?_⟩
    rintro _ ⟨n, S, rfl, hg⟩ hc
    exact hJ n S hg hc
  obtain ⟨A, hA⟩ := bounded_from_towers G K base support stable
  refine ⟨A, ?_⟩
  intro n hn ha hd hsq S hs hpos hcap hge h4 hoddpart hodd hthree hf hz hprod hgrow hsub
  exact hA _ ⟨n, S, rfl, hn, ha, hd, hsq, hs, hpos, hcap, hge, h4, hoddpart, hodd, hthree, hf, hz, hprod, hgrow, hsub⟩

/-- The two remaining estimates together are equivalent to the parent bound. -/
theorem exact_reduction : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3_H3_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · rintro ⟨A, hA⟩
    constructor
    · refine ⟨A, ?_⟩
      intro n S
      dsimp only
      rintro ⟨hn, ha, hd, hsq, hs, hpos, hcap, hge, h4, hoddpart, hodd, hthree, hf, hz, hprod, hgrow, hsub⟩
      have hb := hA n hn ha hd hsq S hs hpos hcap hge h4 hoddpart hodd hthree hf hz hprod hgrow hsub
      exact (Nat.div_le_self (padicValNat 2 n) _).trans hb
    · intro c i _
      refine ⟨A, ?_⟩
      intro n S
      dsimp only
      rintro ⟨hn, ha, hd, hsq, hs, hpos, hcap, hge, h4, hoddpart, hodd, hthree, hf, hz, hprod, hgrow, hsub⟩ _
      have hb := hA n hn ha hd hsq S hs hpos hcap hge h4 hoddpart hodd hthree hf hz hprod hgrow hsub
      exact (Nat.factorization_le_of_le_pow (p := 3) (b := padicValNat 2 n)
        (Nat.lt_pow_self (by decide : 1 < 3)).le).trans hb
  · rintro ⟨h₁, h₂⟩
    exact main h₁ h₂

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3_H3_R1_H2_R2
