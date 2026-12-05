import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R2
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Fixed-core factors and children outside the residue class 1 modulo 3 account for
only boundedly many roots. For the rest, the multiplier in a binary shift is 2.
The two remaining root classes modulo 8 have different restrictions on the seed exponent.

The quadratic-residue arguments follow the sibling reduction by @npnelson (#46665).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R2_H1_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 (demand_budget)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (odd_balance_eq sigma_power_two_times)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1 (unique_shift_parent)

private theorem seed_power {p a : ℕ} (h : p ∣ 2 ^ a + 1) : (2 : ZMod p) ^ a = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  linear_combination hz

private theorem seed_ne_seven {p a : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ a + 1) :
    p % 8 ≠ 7 := by
  intro h7
  let : Fact p.Prime := ⟨hp⟩
  have hs := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mpr (Or.inr h7)
  have h4 := ZMod.exists_sq_eq_neg_one_iff.mp (seed_power h ▸ hs.pow a)
  omega

private theorem seed_five_exponent {p a : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ a + 1)
    (h5 : p % 8 = 5) : a % 4 = 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have nz : (2 : ZMod p) ≠ 0 := by
    intro he
    have dv := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast he)
    have := Nat.le_of_dvd (by decide : 0 < 2) dv
    omega
  have ne : (1 : ZMod p) ≠ -1 := by
    intro he
    apply nz
    linear_combination he
  have seed := seed_power h
  have nqr : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [show p % 2 = 1 by omega, h5]
  have half : (2 : ZMod p) ^ (p / 2) = -1 := by
    have eh := legendreSym.eq_pow p (2 : ℤ)
    rw [nqr] at eh
    exact_mod_cast eh.symm
  have haEven : Even a := by
    by_contra no
    have ho := Nat.not_even_iff_odd.mp no
    have he : Even (p / 2) := Nat.even_iff.mpr (by omega)
    apply ne
    calc
      1 = ((2 : ZMod p) ^ a) ^ (p / 2) := by rw [seed, he.neg_one_pow]
      _ = ((2 : ZMod p) ^ (p / 2)) ^ a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = -1 := by rw [half, ho.neg_one_pow]
  have no4 : ¬ 4 ∣ a := by
    rintro ⟨k, hk⟩
    have ho : Odd (p / 4) := Nat.odd_iff.mpr (by omega)
    have hmul : a * (p / 4) = (p - 1) * k := by
      rw [hk, ← show 4 * (p / 4) = p - 1 by omega]
      ring
    apply ne
    calc
      1 = ((2 : ZMod p) ^ (p - 1)) ^ k := by rw [ZMod.pow_card_sub_one_eq_one nz, one_pow]
      _ = ((2 : ZMod p) ^ a) ^ (p / 4) := by rw [← pow_mul, ← pow_mul, hmul]
      _ = -1 := by rw [seed, ho.neg_one_pow]
  have := Nat.even_iff.mp haEven
  omega

private theorem binary_multiplier_two {p a r t : ℕ} (hp : p.Prime) (hseed : p ∣ 2 ^ a + 1)
    (hp3 : p % 3 = 1) (hr3 : r % 3 = 1) (ht3 : t % 3 = 1)
    (hord : ordCompl[2] (1 + p) = r * t) : 1 + p = 2 * (r * t) := by
  let v := (1 + p).factorization 2
  have hs : 2 ^ v * (r * t) = 1 + p := by
    simpa only [hord] using Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  have hv : Odd v := by
    by_contra h
    have he := Nat.not_odd_iff_even.mp h
    have hcast := congrArg (fun n : ℕ => (n : ZMod 3)) hs
    push_cast at hcast
    rw [(ZMod.natCast_eq_natCast_iff r 1 3).mpr hr3,
      (ZMod.natCast_eq_natCast_iff t 1 3).mpr ht3,
      (ZMod.natCast_eq_natCast_iff p 1 3).mpr hp3,
      show (2 : ZMod 3) = -1 by decide, he.neg_one_pow] at hcast
    exact (by decide : ¬ ((1 : ZMod 3) * (1 * 1) = 1 + 1)) hcast
  have hv1 : v = 1 := by
    by_contra h
    have h3 : 3 ≤ v := by obtain ⟨k, hk⟩ := hv; omega
    have h8 : 8 ∣ 1 + p := hs ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 h3) _
    exact seed_ne_seven hp hseed (by omega)
  simpa only [hv1, pow_one] using hs.symm

/-- Seed roots with children in the same residue class modulo 4. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 8 = 1 ∧
        ∃ r ∈ S, ∃ t ∈ S, 7 ≤ r ∧ r < t ∧ r % 3 = 1 ∧ t % 3 = 1 ∧
          1 + p = 2 * (r * t))).card ≤ K

/-- Seed roots with children in opposite residue classes modulo 4. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → a % 4 = 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 8 = 5 ∧
        ∃ r ∈ S, ∃ t ∈ S, 7 ≤ r ∧ r < t ∧ r % 3 = 1 ∧ t % 3 = 1 ∧
          1 + p = 2 * (r * t))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R2.H1 := by
  classical
  intro h1 h2 c hc hcPow
  obtain ⟨K1, hK1⟩ := h1 c hc hcPow
  obtain ⟨K2, hK2⟩ := h2 c hc hcPow
  let σ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  refine ⟨σ.primeFactors.card + (c.factorization 3 + 2) + K1 + K2, ?_⟩
  intro a S b u ha hcard hsub hp hbal
  have ha0 : 0 < a := by omega
  have hp2 : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hpS =>
    ⟨(hp p hpS).1, fun he => (hp p hpS).2
      (he ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha0.ne') c)⟩
  let target := S.filter (fun p => p % 3 = 1 ∧ p ∣ u ∧
    ∃ r ∈ S, ∃ t ∈ S, 7 ≤ r ∧ r < t ∧ ordCompl[2] (1 + p) = r * t)
  let badChildren := S.filter (fun r => r % 3 ≠ 1)
  let exceptions := target.filter (fun p => ∃ r ∈ badChildren, r ∣ 1 + p)
  have hOdd := odd_balance_eq ha0 hc hp2 hbal
  have hdvd : (∏ r ∈ S, ordCompl[2] (1 + r)) ∣ c * ∏ r ∈ S, r := by
    rw [← hOdd]
    exact dvd_mul_left _ _
  have hb := demand_budget hc.pos.ne' (fun r hr => (hp r hr).1)
    (fun r _ => (Nat.ordCompl_pos 2 (by omega : 1 + r ≠ 0)).ne') hdvd Nat.prime_three
  let demand := S.filter (fun r => 3 ∣ ordCompl[2] (1 + r))
  change demand.card ≤ _ at hb
  have hDemand : demand.card ≤ c.factorization 3 + 1 := by split_ifs at hb <;> omega
  have hBad : badChildren ⊆ insert 3 demand := by
    intro r hr
    obtain ⟨hrS, hm⟩ := Finset.mem_filter.mp hr
    by_cases he : r = 3
    · exact he ▸ Finset.mem_insert_self 3 demand
    have hn : r % 3 ≠ 0 := fun h => he
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp r hrS).1).mp
        (Nat.dvd_iff_mod_eq_zero.mpr h)).symm
    have hd : 3 ∣ 1 + r := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨hrS, Nat.dvd_ordCompl_of_dvd_not_dvd hd (by decide)⟩)
  have hExceptions : exceptions.card ≤ c.factorization 3 + 2 := by
    have hw : ∀ p ∈ exceptions, ∃ r ∈ badChildren, r ∣ 1 + p :=
      fun p hpE => (Finset.mem_filter.mp hpE).2
    choose child hchild hd using hw
    let pick (p : ↥exceptions) : ↥badChildren := ⟨child p p.2, hchild p p.2⟩
    have injective : Function.Injective pick := by
      intro p q he
      apply Subtype.ext
      have same : child p p.2 = child q q.2 := congrArg Subtype.val he
      exact unique_shift_parent ha0 hc hp hbal (Finset.mem_filter.mp (hchild p p.2)).1
        (Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).1
        (Finset.mem_filter.mp (Finset.mem_filter.mp q.2).1).1
        (hd p p.2) (same.symm ▸ hd q q.2)
    have hi : exceptions.card ≤ badChildren.card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick injective
    have hInsert := Finset.card_insert_le 3 demand
    have hSubset := Finset.card_le_card hBad
    omega
  let A := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 8 = 1 ∧
    ∃ r ∈ S, ∃ t ∈ S, 7 ≤ r ∧ r < t ∧ r % 3 = 1 ∧ t % 3 = 1 ∧ 1 + p = 2 * (r * t))
  let B := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 8 = 5 ∧
    ∃ r ∈ S, ∃ t ∈ S, 7 ≤ r ∧ r < t ∧ r % 3 = 1 ∧ t % 3 = 1 ∧ 1 + p = 2 * (r * t))
  have hA : A.card ≤ K1 := hK1 a S ha hcard hsub hp hbal
  have hB : B.card ≤ K2 := by
    by_cases ha4 : a % 4 = 2
    · exact hK2 a S ha ha4 hcard hsub hp hbal
    have hEmpty : B = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hpB
      obtain ⟨hpS, hd, h5, _⟩ := Finset.mem_filter.mp hpB
      exact ha4 (seed_five_exponent (hp p hpS).1 hd h5)
    simp [hEmpty]
  have hσ : σ ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have hCover : target ⊆ σ.primeFactors ∪ exceptions ∪ A ∪ B := by
    intro p hpt
    obtain ⟨hpS, hp3, hpu, r, hrS, t, htS, hr7, hrt, hord⟩ := Finset.mem_filter.mp hpt
    change p ∣ ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q) at hpu
    rw [sigma_power_two_times ha0 hc] at hpu
    rcases (hp p hpS).1.dvd_mul.mp hpu with hseed | hcore
    · by_cases he : p ∈ exceptions
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ he))
      have hr3 : r % 3 = 1 := by
        by_contra hn
        have hd : r ∣ 1 + p := (dvd_mul_right r t).trans (hord ▸ Nat.ordCompl_dvd (1 + p) 2)
        exact he (Finset.mem_filter.mpr ⟨hpt, r, Finset.mem_filter.mpr ⟨hrS, hn⟩, hd⟩)
      have ht3 : t % 3 = 1 := by
        by_contra hn
        have hd : t ∣ 1 + p := (dvd_mul_left t r).trans (hord ▸ Nat.ordCompl_dvd (1 + p) 2)
        exact he (Finset.mem_filter.mpr ⟨hpt, t, Finset.mem_filter.mpr ⟨htS, hn⟩, hd⟩)
      have htwo := binary_multiplier_two (hp p hpS).1 hseed hp3 hr3 ht3 hord
      have hrOdd := Nat.odd_iff.mp ((hp r hrS).1.odd_of_ne_two (hp2 r hrS).2)
      have htOdd := Nat.odd_iff.mp ((hp t htS).1.odd_of_ne_two (hp2 t htS).2)
      have hm : (r * t) % 2 = 1 := by rw [Nat.mul_mod, hrOdd, htOdd]
      have hcases : p % 8 = 1 ∨ p % 8 = 5 := by omega
      rcases hcases with h5 | h5
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hpS, hseed, h5, r, hrS, t, htS, hr7, hrt, hr3, ht3, htwo⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hpS, hseed, h5, r, hrS, t, htS, hr7, hrt, hr3, ht3, htwo⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨(hp p hpS).1, hcore, hσ⟩)))
  have hAll := Finset.card_le_card hCover
  have hUnion1 := Finset.card_union_le (σ.primeFactors ∪ exceptions ∪ A) B
  have hUnion2 := Finset.card_union_le (σ.primeFactors ∪ exceptions) A
  have hUnion3 := Finset.card_union_le σ.primeFactors exceptions
  change target.card ≤ _
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R2_H1_R1
