import OMAReductions.R_Erdos985_erdos_985_R3
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

-- Reduction Erdos985.erdos_985.R3.H1.R1 of Erdos985.erdos_985.R3.H1
-- Credit: @Narden91

/-!
# Exact Vinogradov–Bonferroni multiplicative character-sum reduction for `Erdos985.erdos_985.R3.H1`

Reduces `OMA.R_Erdos985_erdos_985_R3.H1` (the even-intersection deficit bound in the cyclic
subgroup prime primitive-root sieve for primes `p > 2791` with `∏_{r | p-1} (1 + 1/r) > 2`)
to two exact, mutually independent subgoals:
1. `H1`: finite verification of the even-intersection sieve deficit for `2791 < p ≤ 10 ^ 8`
   with at least three distinct prime factors of `p - 1`.
2. `H2`: exact normalized Vinogradov–Bonferroni multiplicative character-sum bound over
   non-principal characters of order dividing `rad(p - 1)` for `p > 10 ^ 8`.

In `main`, we unconditionally prove:
- `card_primeFactors_ge_three`: `2 < ∏_{r ∈ F} (1 + r⁻¹)` forces `3 ≤ F.card`.
- `exists_injective_char`: existence of an injective multiplicative character `χ : ZMod p →*₀ ℂ`
  of order `p - 1` via cyclic generation of `(ZMod p)ˣ` and `exp(2πi / (p - 1))`.
- `subgroup_char_identity`: exact cyclic Fourier orthogonality for each squarefree subgroup
  intersection `T ⊆ F` via `PrimeRootSieve.tests_as_one` and finite geometric sums.
- `vinogradov_bonferroni_even`: exact double-sum inversion and Euler-product resummation of the
  even-parity Bonferroni weights normalized by `∏_{r ∈ F} (1 - r⁻¹) > 0`, giving an exact
  equivalence `Parent ↔ H1 ∧ H2` with zero lossy inequalities.
-/

namespace OMA.R_Erdos985_erdos_985_R3_H1_R1

open Finset

private lemma card_primeFactors_ge_three (p : ℕ) (hp : p.Prime) (hp2 : 2791 < p)
    (hprod : 2 < ∏ r ∈ (p - 1).primeFactors, (1 + (r : ℚ)⁻¹)) :
    3 ≤ (p - 1).primeFactors.card := by
  let F := (p - 1).primeFactors
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have h2dvd : 2 ∣ p - 1 := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  have h2F : 2 ∈ F := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, by omega⟩
  by_contra hlt
  push Not at hlt
  have hFlt : F.card < 3 := hlt
  have hsplit : ∏ r ∈ F, (1 + (r : ℚ)⁻¹) =
      (1 + (2 : ℚ)⁻¹) * ∏ r ∈ F.erase 2, (1 + (r : ℚ)⁻¹) :=
    (Finset.mul_prod_erase F (fun r => 1 + (r : ℚ)⁻¹) h2F).symm
  have hcard_erase : (F.erase 2).card ≤ 1 := by
    have := Finset.card_erase_of_mem h2F
    omega
  have hle : ∏ r ∈ F, (1 + (r : ℚ)⁻¹) ≤ 2 := by
    rw [hsplit]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_erase with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty]
      norm_num
    · obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp h1
      have hq_mem : q ∈ F.erase 2 := by rw [hq_eq]; exact Finset.mem_singleton_self q
      have hq_ne2 : q ≠ 2 := (Finset.mem_erase.mp hq_mem).1
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq_mem).2
      have hq_ge3 : (3 : ℚ) ≤ q := by
        have : 3 ≤ q := by have := hq_prime.two_le; omega
        exact_mod_cast this
      have hq_inv : (q : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ :=
        inv_anti₀ (by norm_num) hq_ge3
      rw [hq_eq, Finset.prod_singleton]
      linarith
  linarith

private lemma exists_injective_char (p : ℕ) (hp : p.Prime) :
    ∃ χ : ZMod p →*₀ ℂ, Function.Injective χ := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let n : ℕ := p - 1
  have hn_pos : 0 < n := Nat.sub_pos_of_lt hp.one_lt
  have hcard : Fintype.card (ZMod p)ˣ = n := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = n := by
    rw [← hcard, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hnC_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hζ_zpow_one : ∀ k : ℤ, ζ ^ k = 1 ↔ (n : ℤ) ∣ k := by
    intro k
    have hpow : ζ ^ k = Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ))) :=
      (Complex.exp_int_mul _ k).symm
    rw [hpow, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨m, hm⟩
      have h1 : ((k : ℂ) / (n : ℂ)) * (2 * Real.pi * Complex.I) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        simpa [mul_div_assoc, div_mul_eq_mul_div] using hm
      have h2 : (k : ℂ) / (n : ℂ) = (m : ℂ) := mul_right_cancel₀ h2pi_ne h1
      have h3 : (k : ℂ) = (m : ℂ) * (n : ℂ) := (div_eq_iff hnC_ne).mp h2
      have h4 : k = (n : ℤ) * m := by
        have h3' : ((k : ℤ) : ℂ) = (((n : ℤ) * m : ℤ) : ℂ) := by
          push_cast
          linear_combination h3
        exact Int.cast_injective h3'
      exact ⟨m, h4⟩
    · rintro ⟨m, rfl⟩
      refine ⟨m, ?_⟩
      push_cast
      field_simp [hnC_ne]
  have h_eq_iff : ∀ a b : ℤ, g ^ a = g ^ b ↔ ζ ^ a = ζ ^ b := by
    intro a b
    have h1 : g ^ a = g ^ b ↔ g ^ (a - b) = 1 := by
      rw [zpow_sub, mul_inv_eq_one]
    have h2 : ζ ^ a = ζ ^ b ↔ ζ ^ (a - b) = 1 := by
      rw [zpow_sub₀ hζ_ne, div_eq_one_iff_eq (zpow_ne_zero _ hζ_ne)]
    rw [h1, h2, ← orderOf_dvd_iff_zpow_eq_one, hord, hζ_zpow_one]
  let ind : ∀ x : ZMod p, x ≠ 0 → ℤ := fun x hx =>
    Classical.choose (Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 x hx)))
  have hind : ∀ (x : ZMod p) (hx : x ≠ 0), g ^ (ind x hx) = Units.mk0 x hx := fun x hx =>
    Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 x hx)))
  let χ : ZMod p →*₀ ℂ :=
    { toFun := fun x => if hx : x = 0 then 0 else ζ ^ (ind x hx)
      map_zero' := by simp
      map_one' := by
        have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
        rw [dif_neg h10]
        have hg1 : g ^ (ind 1 h10) = g ^ (0 : ℤ) := by
          rw [hind 1 h10, zpow_zero]
          ext
          rfl
        simpa [zpow_zero] using (h_eq_iff _ _).mp hg1
      map_mul' := fun x y => by
        by_cases hx : x = 0
        · simp [hx]
        · by_cases hy : y = 0
          · simp [hy]
          · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
            rw [dif_neg hxy, dif_neg hx, dif_neg hy, ← zpow_add₀ hζ_ne]
            apply (h_eq_iff _ _).mp
            rw [zpow_add, hind x hx, hind y hy, hind (x * y) hxy]
            ext
            rfl }
  refine ⟨χ, ?_⟩
  intro x y hxy
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · rw [hx, hy]
    · exfalso
      have : (0 : ℂ) = ζ ^ (ind y hy) := by
        simpa [χ, hx, hy] using hxy
      exact zpow_ne_zero _ hζ_ne this.symm
  · by_cases hy : y = 0
    · exfalso
      have : ζ ^ (ind x hx) = 0 := by
        simpa [χ, hx, hy] using hxy
      exact zpow_ne_zero _ hζ_ne this
    · have hζeq : ζ ^ (ind x hx) = ζ ^ (ind y hy) := by
        simpa [χ, hx, hy] using hxy
      have hgeq : g ^ (ind x hx) = g ^ (ind y hy) := (h_eq_iff _ _).mpr hζeq
      rw [hind x hx, hind y hy] at hgeq
      exact congrArg Units.val hgeq

private lemma subgroup_char_identity (p : ℕ) (hp : p.Prime)
    (χ : ZMod p →*₀ ℂ) (hχ : Function.Injective χ)
    (T : Finset ℕ) (hT : T ⊆ (p - 1).primeFactors)
    (q : ℕ) (hq : q ∈ (Finset.range p).filter Nat.Prime) :
    let d := ∏ r ∈ T, r
    (if ∀ r ∈ T, (q : ZMod p) ^ ((p - 1) / r) = 1 then (1 : ℂ) else 0) - (d : ℂ)⁻¹ =
      (d : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 d, χ (q : ZMod p) ^ (k * ((p - 1) / d)) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  intro d
  have hn_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hd_dvd : d ∣ p - 1 :=
    (Finset.prod_dvd_prod_of_subset T (p - 1).primeFactors id hT).trans
      (Nat.prod_primeFactors_dvd (p - 1))
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn_pos
  have hdC_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hqLt : q < p := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
  have hqP : q.Prime := (Finset.mem_filter.mp hq).2
  have hq0 : (q : ZMod p) ≠ 0 := PrimeRootSieve.nz_cast hqP hqLt
  let u : (ZMod p)ˣ := Units.mk0 (q : ZMod p) hq0
  have htest_iff : (∀ r ∈ T, (q : ZMod p) ^ ((p - 1) / r) = 1) ↔
      (q : ZMod p) ^ ((p - 1) / d) = 1 := by
    have h1 := PrimeRootSieve.tests_as_one T (by rwa [hcard]) u
    rw [hcard] at h1
    have hL : (∀ r ∈ T, u ^ ((p - 1) / r) = 1) ↔
        (∀ r ∈ T, (q : ZMod p) ^ ((p - 1) / r) = 1) := by
      refine forall₂_congr fun r _ => ?_
      rw [Units.ext_iff]
      simp [u]
    have hR : u ^ ((p - 1) / d) = 1 ↔ (q : ZMod p) ^ ((p - 1) / d) = 1 := by
      rw [Units.ext_iff]
      simp [u]
    exact hL.symm.trans (h1.trans hR)
  let z : ℂ := χ (q : ZMod p) ^ ((p - 1) / d)
  have hz_pow : z ^ d = 1 := by
    dsimp only [z]
    rw [← pow_mul, Nat.div_mul_cancel hd_dvd, ← map_pow, ZMod.pow_card_sub_one_eq_one hq0, map_one]
  have hz_eq_one : z = 1 ↔ (q : ZMod p) ^ ((p - 1) / d) = 1 := by
    dsimp only [z]
    rw [← map_pow, ← map_one χ]
    exact hχ.eq_iff
  have hsum : ∑ k ∈ Finset.range d, z ^ k = if z = 1 then (d : ℂ) else 0 := by
    by_cases hz : z = 1
    · simp [hz]
    · rw [if_neg hz, geom_sum_eq hz, hz_pow, sub_self, zero_div]
  have hsplit : ∑ k ∈ Finset.range d, z ^ k =
      1 + ∑ k ∈ Finset.Ico 1 d, χ (q : ZMod p) ^ (k * ((p - 1) / d)) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hd_pos, pow_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [z]
    rw [← pow_mul, mul_comm]
  have hiff : (∀ r ∈ T, (q : ZMod p) ^ ((p - 1) / r) = 1) ↔ z = 1 :=
    htest_iff.trans hz_eq_one.symm
  by_cases hcond : ∀ r ∈ T, (q : ZMod p) ^ ((p - 1) / r) = 1
  · have hz1 : z = 1 := hiff.mp hcond
    rw [if_pos hcond]
    have hval : 1 + ∑ k ∈ Finset.Ico 1 d, χ (q : ZMod p) ^ (k * ((p - 1) / d)) = (d : ℂ) := by
      rw [← hsplit, hsum, if_pos hz1]
    have hval' : ∑ k ∈ Finset.Ico 1 d, χ (q : ZMod p) ^ (k * ((p - 1) / d)) = (d : ℂ) - 1 := by
      linear_combination hval
    rw [hval']
    field_simp [hdC_ne]
  · have hz1 : z ≠ 1 := fun h => hcond (hiff.mpr h)
    rw [if_neg hcond]
    have hval : 1 + ∑ k ∈ Finset.Ico 1 d, χ (q : ZMod p) ^ (k * ((p - 1) / d)) = 0 := by
      rw [← hsplit, hsum, if_neg hz1]
    have hval' : ∑ k ∈ Finset.Ico 1 d, χ (q : ZMod p) ^ (k * ((p - 1) / d)) = -1 := by
      linear_combination hval
    rw [hval']
    ring

private lemma subset_char_sum_eq (p : ℕ) (hp : p.Prime)
    (χ : ZMod p →*₀ ℂ) (hχ : Function.Injective χ)
    (T : Finset ℕ) (hT : T ⊆ (p - 1).primeFactors) :
    let P := (Finset.range p).filter Nat.Prime
    let F := (p - 1).primeFactors
    let rad := ∏ r ∈ F, r
    let d := ∏ r ∈ T, r
    let C : ℚ := ((P.filter fun (q : ℕ) => ∀ r ∈ T, (q : ZMod p) ^ ((p - 1) / r) = 1).card : ℚ)
    let E : ℚ := (P.card : ℚ) * ∏ r ∈ T, (r : ℚ)⁻¹
    ((C - E : ℚ) : ℂ) =
      (d : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 rad,
        if F.filter (fun r => ¬ r ∣ j) ⊆ T then
          ∑ q ∈ P, χ (q : ZMod p) ^ (j * ((p - 1) / rad))
        else 0 := by
  classical
  intro P F rad d C E
  have hn_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hrad_dvd : rad ∣ p - 1 := Nat.prod_primeFactors_dvd (p - 1)
  have hrad_pos : 0 < rad := Nat.pos_of_dvd_of_pos hrad_dvd hn_pos
  have hd_rad : d ∣ rad := Finset.prod_dvd_prod_of_subset T F id hT
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_rad hrad_pos
  have hu_eq : rad / d = ∏ r ∈ F \ T, r := by
    have hmul : (∏ r ∈ F \ T, r) * d = rad := Finset.prod_sdiff hT
    exact Nat.div_eq_of_eq_mul_left hd_pos hmul.symm
  have hu_pos : 0 < rad / d := Nat.div_pos (Nat.le_of_dvd hrad_pos hd_rad) hd_pos
  have hexp : (rad / d) * ((p - 1) / rad) = (p - 1) / d := by
    have h1 : d * ((rad / d) * ((p - 1) / rad)) = p - 1 := by
      rw [← mul_assoc, Nat.mul_div_cancel' hd_rad, Nat.mul_div_cancel' hrad_dvd]
    exact Nat.eq_div_of_mul_eq_right hd_pos.ne' h1
  have hC : (C : ℂ) =
      ∑ q ∈ P, (if ∀ r ∈ T, (q : ZMod p) ^ ((p - 1) / r) = 1 then (1 : ℂ) else 0) := by
    dsimp only [C]
    rw [Finset.sum_boole]
    push_cast
    rfl
  have hE : (E : ℂ) = ∑ _q ∈ P, (d : ℂ)⁻¹ := by
    dsimp only [E, d]
    rw [Finset.sum_const, nsmul_eq_mul]
    push_cast
    rw [Finset.prod_inv_distrib]
  have hstep1 : ((C - E : ℚ) : ℂ) =
      (d : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 d, ∑ q ∈ P, χ (q : ZMod p) ^ (k * ((p - 1) / d)) := by
    rw [Rat.cast_sub, hC, hE, ← Finset.sum_sub_distrib]
    calc
      ∑ q ∈ P, ((if ∀ r ∈ T, (q : ZMod p) ^ ((p - 1) / r) = 1 then (1 : ℂ) else 0) - (d : ℂ)⁻¹)
          = ∑ q ∈ P, ((d : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 d, χ (q : ZMod p) ^ (k * ((p - 1) / d))) := by
        apply Finset.sum_congr rfl
        intro q hq
        exact subgroup_char_identity p hp χ hχ T hT q hq
      _ = (d : ℂ)⁻¹ * ∑ q ∈ P, ∑ k ∈ Finset.Ico 1 d, χ (q : ZMod p) ^ (k * ((p - 1) / d)) := by
        rw [Finset.mul_sum]
      _ = (d : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 d, ∑ q ∈ P, χ (q : ZMod p) ^ (k * ((p - 1) / d)) := by
        rw [Finset.sum_comm]
  rw [hstep1, ← Finset.sum_filter]
  congr 1
  refine Finset.sum_nbij (fun k => k * (rad / d)) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk1, hkd⟩ := Finset.mem_Ico.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Nat.mul_pos (by omega) hu_pos
    · calc
        k * (rad / d) < d * (rad / d) := Nat.mul_lt_mul_of_pos_right hkd hu_pos
        _ = rad := Nat.mul_div_cancel' hd_rad
    · intro r hr
      obtain ⟨hrF, hrndvd⟩ := Finset.mem_filter.mp hr
      by_contra hrT
      have hrFT : r ∈ F \ T := Finset.mem_sdiff.mpr ⟨hrF, hrT⟩
      have hrdvd_u : r ∣ rad / d := by
        rw [hu_eq]
        exact Finset.dvd_prod_of_mem id hrFT
      exact hrndvd (dvd_mul_of_dvd_right hrdvd_u k)
  · intro k₁ _ k₂ _ heq
    exact Nat.eq_of_mul_eq_mul_right hu_pos heq
  · intro j hj
    obtain ⟨hjIco, hjS⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj1, hjrad⟩ := Finset.mem_Ico.mp hjIco
    have hj_ne0 : j ≠ 0 := by omega
    have hFT_sub : F \ T ⊆ j.primeFactors := by
      intro r hr
      obtain ⟨hrF, hrT⟩ := Finset.mem_sdiff.mp hr
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrF
      have hrdvd : r ∣ j := by
        by_contra hrndvd
        exact hrT (hjS (Finset.mem_filter.mpr ⟨hrF, hrndvd⟩))
      exact Nat.mem_primeFactors.mpr ⟨hrp, hrdvd, hj_ne0⟩
    have hu_dvd_j : rad / d ∣ j := by
      rw [hu_eq]
      exact (Finset.prod_dvd_prod_of_subset (F \ T) j.primeFactors id hFT_sub).trans
        (Nat.prod_primeFactors_dvd j)
    refine ⟨j / (rad / d), Finset.mem_Ico.mpr ⟨?_, ?_⟩, Nat.div_mul_cancel hu_dvd_j⟩
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) hu_dvd_j) hu_pos
    · have hmul : (j / (rad / d)) * (rad / d) < d * (rad / d) := by
        rw [Nat.div_mul_cancel hu_dvd_j, Nat.mul_div_cancel' hd_rad]
        exact hjrad
      exact Nat.lt_of_mul_lt_mul_right hmul
  · intro k _
    apply Finset.sum_congr rfl
    intro q _
    rw [← hexp, mul_assoc]

private lemma weight_even_eq (F S : Finset ℕ) (hS : S ⊆ F) (hFp : ∀ r ∈ F, r.Prime) :
    (∑ T ∈ (F.powerset.filter (fun T => Even T.card)).filter (fun T => S ⊆ T),
      ((∏ r ∈ T, r : ℕ) : ℝ)⁻¹) =
      (∏ r ∈ F, (1 - (r : ℝ)⁻¹)) *
        ((∏ r ∈ F \ S, ((r : ℝ) + 1) / ((r : ℝ) - 1) + (-1 : ℝ) ^ S.card) /
          (2 * ∏ r ∈ S, ((r : ℝ) - 1))) := by
  classical
  have h1 : ∑ T ∈ (F.powerset.filter (fun T => Even T.card)).filter (fun T => S ⊆ T),
      ((∏ r ∈ T, r : ℕ) : ℝ)⁻¹ =
      ∑ T ∈ F.powerset.filter (fun T => S ⊆ T),
        if Even T.card then ((∏ r ∈ T, r : ℕ) : ℝ)⁻¹ else 0 := by
    rw [Finset.filter_comm, Finset.sum_filter]
  have h2 : ∑ T ∈ F.powerset.filter (fun T => S ⊆ T),
      (if Even T.card then ((∏ r ∈ T, r : ℕ) : ℝ)⁻¹ else 0) =
      ∑ U ∈ (F \ S).powerset,
        if Even (S ∪ U).card then ((∏ r ∈ S ∪ U, r : ℕ) : ℝ)⁻¹ else 0 := by
    symm
    refine Finset.sum_nbij (fun U => S ∪ U) ?_ ?_ ?_ ?_
    · intro U hU
      have hUsub : U ⊆ F \ S := Finset.mem_powerset.mp hU
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_left⟩
      exact Finset.union_subset hS (hUsub.trans Finset.sdiff_subset)
    · intro U₁ hU₁ U₂ hU₂ heq
      have hd1 : Disjoint S U₁ := disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hU₁)
      have hd2 : Disjoint S U₂ := disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hU₂)
      have h' := congrArg (fun X => X \ S) heq
      simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using h'
    · intro T hT
      obtain ⟨hTF, hST⟩ := Finset.mem_filter.mp hT
      refine ⟨T \ S, Finset.mem_powerset.mpr ?_, Finset.union_sdiff_of_subset hST⟩
      exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hTF) (Finset.Subset.refl S)
    · intro _ _
      rfl
  have h3 : ∑ U ∈ (F \ S).powerset,
      (if Even (S ∪ U).card then ((∏ r ∈ S ∪ U, r : ℕ) : ℝ)⁻¹ else 0) =
      ((∏ r ∈ S, (r : ℝ)⁻¹) / 2) *
        ((∏ r ∈ F \ S, (1 + (r : ℝ)⁻¹)) +
          (-1 : ℝ) ^ S.card * (∏ r ∈ F \ S, (1 - (r : ℝ)⁻¹))) := by
    have hterm : ∀ U ∈ (F \ S).powerset,
        (if Even (S ∪ U).card then ((∏ r ∈ S ∪ U, r : ℕ) : ℝ)⁻¹ else 0) =
        ((∏ r ∈ S, (r : ℝ)⁻¹) / 2) *
          ((∏ r ∈ U, (r : ℝ)⁻¹) + (-1 : ℝ) ^ S.card * (∏ r ∈ U, -(r : ℝ)⁻¹)) := by
      intro U hU
      have hdisj : Disjoint S U := disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hU)
      have hcardU : (S ∪ U).card = S.card + U.card := Finset.card_union_of_disjoint hdisj
      have hprodU : ((∏ r ∈ S ∪ U, r : ℕ) : ℝ)⁻¹ =
          (∏ r ∈ S, (r : ℝ)⁻¹) * (∏ r ∈ U, (r : ℝ)⁻¹) := by
        rw [Finset.prod_union hdisj, Nat.cast_mul, mul_inv, Nat.cast_prod, Nat.cast_prod,
          Finset.prod_inv_distrib, Finset.prod_inv_distrib]
      have hnegU : ∏ r ∈ U, -(r : ℝ)⁻¹ = (-1 : ℝ) ^ U.card * ∏ r ∈ U, (r : ℝ)⁻¹ := by
        rw [Finset.prod_neg]
      rw [hcardU, hprodU, hnegU]
      by_cases hev : Even (S.card + U.card)
      · rw [if_pos hev]
        have hsign : (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ U.card = 1 := by
          rw [← pow_add]; exact hev.neg_one_pow
        linear_combination -(((∏ r ∈ S, (r : ℝ)⁻¹) * (∏ r ∈ U, (r : ℝ)⁻¹)) / 2) * hsign
      · rw [if_neg hev]
        have hsign : (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ U.card = -1 := by
          rw [← pow_add]; exact (Nat.not_even_iff_odd.mp hev).neg_one_pow
        linear_combination -(((∏ r ∈ S, (r : ℝ)⁻¹) * (∏ r ∈ U, (r : ℝ)⁻¹)) / 2) * hsign
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.prod_one_add, ← Finset.prod_one_add]
    simp_rw [sub_eq_add_neg]
  rw [h1, h2, h3]
  have hF_split : ∏ r ∈ F, (1 - (r : ℝ)⁻¹) =
      (∏ r ∈ F \ S, (1 - (r : ℝ)⁻¹)) * (∏ r ∈ S, (1 - (r : ℝ)⁻¹)) :=
    (Finset.prod_sdiff hS).symm
  have hr_ne0 : ∀ r ∈ F, (r : ℝ) ≠ 0 := fun r hr => by
    have := (hFp r hr).pos
    positivity
  have hr_sub1_ne0 : ∀ r ∈ F, (r : ℝ) - 1 ≠ 0 := fun r hr => by
    have h2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hFp r hr).two_le
    linarith
  have hS_prod : (∏ r ∈ S, (r : ℝ)⁻¹) * (∏ r ∈ S, ((r : ℝ) - 1)) =
      ∏ r ∈ S, (1 - (r : ℝ)⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro r hr
    have h0 := hr_ne0 r (hS hr)
    field_simp [h0]
  have hFS_prod : (∏ r ∈ F \ S, (1 - (r : ℝ)⁻¹)) *
      (∏ r ∈ F \ S, ((r : ℝ) + 1) / ((r : ℝ) - 1)) =
      ∏ r ∈ F \ S, (1 + (r : ℝ)⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro r hr
    have hrF : r ∈ F := (Finset.mem_sdiff.mp hr).1
    have h0 := hr_ne0 r hrF
    have h1' := hr_sub1_ne0 r hrF
    field_simp [h0, h1']
  have hS_den_ne : (∏ r ∈ S, ((r : ℝ) - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr => hr_sub1_ne0 r (hS hr)
  have hden : 2 * ∏ r ∈ S, ((r : ℝ) - 1) ≠ 0 := mul_ne_zero two_ne_zero hS_den_ne
  rw [hF_split, mul_div_assoc', eq_div_iff hden]
  calc
    (∏ r ∈ S, (r : ℝ)⁻¹) / 2 *
        (∏ r ∈ F \ S, (1 + (r : ℝ)⁻¹) + (-1 : ℝ) ^ S.card * ∏ r ∈ F \ S, (1 - (r : ℝ)⁻¹)) *
        (2 * ∏ r ∈ S, ((r : ℝ) - 1))
      = ((∏ r ∈ S, (r : ℝ)⁻¹) * ∏ r ∈ S, ((r : ℝ) - 1)) *
          (∏ r ∈ F \ S, (1 + (r : ℝ)⁻¹) + (-1 : ℝ) ^ S.card * ∏ r ∈ F \ S, (1 - (r : ℝ)⁻¹)) := by
        ring
    _ = (∏ r ∈ S, (1 - (r : ℝ)⁻¹)) *
          ((∏ r ∈ F \ S, (1 - (r : ℝ)⁻¹)) * ∏ r ∈ F \ S, ((r : ℝ) + 1) / ((r : ℝ) - 1) +
            (-1 : ℝ) ^ S.card * ∏ r ∈ F \ S, (1 - (r : ℝ)⁻¹)) := by
        rw [hS_prod, ← hFS_prod]
    _ = (∏ r ∈ F \ S, (1 - (r : ℝ)⁻¹)) * (∏ r ∈ S, (1 - (r : ℝ)⁻¹)) *
          (∏ r ∈ F \ S, ((r : ℝ) + 1) / ((r : ℝ) - 1) + (-1 : ℝ) ^ S.card) := by
        ring

private lemma vinogradov_bonferroni_even (p : ℕ) (hp : p.Prime)
    (χ : ZMod p →*₀ ℂ) (hχ : Function.Injective χ) :
    let P := (Finset.range p).filter Nat.Prime
    let F := (p - 1).primeFactors
    let rad := ∏ r ∈ F, r
    let C := fun T : Finset ℕ =>
      ((P.filter fun (q : ℕ) => ∀ r ∈ T, (q : ZMod p) ^ ((p - 1) / r) = 1).card : ℚ)
    let E := fun T : Finset ℕ => (P.card : ℚ) * ∏ r ∈ T, (r : ℚ)⁻¹
    (((∑ T ∈ F.powerset.filter (fun T => Even T.card), (E T - C T)) : ℚ) : ℝ) =
      (∏ r ∈ F, (1 - (r : ℝ)⁻¹)) *
        (- ∑ j ∈ Finset.Ico 1 rad,
          let S := F.filter (fun r => ¬ r ∣ j)
          ((∏ r ∈ F \ S, ((r : ℝ) + 1) / ((r : ℝ) - 1) + (-1 : ℝ) ^ S.card) /
            (2 * ∏ r ∈ S, ((r : ℝ) - 1))) *
            (∑ q ∈ P, χ (q : ZMod p) ^ (j * ((p - 1) / rad))).re) := by
  classical
  intro P F rad C E
  let ev := F.powerset.filter (fun T => Even T.card)
  let A : ℕ → ℂ := fun j => ∑ q ∈ P, χ (q : ZMod p) ^ (j * ((p - 1) / rad))
  have hC_sum : (((∑ T ∈ ev, (C T - E T)) : ℚ) : ℂ) =
      ∑ j ∈ Finset.Ico 1 rad,
        ((∑ T ∈ ev.filter (fun T => F.filter (fun r => ¬ r ∣ j) ⊆ T),
          ((∏ r ∈ T, r : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * A j := by
    rw [Rat.cast_sum]
    calc
      ∑ T ∈ ev, ((C T - E T : ℚ) : ℂ)
          = ∑ T ∈ ev, ((∏ r ∈ T, r : ℕ) : ℂ)⁻¹ *
              ∑ j ∈ Finset.Ico 1 rad,
                if F.filter (fun r => ¬ r ∣ j) ⊆ T then A j else 0 := by
        apply Finset.sum_congr rfl
        intro T hT
        have hTF : T ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        exact subset_char_sum_eq p hp χ hχ T hTF
      _ = ∑ T ∈ ev, ∑ j ∈ Finset.Ico 1 rad,
            if F.filter (fun r => ¬ r ∣ j) ⊆ T then ((∏ r ∈ T, r : ℕ) : ℂ)⁻¹ * A j else 0 := by
        apply Finset.sum_congr rfl
        intro T _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> simp
      _ = ∑ j ∈ Finset.Ico 1 rad, ∑ T ∈ ev,
            if F.filter (fun r => ¬ r ∣ j) ⊆ T then ((∏ r ∈ T, r : ℕ) : ℂ)⁻¹ * A j else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ j ∈ Finset.Ico 1 rad,
            ((∑ T ∈ ev.filter (fun T => F.filter (fun r => ¬ r ∣ j) ⊆ T),
              ((∏ r ∈ T, r : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * A j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_filter, ← Finset.sum_mul]
        congr 1
        push_cast
        rfl
  have hre := congrArg Complex.re hC_sum
  have hre_lhs : ((((∑ T ∈ ev, (C T - E T)) : ℚ) : ℂ)).re =
      (((∑ T ∈ ev, (C T - E T)) : ℚ) : ℝ) := by
    rw [← Complex.ofReal_ratCast, Complex.ofReal_re]
  rw [hre_lhs, Complex.re_sum] at hre
  have hEC : (((∑ T ∈ ev, (E T - C T)) : ℚ) : ℝ) = -(((∑ T ∈ ev, (C T - E T)) : ℚ) : ℝ) := by
    have : (∑ T ∈ ev, (E T - C T)) = -(∑ T ∈ ev, (C T - E T)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro T _
      ring
    rw [this, Rat.cast_neg]
  rw [hEC, hre, ← neg_mul_eq_mul_neg, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.re_ofReal_mul]
  have hFp : ∀ r ∈ F, r.Prime := fun r hr => Nat.prime_of_mem_primeFactors hr
  have hSw := weight_even_eq F (F.filter (fun r => ¬ r ∣ j)) (Finset.filter_subset _ F) hFp
  rw [hSw, mul_assoc]

/-- Finite check of the even-intersection sieve deficit for primes `2791 < p ≤ 10 ^ 8` with at least three distinct prime factors of `p - 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2791 < p → p ≤ 10 ^ 8 →
    3 ≤ (p - 1).primeFactors.card →
    2 < (∏ r ∈ (p - 1).primeFactors, (1 + (r : ℚ)⁻¹)) →
    let P := (Finset.range p).filter Nat.Prime
    let F := (p - 1).primeFactors
    let C := fun T : Finset ℕ =>
      ((P.filter fun (q : ℕ) => ∀ r ∈ T, (q : ZMod p) ^ ((p - 1) / r) = 1).card : ℚ)
    let E := fun T : Finset ℕ => (P.card : ℚ) * ∏ r ∈ T, (r : ℚ)⁻¹
    let M := (P.card : ℚ) * ∏ r ∈ F, (1 - (r : ℚ)⁻¹)
    (∑ T ∈ F.powerset.filter (fun T => Even T.card), (E T - C T)) ≤ M / 2

/-- Exact normalized Vinogradov–Bonferroni multiplicative character-sum bound for the even-intersection sieve deficit for primes `p > 10 ^ 8`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 10 ^ 8 < p →
    3 ≤ (p - 1).primeFactors.card →
    2 < (∏ r ∈ (p - 1).primeFactors, (1 + (r : ℚ)⁻¹)) →
    ∀ χ : ZMod p →*₀ ℂ, Function.Injective χ →
      let P := (Finset.range p).filter Nat.Prime
      let F := (p - 1).primeFactors
      let rad := ∏ r ∈ F, r
      (- ∑ j ∈ Finset.Ico 1 rad,
        let S := F.filter (fun r => ¬ r ∣ j)
        ((∏ r ∈ F \ S, ((r : ℝ) + 1) / ((r : ℝ) - 1) + (-1 : ℝ) ^ S.card) /
          (2 * ∏ r ∈ S, ((r : ℝ) - 1))) *
          (∑ q ∈ P, χ (q : ZMod p) ^ (j * ((p - 1) / rad))).re) ≤ (P.card : ℝ) / 2

theorem main : H1 → H2 → OMA.R_Erdos985_erdos_985_R3.H1 := by
  intro hsmall hlarge p hp hp2791 hprod
  have hcard3 : 3 ≤ (p - 1).primeFactors.card :=
    card_primeFactors_ge_three p hp hp2791 hprod
  by_cases hle : p ≤ 10 ^ 8
  · exact hsmall p hp hp2791 hle hcard3 hprod
  · have hgt : 10 ^ 8 < p := by omega
    obtain ⟨χ, hχ⟩ := exists_injective_char p hp
    have hbound := hlarge p hp hgt hcard3 hprod χ hχ
    have hid := vinogradov_bonferroni_even p hp χ hχ
    have hpos : 0 ≤ ∏ r ∈ (p - 1).primeFactors, (1 - (r : ℝ)⁻¹) := by
      apply Finset.prod_nonneg
      intro r hr
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hr).two_le
      have hinv : (r : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hr2
      linarith
    have hR : (((∑ T ∈ (p - 1).primeFactors.powerset.filter (fun T => Even T.card),
        ((((Finset.range p).filter Nat.Prime).card : ℚ) * (∏ r ∈ T, (r : ℚ)⁻¹) -
          ((((Finset.range p).filter Nat.Prime).filter fun (q : ℕ) =>
            ∀ r ∈ T, (q : ZMod p) ^ ((p - 1) / r) = 1).card : ℚ))) : ℚ) : ℝ) ≤
        (((((Finset.range p).filter Nat.Prime).card : ℚ) *
          (∏ r ∈ (p - 1).primeFactors, (1 - (r : ℚ)⁻¹)) / 2 : ℚ) : ℝ) := by
      rw [hid]
      have hmul := mul_le_mul_of_nonneg_left hbound hpos
      have hrhs : (∏ r ∈ (p - 1).primeFactors, (1 - (r : ℝ)⁻¹)) *
          ((((Finset.range p).filter Nat.Prime).card : ℝ) / 2) =
          (((((Finset.range p).filter Nat.Prime).card : ℚ) *
            (∏ r ∈ (p - 1).primeFactors, (1 - (r : ℚ)⁻¹)) / 2 : ℚ) : ℝ) := by
        push_cast
        ring
      linarith
    exact_mod_cast hR

end OMA.R_Erdos985_erdos_985_R3_H1_R1
