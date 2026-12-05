import OMAStatements.S_oeis_a400277
import Mathlib

open Polynomial Filter Set
open scoped Polynomial.Bivariate NumberField nonZeroDivisors Topology

namespace OMA_A400277

/-! ### Section 1: Conjunct 3 (Semiprimes via Vieta Jumping) -/

private lemma vieta_jump : ∀ s a b k : ℕ,
    a + b ≤ s → a ≤ b → 1 ≤ k →
    a ^ 2 + b ^ 2 = k * a * b + k + 6 →
    (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) ∨ 3 ≤ Nat.gcd a b := by
  intro s
  induction s with
  | zero =>
    intro a b k hs _ hk h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    omega
  | succ s ih =>
    intro a b k hs hab hk h
    by_cases ha0 : a = 0
    · subst ha0
      right; right
      rw [Nat.gcd_zero_left]
      have hb2 : 7 ≤ b ^ 2 := by nlinarith
      nlinarith
    · by_cases ha1 : a = 1
      · subst ha1
        left
        have h1 : (b + 1) * (b - 1) = k * (b + 1) + 4 := by
          have hb1 : 1 ≤ b := hab
          zify [hb1] at h ⊢
          nlinarith
        have hdvd : b + 1 ∣ 4 := by
          have : b + 1 ∣ (b + 1) * (b - 1) := dvd_mul_right _ _
          rw [h1] at this
          have h2 : b + 1 ∣ k * (b + 1) := dvd_mul_left _ _
          exact (Nat.dvd_add_right h2).mp this
        have hle : b + 1 ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
        have hb3 : b = 3 := by
          have hble : b ≤ 3 := by omega
          interval_cases b
          · omega
          · norm_num at hdvd
          · rfl
        exact ⟨rfl, hb3⟩
      · by_cases ha2 : a = 2
        · subst ha2
          right; left
          have h1 : (2 * b + 1) * (2 * b - 1) = 4 * k * (2 * b + 1) + 7 := by
            have hb1 : 1 ≤ 2 * b := by omega
            zify [hb1] at h ⊢
            nlinarith
          have hdvd : 2 * b + 1 ∣ 7 := by
            have : 2 * b + 1 ∣ (2 * b + 1) * (2 * b - 1) := dvd_mul_right _ _
            rw [h1] at this
            have h2 : 2 * b + 1 ∣ 4 * k * (2 * b + 1) := dvd_mul_left _ _
            exact (Nat.dvd_add_right h2).mp this
          have hle : 2 * b + 1 ≤ 7 := Nat.le_of_dvd (by norm_num) hdvd
          have hb3 : b = 3 := by
            have hble : b ≤ 3 := by omega
            interval_cases b
            · norm_num at hdvd
            · rfl
          exact ⟨rfl, hb3⟩
        · have ha3 : 3 ≤ a := by omega
          by_cases hbk : b ≤ k * a
          · set b' := k * a - b with hb'_def
            have hbb' : b + b' = k * a := by omega
            have hmul : b * b' + k + 6 = a ^ 2 := by
              zify [hbk] at h ⊢
              nlinarith
            have hlt : b' < a := by nlinarith
            have hsum : b' + a ≤ s := by omega
            have heq' : b' ^ 2 + a ^ 2 = k * b' * a + k + 6 := by
              zify [hbk] at h ⊢
              nlinarith
            rcases ih b' a k hsum (le_of_lt hlt) hk heq' with ⟨hb'1, ha3'⟩ | ⟨hb'2, ha3'⟩ | hgcd
            · rw [hb'1, ha3'] at heq'
              have hk1 : k = 1 := by omega
              rw [hk1, ha3', hb'1] at hbb'
              omega
            · rw [hb'2, ha3'] at heq'
              have hk1 : k = 1 := by omega
              rw [hk1, ha3', hb'2] at hbb'
              omega
            · right; right
              have hgcd_eq : Nat.gcd a b = Nat.gcd b' a := by
                rw [Nat.gcd_comm b' a]
                have h1 : Nat.gcd a b ∣ b' := by
                  have hda : Nat.gcd a b ∣ k * a := dvd_mul_of_dvd_right (Nat.gcd_dvd_left a b) k
                  have hdb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
                  rw [← hbb'] at hda
                  exact (Nat.dvd_add_right hdb).mp hda
                have h2 : Nat.gcd a b' ∣ b := by
                  have hda : Nat.gcd a b' ∣ k * a := dvd_mul_of_dvd_right (Nat.gcd_dvd_left a b') k
                  have hdb' : Nat.gcd a b' ∣ b' := Nat.gcd_dvd_right a b'
                  rw [← hbb'] at hda
                  exact (Nat.dvd_add_left hdb').mp hda
                exact Nat.dvd_antisymm
                  (Nat.dvd_gcd (Nat.gcd_dvd_left a b) h1)
                  (Nat.dvd_gcd (Nat.gcd_dvd_left a b') h2)
              omega
          · set c := b - k * a with hc_def
            have hc1 : 1 ≤ c := by omega
            have hbc : b = k * a + c := by omega
            have hcontra : a ^ 2 + k * a * c + c ^ 2 = k + 6 := by
              zify at h hbc ⊢
              nlinarith
            nlinarith

private lemma conjunct3 :
    ∀ p q : ℕ, p.Prime → q.Prime →
      (OMA.S_oeis_a400277.remainder (p * q) = 4 ↔ p * q = 4 ∨ p * q = 6) := by
  intro p q hp hq
  constructor
  · intro hrem
    by_cases hpq : p = q
    · subst hpq
      have htot : (p * p).totient = p * (p - 1) := by
        rw [← sq, Nat.totient_prime_pow hp (by norm_num)]
        simp [pow_one]
      by_cases hp2 : p = 2
      · left; subst hp2; rfl
      · exfalso
        have hp3 : 3 ≤ p := by
          have := hp.two_le
          omega
        have hcalc : (p * (p - 1)) ^ 2 = (p * p + 1) * (p * p - 2 * p) + 2 * p := by
          have h1 : 1 ≤ p := by omega
          have h2 : 2 * p ≤ p * p := by nlinarith
          zify [h1, h2]
          ring
        have hlt : 2 * p < p * p + 1 := by nlinarith
        have hmod : OMA.S_oeis_a400277.remainder (p * p) = 2 * p := by
          unfold OMA.S_oeis_a400277.remainder
          rw [htot, hcalc, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        rw [hmod] at hrem
        omega
    · have wlog_lt : ∀ a b : ℕ, a.Prime → b.Prime → a < b →
          OMA.S_oeis_a400277.remainder (a * b) = 4 → a * b = 6 := by
        intro a b ha hb hab hr
        have hcop : Nat.Coprime a b := (Nat.coprime_primes ha hb).mpr (ne_of_lt hab)
        have htot : (a * b).totient = (a - 1) * (b - 1) := by
          rw [Nat.totient_mul hcop, Nat.totient_prime ha, Nat.totient_prime hb]
        have ha2 : 2 ≤ a := ha.two_le
        have hb3 : 3 ≤ b := by omega
        have hsum_eq : (a - 1) * (b - 1) + (a + b) = a * b + 1 := by
          zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
          ring
        have hmod1 : ((a - 1) * (b - 1)) ^ 2 ≡ (a + b) ^ 2 [MOD a * b + 1] := by
          have hsub : (((a + b) ^ 2 : ℕ) : ℤ) ≡ ((((a - 1) * (b - 1)) ^ 2 : ℕ) : ℤ)
              [ZMOD ((a * b + 1 : ℕ) : ℤ)] := by
            rw [Int.modEq_iff_dvd]
            refine ⟨((((a - 1) * (b - 1) : ℕ) : ℤ) - ((a + b : ℕ) : ℤ)), ?_⟩
            have hsumZ : (((a - 1) * (b - 1) : ℕ) : ℤ) + ((a + b : ℕ) : ℤ) =
                ((a * b + 1 : ℕ) : ℤ) := by
              exact_mod_cast hsum_eq
            push_cast at hsumZ ⊢
            nlinarith
          exact Int.natCast_modEq_iff.mp hsub.symm
        have hr' : ((a - 1) * (b - 1)) ^ 2 % (a * b + 1) = 4 := by
          simpa [OMA.S_oeis_a400277.remainder, htot] using hr
        have hmod4 : (a + b) ^ 2 % (a * b + 1) = 4 := by
          rw [← hmod1, hr']
        have hlt4 : 4 < a * b + 1 := by nlinarith
        have hdvd1 : a * b + 1 ∣ (a + b) ^ 2 - 4 := by
          have hge4 : 4 ≤ (a + b) ^ 2 := by nlinarith
          have hme : (a + b) ^ 2 ≡ 4 [MOD a * b + 1] := by
            rw [Nat.ModEq, hmod4, Nat.mod_eq_of_lt hlt4]
          exact (Nat.modEq_iff_dvd' hge4).mp hme.symm
        have hge6 : 6 ≤ a ^ 2 + b ^ 2 := by nlinarith
        have hident : (a + b) ^ 2 - 4 = 2 * (a * b + 1) + (a ^ 2 + b ^ 2 - 6) := by
          zify [show 4 ≤ (a + b) ^ 2 by nlinarith, hge6]
          ring
        rw [hident] at hdvd1
        have hdvd2 : a * b + 1 ∣ a ^ 2 + b ^ 2 - 6 :=
          (Nat.dvd_add_right (dvd_mul_left (a * b + 1) 2)).mp hdvd1
        rcases hdvd2 with ⟨k, hk⟩
        have hkpos : 1 ≤ k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          rw [hk0', mul_zero] at hk
          have hgt6 : 6 < a ^ 2 + b ^ 2 := by nlinarith
          omega
        have hmain : a ^ 2 + b ^ 2 = k * a * b + k + 6 := by
          zify [hge6] at hk ⊢
          nlinarith
        rcases vieta_jump (a + b) a b k le_rfl (le_of_lt hab) hkpos hmain with
          ⟨ha1, _⟩ | ⟨rfl, rfl⟩ | hgcd
        · omega
        · rfl
        · rw [hcop.gcd_eq_one] at hgcd
          omega
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · right; exact wlog_lt p q hp hq hlt hrem
      · right; rw [mul_comm]; exact wlog_lt q p hq hp hgt (by rwa [mul_comm])
  · rintro (h4 | h6)
    · rw [h4]; decide
    · rw [h6]; decide

/-! ### Section 2: Dedekind Zeta Prime-Norm Theorem -/

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have htel : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) ^ 2)⁻¹ ≤ 2 - (m : ℝ)⁻¹ := by
    intro m hm
    induction m with
    | zero => omega
    | succ m' ihm =>
      by_cases hm' : m' = 0
      · subst hm'; norm_num
      · have hm'1 : 1 ≤ m' := by omega
        have hsub' : Finset.Icc 1 (m' + 1) = insert (m' + 1) (Finset.Icc 1 m') := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsub', Finset.sum_insert (by simp)]
        have hstep : (((m' + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (m' : ℝ)⁻¹ - ((m' + 1 : ℕ) : ℝ)⁻¹ := by
          have hm'pos : (0 : ℝ) < m' := by positivity
          have hm'1pos : (0 : ℝ) < (m' + 1 : ℕ) := by positivity
          rw [inv_sub_inv hm'pos.ne' hm'1pos.ne']
          push_cast
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith [ihm hm'1]
  by_cases hN : N = 0
  · subst hN; simp
  · have hpos : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
    linarith [htel N (by omega)]

private lemma inv_one_sub_le_exp_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    (1 - r)⁻¹ ≤ Real.exp (2 * r) := by
  have hpos : 0 < 1 - r := by linarith
  rw [inv_le_iff_one_le_mul₀' hpos]
  have hexp : 2 * r + 1 ≤ Real.exp (2 * r) := Real.add_one_le_exp (2 * r)
  nlinarith

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), r ^ k ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq hr1.ne]
  have hpos : 0 < 1 - r := by linarith
  have hne : r - 1 ≠ 0 := by linarith
  have hrew : (r ^ (N + 1) - 1) / (r - 1) = (1 - r ^ (N + 1)) / (1 - r) := by
    rw [div_eq_div_iff hne hpos.ne']
    ring
  rw [hrew, inv_eq_one_div, div_le_div_iff_of_pos_right hpos]
  have : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 _
  linarith

private lemma prime_ideal_absNorm_prime_pow {K : Type*} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP0 : P ≠ ⊥) (hPp : P.IsPrime) :
    ∃ (p f : ℕ), p.Prime ∧ 1 ≤ f ∧ Ideal.absNorm P = p ^ f ∧ (p : 𝓞 K) ∈ P := by
  have hPmax : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hPp
  let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have hfin : Finite (𝓞 K ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hP0
  let _ : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite (𝓞 K ⧸ P)
  set p := ringChar (𝓞 K ⧸ P) with hp_def
  have hchp : CharP (𝓞 K ⧸ P) p := ringChar.charP _
  have hp : p.Prime := by
    rcases CharP.char_is_prime_or_zero (𝓞 K ⧸ P) p with hpr | h0
    · exact hpr
    · exfalso
      have hch0 : CharP (𝓞 K ⧸ P) 0 := h0 ▸ hchp
      have : CharZero (𝓞 K ⧸ P) := CharP.charP_to_charZero _
      exact not_finite (𝓞 K ⧸ P)
  obtain ⟨n, _, hcard⟩ := FiniteField.card (𝓞 K ⧸ P) p
  refine ⟨p, n, hp, n.pos, ?_, ?_⟩
  · rw [Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card]
    have hcard_eq : Nat.card ((𝓞 K) ⧸ P.toAddSubgroup) = Fintype.card (𝓞 K ⧸ P) := by
      rw [← Nat.card_eq_fintype_card]
      rfl
    rw [hcard_eq, hcard]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero]

private lemma card_primes_over_le_finrank {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ P ∈ T, P ≠ ⊥ ∧ P.IsPrime ∧ (p : 𝓞 K) ∈ P) :
    T.card ≤ Module.finrank ℚ K := by
  classical
  have hdvd_prod : ∏ P ∈ T, P ∣ Ideal.span {(p : 𝓞 K)} := by
    have hcop : ∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → IsCoprime P Q := by
      intro P hP Q hQ hne
      have hPm : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime (hT P hP).1 (hT P hP).2.1
      have hQm : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime (hT Q hQ).1 (hT Q hQ).2.1
      rw [Ideal.isCoprime_iff_sup_eq]
      exact hPm.coprime_of_ne hQm hne
    have hdiv : ∀ P ∈ T, P ∣ Ideal.span {(p : 𝓞 K)} := by
      intro P hP
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact (hT P hP).2.2
    exact Finset.prod_dvd_of_coprime (fun P hP Q hQ hne => hcop P hP Q hQ hne) hdiv
  have hnorm_dvd : ∏ P ∈ T, Ideal.absNorm P ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) := by
    rw [← map_prod]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd_prod)
  have hspan_norm : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ Module.finrank ℚ K := by
    rw [Ideal.absNorm_span_singleton]
    have hcast : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
    rw [hcast, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank]
    simp [Int.natAbs_pow]
  rw [hspan_norm] at hnorm_dvd
  have hle_prod : p ^ T.card ≤ ∏ P ∈ T, Ideal.absNorm P := by
    calc p ^ T.card = ∏ _P ∈ T, p := by simp
      _ ≤ ∏ P ∈ T, Ideal.absNorm P := by
        apply Finset.prod_le_prod'
        intro P hP
        obtain ⟨q, f, hq, hf, hnf, hqP⟩ := prime_ideal_absNorm_prime_pow (hT P hP).1 (hT P hP).2.1
        have hqp : q = p := by
          have hPmax : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime (hT P hP).1 (hT P hP).2.1
          let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
          have hp0 : ((p : ℕ) : 𝓞 K ⧸ P) = 0 := by
            rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
            exact (hT P hP).2.2
          have hq0 : ((q : ℕ) : 𝓞 K ⧸ P) = 0 := by
            rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
            exact hqP
          have hp_ch := ringChar.dvd hp0
          have hq_ch := ringChar.dvd hq0
          have hch_ne1 : ringChar (𝓞 K ⧸ P) ≠ 1 := by
            intro h1
            have := ringChar.spec (𝓞 K ⧸ P) 1
            rw [h1] at this
            simp at this
          have hch_eq_p : ringChar (𝓞 K ⧸ P) = p := (hp.eq_one_or_self_of_dvd _ hp_ch).resolve_left hch_ne1
          have hch_eq_q : ringChar (𝓞 K ⧸ P) = q := (hq.eq_one_or_self_of_dvd _ hq_ch).resolve_left hch_ne1
          omega
        subst hqp
        rw [hnf]
        exact Nat.le_self_pow (by omega) q
  have hpow_le : p ^ T.card ≤ p ^ Module.finrank ℚ K :=
    le_trans hle_prod (Nat.le_of_dvd (pow_pos hp.pos _) hnorm_dvd)
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le

private lemma minFac_prime_pow {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) :
    (p ^ f).minFac = p := by
  have hne1 : p ^ f ≠ 1 := by
    have : 2 ≤ p ^ f := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  have hmf_p : (p ^ f).minFac.Prime := Nat.minFac_prime hne1
  have hdvd : (p ^ f).minFac ∣ p ^ f := Nat.minFac_dvd (p ^ f)
  have hdvd_p : (p ^ f).minFac ∣ p := hmf_p.dvd_of_dvd_pow hdvd
  exact (hp.eq_one_or_self_of_dvd _ hdvd_p).resolve_left hmf_p.ne_one

private lemma exists_prime_absNorm_gt (K : Type*) [Field K] [NumberField K] (B : ℕ) :
    ∃ P : Ideal (𝓞 K), P ≠ ⊥ ∧ P.IsPrime ∧ (Ideal.absNorm P).Prime ∧ B < Ideal.absNorm P := by
  classical
  by_contra hnone
  push Not at hnone
  let S_le (N : ℕ) : Finset (Ideal (𝓞 K)) :=
    ((Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) N).image
      (Subtype.val : (Ideal (𝓞 K))⁰ → Ideal (𝓞 K))).toFinset
  have mem_S_le : ∀ N I, I ∈ S_le N ↔ I ≠ ⊥ ∧ Ideal.absNorm I ≤ N := by
    intro N I
    simp only [S_le, Set.Finite.mem_toFinset, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    constructor
    · rintro ⟨J, hJ, hle, rfl⟩
      exact ⟨nonZeroDivisors.ne_zero hJ, hle⟩
    · rintro ⟨hI0, hle⟩
      exact ⟨I, mem_nonZeroDivisors_of_ne_zero hI0, hle, rfl⟩
  let P_le (N : ℕ) : Finset (Ideal (𝓞 K)) := (S_le N).filter (fun I => I.IsPrime)
  let d := Module.finrank ℚ K
  have hP_sum_bound : ∀ N : ℕ,
      ∑ P ∈ P_le N, ((Ideal.absNorm P : ℝ))⁻¹ ≤ ((S_le B).card : ℝ) + 2 * (d : ℝ) := by
    intro N
    let P_deg1 := (P_le N).filter (fun P => (Ideal.absNorm P).Prime)
    let P_high := (P_le N).filter (fun P => ¬ (Ideal.absNorm P).Prime)
    have hsplit : ∑ P ∈ P_le N, ((Ideal.absNorm P : ℝ))⁻¹ =
        (∑ P ∈ P_deg1, ((Ideal.absNorm P : ℝ))⁻¹) + (∑ P ∈ P_high, ((Ideal.absNorm P : ℝ))⁻¹) := by
      rw [← Finset.sum_filter_add_sum_filter_not (P_le N) (fun P => (Ideal.absNorm P).Prime)]
    rw [hsplit]
    have h1 : ∑ P ∈ P_deg1, ((Ideal.absNorm P : ℝ))⁻¹ ≤ ((S_le B).card : ℝ) := by
      have hsub : P_deg1 ⊆ S_le B := by
        intro P hP
        simp only [P_deg1, P_le, Finset.mem_filter, mem_S_le] at hP
        rw [mem_S_le]
        exact ⟨hP.1.1.1, hnone P hP.1.1.1 hP.1.2 hP.2⟩
      calc ∑ P ∈ P_deg1, ((Ideal.absNorm P : ℝ))⁻¹
          ≤ ∑ _P ∈ P_deg1, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro P hP
            simp only [P_deg1, P_le, Finset.mem_filter, mem_S_le] at hP
            have hge1 : (1 : ℝ) ≤ (Ideal.absNorm P : ℝ) := by
              exact_mod_cast hP.2.one_lt.le
            exact inv_le_one_of_one_le₀ hge1
        _ = (P_deg1.card : ℝ) := by simp
        _ ≤ ((S_le B).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    have h2 : ∑ P ∈ P_high, ((Ideal.absNorm P : ℝ))⁻¹ ≤ 2 * (d : ℝ) := by
      let f_p : Ideal (𝓞 K) → ℕ := fun P => (Ideal.absNorm P).minFac
      have hP_high_prop : ∀ P ∈ P_high,
          (f_p P).Prime ∧ (f_p P) ^ 2 ≤ Ideal.absNorm P ∧
          ((f_p P : 𝓞 K) ∈ P) ∧ f_p P ∈ Finset.Icc 1 N := by
        intro P hP
        simp only [P_high, P_le, Finset.mem_filter, mem_S_le] at hP
        obtain ⟨p, f, hp, hf, hnf, hpP⟩ := prime_ideal_absNorm_prime_pow hP.1.1.1 hP.1.2
        have hfp : f_p P = p := by
          simp only [f_p, hnf]
          exact minFac_prime_pow hp hf
        have hf2 : 2 ≤ f := by
          by_contra hf1
          have hfeq : f = 1 := by omega
          rw [hfeq, pow_one] at hnf
          exact hP.2 (hnf ▸ hp)
        have hsq : p ^ 2 ≤ Ideal.absNorm P := by
          rw [hnf]
          exact Nat.pow_le_pow_right hp.pos hf2
        have hp_le_N : p ≤ N := by
          have : p ≤ p ^ 2 := by nlinarith [hp.two_le]
          omega
        refine ⟨hfp ▸ hp, hfp ▸ hsq, hfp ▸ hpP, ?_⟩
        rw [Finset.mem_Icc, hfp]
        exact ⟨hp.pos, hp_le_N⟩
      calc ∑ P ∈ P_high, ((Ideal.absNorm P : ℝ))⁻¹
          ≤ ∑ P ∈ P_high, (((f_p P : ℝ)) ^ 2)⁻¹ := by
            apply Finset.sum_le_sum
            intro P hP
            have hprop := hP_high_prop P hP
            have hfp_pos : 0 < f_p P := hprop.1.pos
            have hpos : (0 : ℝ) < (f_p P : ℝ) ^ 2 := by positivity
            exact inv_anti₀ hpos (by exact_mod_cast hprop.2.1)
        _ = ∑ k ∈ Finset.Icc 1 N, ∑ P ∈ P_high.filter (fun P => f_p P = k), (((f_p P : ℝ)) ^ 2)⁻¹ := by
            rw [← Finset.sum_fiberwise_of_maps_to (fun P hP => (hP_high_prop P hP).2.2.2)]
        _ ≤ ∑ k ∈ Finset.Icc 1 N, (d : ℝ) * ((k : ℝ) ^ 2)⁻¹ := by
            apply Finset.sum_le_sum
            intro k hk
            by_cases hne : (P_high.filter (fun P => f_p P = k)).Nonempty
            · obtain ⟨P0, hP0⟩ := hne
              rw [Finset.mem_filter] at hP0
              have hkprime : k.Prime := by
                rw [← hP0.2]
                exact (hP_high_prop P0 hP0.1).1
              have hcard_le : (P_high.filter (fun P => f_p P = k)).card ≤ d := by
                apply card_primes_over_le_finrank hkprime
                intro P hP
                rw [Finset.mem_filter] at hP
                have hprop := hP_high_prop P hP.1
                simp only [P_high, P_le, Finset.mem_filter, mem_S_le] at hP
                refine ⟨hP.1.1.1.1, hP.1.1.2, ?_⟩
                rw [← hP.2]
                exact hprop.2.2.1
              have hsum_eq : ∑ P ∈ P_high.filter (fun P => f_p P = k), (((f_p P : ℝ)) ^ 2)⁻¹ =
                  ((P_high.filter (fun P => f_p P = k)).card : ℝ) * ((k : ℝ) ^ 2)⁻¹ := by
                rw [Finset.sum_congr rfl (fun P hP => by rw [(Finset.mem_filter.mp hP).2])]
                simp [Finset.sum_const, nsmul_eq_mul]
              rw [hsum_eq]
              have hnonneg : (0 : ℝ) ≤ ((k : ℝ) ^ 2)⁻¹ := by positivity
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hnonneg
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
              positivity
        _ = (d : ℝ) * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ 2)⁻¹ := by
            rw [Finset.mul_sum]
        _ ≤ (d : ℝ) * 2 := by
            exact mul_le_mul_of_nonneg_left (sum_inv_sq_le_two N) (Nat.cast_nonneg d)
        _ = 2 * (d : ℝ) := by ring
    linarith
  have hS_sum_bound : ∀ N : ℕ,
      ∑ I ∈ S_le N, ((Ideal.absNorm I : ℝ))⁻¹ ≤
        Real.exp (2 * (((S_le B).card : ℝ) + 2 * (d : ℝ))) := by
    intro N
    let expMap : Ideal (𝓞 K) → (P_le N → Fin (N + 1)) := fun I P =>
      if hI : I ∈ S_le N then
        ⟨(UniqueFactorizationMonoid.normalizedFactors I).count P.1, by
          have hI0 : I ≠ ⊥ := (mem_S_le N I).mp hI |>.1
          have hIle : Ideal.absNorm I ≤ N := (mem_S_le N I).mp hI |>.2
          have hPmem := P.2
          simp only [P_le, Finset.mem_filter, mem_S_le] at hPmem
          have hPnorm2 : 2 ≤ Ideal.absNorm P.1 := by
            have hne0 : Ideal.absNorm P.1 ≠ 0 :=
              mt Ideal.absNorm_eq_zero_iff.mp hPmem.1.1
            have hne1 : Ideal.absNorm P.1 ≠ 1 :=
              mt Ideal.absNorm_eq_one_iff.mp hPmem.2.ne_top
            omega
          set m := (UniqueFactorizationMonoid.normalizedFactors I).count P.1
          have hdvd_pow : P.1 ^ m ∣ I := by
            have hprod := UniqueFactorizationMonoid.prod_normalizedFactors hI0
            have hrep : Multiset.replicate m P.1 ≤ UniqueFactorizationMonoid.normalizedFactors I :=
              Multiset.le_count_iff_replicate_le.mp le_rfl
            have hd1 : (Multiset.replicate m P.1).prod ∣ (UniqueFactorizationMonoid.normalizedFactors I).prod :=
              Multiset.prod_dvd_prod_of_le hrep
            rw [Multiset.prod_replicate] at hd1
            exact dvd_trans hd1 hprod.dvd
          have hnorm_le : (Ideal.absNorm P.1) ^ m ≤ Ideal.absNorm I := by
            have hd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd_pow)
            rw [map_pow] at hd
            have hIpos : 0 < Ideal.absNorm I :=
              Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI0)
            exact Nat.le_of_dvd hIpos hd
          have h2m : 2 ^ m ≤ Ideal.absNorm I :=
            le_trans (Nat.pow_le_pow_left hPnorm2 m) hnorm_le
          have hm_lt : m < 2 ^ m := Nat.lt_two_pow_self
          omega⟩
      else ⟨0, Nat.zero_lt_succ N⟩
    have hprod_eq : ∀ I ∈ S_le N,
        I = ∏ P : P_le N, P.1 ^ (expMap I P).val := by
      intro I hI
      have hI0 : I ≠ ⊥ := (mem_S_le N I).mp hI |>.1
      have hIle : Ideal.absNorm I ≤ N := (mem_S_le N I).mp hI |>.2
      have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hI0
      have heq_prod : (UniqueFactorizationMonoid.normalizedFactors I).prod = I := by
        rcases hassoc with ⟨u, hu⟩
        have hu1 : (u : Ideal (𝓞 K)) = 1 := (Ideal.isUnit_iff.mp u.isUnit).trans Ideal.one_eq_top.symm
        rw [hu1, mul_one] at hu
        exact hu
      conv_lhs => rw [← heq_prod]
      have hsupp : ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors I, Q ∈ P_le N := by
        intro Q hQ
        have hQp : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
        have hQ0 : Q ≠ ⊥ := hQp.ne_zero
        have hQprime : Q.IsPrime := Ideal.isPrime_of_prime hQp
        have hQdvd : Q ∣ I := by
          rw [← heq_prod]
          exact Multiset.dvd_prod hQ
        have hQnorm : Ideal.absNorm Q ≤ N := by
          have hIpos : 0 < Ideal.absNorm I :=
            Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI0)
          exact le_trans (Nat.le_of_dvd hIpos (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hQdvd))) hIle
        simp only [P_le, Finset.mem_filter, mem_S_le]
        exact ⟨⟨hQ0, hQnorm⟩, hQprime⟩
      rw [Finset.prod_multiset_count (UniqueFactorizationMonoid.normalizedFactors I)]
      have hsub : (UniqueFactorizationMonoid.normalizedFactors I).toFinset ⊆ P_le N := by
        intro Q hQ
        exact hsupp Q (Multiset.mem_toFinset.mp hQ)
      rw [Finset.prod_subset hsub]
      · rw [← Finset.prod_attach (P_le N)]
        apply Finset.prod_congr rfl
        intro P _
        simp [expMap, hI]
      · intro Q _ hQnot
        have hc0 : (UniqueFactorizationMonoid.normalizedFactors I).count Q = 0 :=
          Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hQnot)
        rw [hc0, pow_zero]
    have hinj : Set.InjOn expMap (S_le N : Set (Ideal (𝓞 K))) := by
      intro I hI J hJ hij
      rw [hprod_eq I hI, hprod_eq J hJ, hij]
    have hnorm_val : ∀ I ∈ S_le N,
        ((Ideal.absNorm I : ℝ))⁻¹ =
          ∏ P : P_le N, (((Ideal.absNorm P.1 : ℝ))⁻¹) ^ (expMap I P).val := by
      intro I hI
      conv_lhs => rw [hprod_eq I hI]
      rw [map_prod]
      simp only [map_pow, Nat.cast_prod, Nat.cast_pow, Finset.prod_inv_distrib, inv_pow]
    calc ∑ I ∈ S_le N, ((Ideal.absNorm I : ℝ))⁻¹
        = ∑ I ∈ S_le N, ∏ P : P_le N, (((Ideal.absNorm P.1 : ℝ))⁻¹) ^ (expMap I P).val :=
          Finset.sum_congr rfl hnorm_val
      _ = ∑ e ∈ (S_le N).image expMap, ∏ P : P_le N, (((Ideal.absNorm P.1 : ℝ))⁻¹) ^ (e P).val := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ e : (P_le N → Fin (N + 1)), ∏ P : P_le N, (((Ideal.absNorm P.1 : ℝ))⁻¹) ^ (e P).val := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro e
          exact Finset.prod_nonneg (fun P _ => by positivity)
      _ = ∏ P : P_le N, ∑ k : Fin (N + 1), (((Ideal.absNorm P.1 : ℝ))⁻¹) ^ k.val := by
          rw [Fintype.prod_sum]
      _ ≤ ∏ P : P_le N, Real.exp (2 * ((Ideal.absNorm P.1 : ℝ))⁻¹) := by
          apply Finset.prod_le_prod
          · intro P _
            exact Finset.sum_nonneg (fun k _ => by positivity)
          · intro P _
            have hPmem := P.2
            simp only [P_le, Finset.mem_filter, mem_S_le] at hPmem
            have hPnorm2 : 2 ≤ Ideal.absNorm P.1 := by
              have hne0 : Ideal.absNorm P.1 ≠ 0 :=
                mt Ideal.absNorm_eq_zero_iff.mp hPmem.1.1
              have hne1 : Ideal.absNorm P.1 ≠ 1 :=
                mt Ideal.absNorm_eq_one_iff.mp hPmem.2.ne_top
              omega
            have hr0 : (0 : ℝ) ≤ ((Ideal.absNorm P.1 : ℝ))⁻¹ := by positivity
            have hr12 : ((Ideal.absNorm P.1 : ℝ))⁻¹ ≤ 1 / 2 := by
              rw [inv_eq_one_div]
              exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hPnorm2)
            rw [Fin.sum_univ_eq_sum_range (fun k => (((Ideal.absNorm P.1 : ℝ))⁻¹) ^ k)]
            exact le_trans (geom_sum_le_inv_one_sub hr0 (by linarith) N)
              (inv_one_sub_le_exp_two hr0 hr12)
      _ = Real.exp (∑ P : P_le N, 2 * ((Ideal.absNorm P.1 : ℝ))⁻¹) := by
          rw [Real.exp_sum]
      _ = Real.exp (2 * ∑ P ∈ P_le N, ((Ideal.absNorm P : ℝ))⁻¹) := by
          rw [← Finset.mul_sum, Finset.sum_coe_sort (P_le N) (fun P => ((Ideal.absNorm P : ℝ))⁻¹)]
      _ ≤ Real.exp (2 * (((S_le B).card : ℝ) + 2 * (d : ℝ))) := by
          exact Real.exp_le_exp.mpr (by linarith [hP_sum_bound N])
  set c := NumberField.dedekindZeta_residue K with hc_def
  have hc_pos : 0 < c := NumberField.dedekindZeta_residue_pos K
  have htend := NumberField.Ideal.tendsto_norm_le_div_atTop₀ K
  have hcard_eq : ∀ n : ℕ,
      (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ (n : ℝ)} : ℝ) =
        ((S_le n).card : ℝ) := by
    intro n
    congr 1
    have hbij : Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ (n : ℝ)} =
        Nat.card (S_le n : Set (Ideal (𝓞 K))) := by
      refine Nat.card_congr ?_
      refine
        { toFun := fun ⟨I, hI⟩ => ⟨I.1, by
            rw [Finset.mem_coe, mem_S_le]
            exact ⟨nonZeroDivisors.ne_zero I.2, by exact_mod_cast hI⟩⟩
          invFun := fun ⟨I, hI⟩ => ⟨⟨I, mem_nonZeroDivisors_of_ne_zero ((mem_S_le n I).mp (Finset.mem_coe.mp hI)).1⟩,
            by exact_mod_cast ((mem_S_le n I).mp (Finset.mem_coe.mp hI)).2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [hbij, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hev : ∀ᶠ n : ℕ in atTop,
      |((S_le n).card : ℝ) / (n : ℝ) - c| < c / 4 := by
    have h1 := (Metric.tendsto_atTop.mp (htend.comp tendsto_natCast_atTop_atTop)) (c / 4) (by linarith)
    rw [Filter.eventually_atTop]
    obtain ⟨N0, hN0⟩ := h1
    refine ⟨N0, fun n hn => ?_⟩
    have := hN0 n hn
    simp only [Function.comp_apply, Real.dist_eq, hcard_eq] at this
    rwa [← NumberField.dedekindZeta_residue_def] at this
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N0, hN0⟩ := hev
  set M0 := max N0 1
  have hM0_pos : 1 ≤ M0 := le_max_right _ _
  have hM0_N0 : N0 ≤ M0 := le_max_left _ _
  have hblock : ∀ m : ℕ, M0 ≤ m →
      c / 8 ≤ ∑ I ∈ (S_le (2 * m)) \ (S_le m), ((Ideal.absNorm I : ℝ))⁻¹ := by
    intro m hm
    have hm_ge1 : 1 ≤ m := le_trans hM0_pos hm
    have hm_geN0 : N0 ≤ m := le_trans hM0_N0 hm
    have hm1 := hN0 m hm_geN0
    have hm2 := hN0 (2 * m) (by omega)
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hm2pos : (0 : ℝ) < (2 * m : ℕ) := by exact_mod_cast (show 0 < 2 * m by omega)
    rw [abs_lt] at hm1 hm2
    have hle1 : ((S_le m).card : ℝ) ≤ (5 * c / 4) * (m : ℝ) := by
      have : ((S_le m).card : ℝ) / (m : ℝ) < 5 * c / 4 := by linarith
      have := (div_lt_iff₀ hmpos).mp this
      linarith
    have hge2 : (3 * c / 4) * ((2 * m : ℕ) : ℝ) ≤ ((S_le (2 * m)).card : ℝ) := by
      have : 3 * c / 4 < ((S_le (2 * m)).card : ℝ) / ((2 * m : ℕ) : ℝ) := by linarith
      have := (lt_div_iff₀ hm2pos).mp this
      linarith
    have hsub_le : S_le m ⊆ S_le (2 * m) := by
      intro I hI
      rw [mem_S_le m I] at hI
      rw [mem_S_le (2 * m) I]
      exact ⟨hI.1, by omega⟩
    have hcard_diff : (c / 4) * (m : ℝ) ≤ (((S_le (2 * m)) \ (S_le m)).card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hsub_le, Nat.cast_sub (Finset.card_le_card hsub_le)]
      push_cast at hge2
      linarith
    calc c / 8 = ((c / 4) * (m : ℝ)) * ((2 * m : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp; ring
      _ ≤ (((S_le (2 * m)) \ (S_le m)).card : ℝ) * ((2 * m : ℕ) : ℝ)⁻¹ := by
          exact mul_le_mul_of_nonneg_right hcard_diff (by positivity)
      _ = ∑ _I ∈ (S_le (2 * m)) \ (S_le m), ((2 * m : ℕ) : ℝ)⁻¹ := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ I ∈ (S_le (2 * m)) \ (S_le m), ((Ideal.absNorm I : ℝ))⁻¹ := by
          apply Finset.sum_le_sum
          intro I hI
          rw [Finset.mem_sdiff, mem_S_le (2 * m) I] at hI
          have hIpos : (0 : ℝ) < (Ideal.absNorm I : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI.1.1)
          exact inv_anti₀ hIpos (by exact_mod_cast hI.1.2)
  have hiter : ∀ T : ℕ,
      (T : ℝ) * (c / 8) ≤ ∑ I ∈ S_le (M0 * 2 ^ T), ((Ideal.absNorm I : ℝ))⁻¹ := by
    intro T
    induction T with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      exact Finset.sum_nonneg (fun _ _ => by positivity)
    | succ t iht =>
      have hsub : S_le (M0 * 2 ^ t) ⊆ S_le (M0 * 2 ^ (t + 1)) := by
        intro I hI
        rw [mem_S_le (M0 * 2 ^ t) I] at hI
        rw [mem_S_le (M0 * 2 ^ (t + 1)) I]
        have hle_pow : M0 * 2 ^ t ≤ M0 * 2 ^ (t + 1) :=
          Nat.mul_le_mul_left M0 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ t))
        exact ⟨hI.1, le_trans hI.2 hle_pow⟩
      have hsplit : ∑ I ∈ S_le (M0 * 2 ^ (t + 1)), ((Ideal.absNorm I : ℝ))⁻¹ =
          (∑ I ∈ (S_le (M0 * 2 ^ (t + 1))) \ (S_le (M0 * 2 ^ t)), ((Ideal.absNorm I : ℝ))⁻¹) +
          (∑ I ∈ S_le (M0 * 2 ^ t), ((Ideal.absNorm I : ℝ))⁻¹) :=
        (Finset.sum_sdiff hsub).symm
      rw [hsplit, show M0 * 2 ^ (t + 1) = 2 * (M0 * 2 ^ t) by ring]
      have hgeM0 : M0 ≤ M0 * 2 ^ t := Nat.le_mul_of_pos_right M0 (by positivity)
      have hb := hblock (M0 * 2 ^ t) hgeM0
      push_cast
      linarith
  obtain ⟨T, hT⟩ := exists_nat_gt (Real.exp (2 * (((S_le B).card : ℝ) + 2 * (d : ℝ))) / (c / 8))
  have h1 := hiter T
  have h2 := hS_sum_bound (M0 * 2 ^ T)
  have h3 : Real.exp (2 * (((S_le B).card : ℝ) + 2 * (d : ℝ))) < (T : ℝ) * (c / 8) :=
    (div_lt_iff₀ (by linarith)).mp hT
  linarith

/-! ### Section 3: Conjunct 2 (Integer-Valued Polynomials in Q[X]) -/

private lemma poly_eval_modEq (P : ℤ[X]) {a b m : ℤ} (h : a ≡ b [ZMOD m]) :
    P.eval a ≡ P.eval b [ZMOD m] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  exact dvd_trans h (Polynomial.sub_dvd_eval_sub b a P)

private lemma poly_int_eventually_gt (G : ℤ[X]) (hdeg : 0 < G.natDegree)
    (hlc : 0 < G.leadingCoeff) (C : ℤ) :
    ∃ N : ℕ, ∀ x : ℕ, N ≤ x → C < G.eval (x : ℤ) := by
  let G_real : ℝ[X] := G.map (Int.castRingHom ℝ)
  have hinjR : Function.Injective (Int.castRingHom ℝ) := fun a b h => Int.cast_injective h
  have hG_ne : G ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hdegR : 0 < G_real.degree := by
    rw [Polynomial.degree_map_eq_of_injective hinjR, Polynomial.degree_eq_natDegree hG_ne]
    exact_mod_cast hdeg
  have hlcR : 0 ≤ G_real.leadingCoeff := by
    rw [Polynomial.leadingCoeff_map_of_injective hinjR]
    change (0 : ℝ) ≤ (G.leadingCoeff : ℝ)
    exact_mod_cast hlc.le
  have htend := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg G_real hdegR hlcR).comp
    tendsto_natCast_atTop_atTop
  have hev := (Filter.tendsto_atTop.mp htend) ((C : ℝ) + 1)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun x hx => ?_⟩
  have h1 : (C : ℝ) + 1 ≤ G_real.eval (x : ℝ) := hN x hx
  have h2 : G_real.eval (x : ℝ) = ((G.eval (x : ℤ) : ℤ) : ℝ) := by
    have hmap := Polynomial.eval_map_apply (Int.castRingHom ℝ) (x : ℤ) (p := G)
    change (G.map (Int.castRingHom ℝ)).eval ((Int.castRingHom ℝ) (x : ℤ)) = (Int.castRingHom ℝ) (G.eval (x : ℤ))
    exact hmap
  rw [h2] at h1
  have h3 : (C : ℝ) < ((G.eval (x : ℤ) : ℤ) : ℝ) := by linarith
  exact_mod_cast h3

private lemma schur_prime_dvd (G : ℤ[X]) (hdeg : 0 < G.natDegree)
    (hlc : 0 < G.leadingCoeff) (B : ℕ) :
    ∃ q : ℕ, q.Prime ∧ B < q ∧ ∃ x : ℕ, (q : ℤ) ∣ G.eval (x : ℤ) := by
  obtain ⟨x0, hx0⟩ := poly_int_eventually_gt G hdeg hlc 0
  have hc_pos : 0 < G.eval (x0 : ℤ) := hx0 x0 le_rfl
  set c : ℤ := G.eval (x0 : ℤ)
  set F : ℤ := (Nat.factorial B : ℤ)
  have hF_pos : 0 < F := by
    change (0 : ℤ) < (Nat.factorial B : ℤ)
    exact_mod_cast Nat.factorial_pos B
  let Gshift : ℤ[X] := G.comp (Polynomial.C (x0 : ℤ) + Polynomial.X)
  have hshift0 : Gshift.eval 0 = c := by simp [Gshift, c]
  have hdvdX : Polynomial.X ∣ Gshift - Polynomial.C c := by
    rw [show (Polynomial.X : ℤ[X]) = Polynomial.X - Polynomial.C 0 by simp,
      Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, hshift0, sub_self]
  rcases hdvdX with ⟨R, hR⟩
  have hGshift : Gshift = Polynomial.C c + Polynomial.X * R := by
    linear_combination hR
  let H : ℤ[X] := 1 + Polynomial.C F * Polynomial.X * R.comp (Polynomial.C (c * F) * Polynomial.X)
  have hcomp_eq : Polynomial.C c * H = G.comp (Polynomial.C (x0 : ℤ) + Polynomial.C (c * F) * Polynomial.X) := by
    have h1 : G.comp (Polynomial.C (x0 : ℤ) + Polynomial.C (c * F) * Polynomial.X) =
        Gshift.comp (Polynomial.C (c * F) * Polynomial.X) := by
      simp [Gshift, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp]
    rw [h1, hGshift]
    simp only [H, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      map_mul]
    ring
  have hcf_ne : c * F ≠ 0 := by positivity
  have hdeg_lin : (Polynomial.C (x0 : ℤ) + Polynomial.C (c * F) * Polynomial.X).natDegree = 1 := by
    rw [add_comm, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ hcf_ne]
  have hlc_lin : (Polynomial.C (x0 : ℤ) + Polynomial.C (c * F) * Polynomial.X).leadingCoeff = c * F := by
    rw [Polynomial.leadingCoeff_add_of_degree_lt]
    · exact Polynomial.leadingCoeff_C_mul_X (c * F)
    · rw [Polynomial.degree_C_mul_X hcf_ne]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hdegH : 0 < H.natDegree := by
    have h1 : (Polynomial.C c * H).natDegree = H.natDegree :=
      Polynomial.natDegree_C_mul hc_pos.ne'
    have h2 : (G.comp (Polynomial.C (x0 : ℤ) + Polynomial.C (c * F) * Polynomial.X)).natDegree =
        G.natDegree := by
      rw [Polynomial.natDegree_comp, hdeg_lin, mul_one]
    rw [hcomp_eq] at h1
    omega
  have hlcH : 0 < H.leadingCoeff := by
    have h1 : (Polynomial.C c * H).leadingCoeff = c * H.leadingCoeff := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    have h2 : (G.comp (Polynomial.C (x0 : ℤ) + Polynomial.C (c * F) * Polynomial.X)).leadingCoeff =
        G.leadingCoeff * (c * F) ^ G.natDegree := by
      rw [Polynomial.leadingCoeff_comp (by omega), hlc_lin]
    rw [hcomp_eq] at h1
    have hprod_pos : 0 < c * H.leadingCoeff := by
      rw [← h1, h2]
      exact mul_pos hlc (pow_pos (mul_pos hc_pos hF_pos) _)
    nlinarith
  obtain ⟨t, ht⟩ := poly_int_eventually_gt H hdegH hlcH 1
  have hHt : 1 < H.eval (t : ℤ) := ht t le_rfl
  set m : ℕ := (H.eval (t : ℤ)).toNat
  have hm1 : 1 < m := by omega
  obtain ⟨q, hq_prime, hq_dvd_m⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hq_dvd_H : (q : ℤ) ∣ H.eval (t : ℤ) := by
    have hmeq : (m : ℤ) = H.eval (t : ℤ) := Int.toNat_of_nonneg (by omega)
    rw [← hmeq]
    exact_mod_cast hq_dvd_m
  have hB_lt_q : B < q := by
    by_contra hle
    have hq_le_B : q ≤ B := by omega
    have hq_dvd_F : (q : ℤ) ∣ F := by
      change (q : ℤ) ∣ (Nat.factorial B : ℤ)
      exact_mod_cast Nat.dvd_factorial hq_prime.pos hq_le_B
    have hHeval : H.eval (t : ℤ) = 1 + F * ((t : ℤ) * R.eval (c * F * (t : ℤ))) := by
      simp [H, Polynomial.eval_comp]
      ring
    rw [hHeval] at hq_dvd_H
    have hq_dvd_term : (q : ℤ) ∣ F * ((t : ℤ) * R.eval (c * F * (t : ℤ))) :=
      dvd_mul_of_dvd_left hq_dvd_F _
    have hq_dvd_one : (q : ℤ) ∣ 1 := (Int.dvd_add_left hq_dvd_term).mp hq_dvd_H
    have hq1 : q ∣ 1 := by exact_mod_cast hq_dvd_one
    exact hq_prime.not_dvd_one hq1
  refine ⟨q, hq_prime, hB_lt_q, x0 + c.toNat * Nat.factorial B * t, ?_⟩
  have hx_cast : ((x0 + c.toNat * Nat.factorial B * t : ℕ) : ℤ) = (x0 : ℤ) + c * F * (t : ℤ) := by
    push_cast
    have hc_eq : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc_pos.le
    rw [hc_eq]
  rw [hx_cast]
  have heval_eq : c * H.eval (t : ℤ) = G.eval ((x0 : ℤ) + c * F * (t : ℤ)) := by
    have := congrArg (Polynomial.eval (t : ℤ)) hcomp_eq
    simpa [Polynomial.eval_comp] using this
  rw [← heval_eq]
  exact dvd_mul_of_dvd_right hq_dvd_H c

private lemma exists_prime_cong_one_and_dvd (P0 : ℤ[X]) (hdeg : 0 < P0.natDegree)
    (hlc : 0 < P0.leadingCoeff) {q : ℕ} (hq : q.Prime) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ q ∣ p - 1 ∧ ∃ x : ℕ, (p : ℤ) ∣ P0.eval (x : ℤ) := by
  set d := P0.natDegree
  set L := P0.leadingCoeff
  have hd1 : 1 ≤ d := hdeg
  let R_poly : ℤ[X] := ∑ i ∈ Finset.range d, Polynomial.monomial i (P0.coeff i * L ^ (d - 1 - i))
  let P1 : ℤ[X] := Polynomial.X ^ d + R_poly
  have hR_deg : R_poly.degree < (d : WithBot ℕ) := by
    have haux : ∀ k : ℕ, k ≤ d →
        (∑ i ∈ Finset.range k, Polynomial.monomial i (P0.coeff i * L ^ (d - 1 - i))).degree <
          (d : WithBot ℕ) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt (ih (by omega)) ?_)
        exact lt_of_le_of_lt (Polynomial.degree_monomial_le k _) (WithBot.coe_lt_coe.mpr (show k < d by omega))
    exact haux d le_rfl
  have hP1_monic : P1.Monic := by
    have hXd : (Polynomial.X ^ d : ℤ[X]).Monic := Polynomial.monic_X_pow d
    have hdeg_lt : R_poly.degree < (Polynomial.X ^ d : ℤ[X]).degree := by
      rwa [Polynomial.degree_X_pow]
    exact hXd.add_of_left hdeg_lt
  have hP1_natDeg : P1.natDegree = d := by
    have hdeg_eq : P1.degree = (d : WithBot ℕ) := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
        Polynomial.degree_X_pow]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq
  have hP1_eval : ∀ x : ℤ, P1.eval (L * x) = L ^ (d - 1) * P0.eval x := by
    intro x
    simp only [P1, R_poly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have hlead : L ^ (d - 1) * (P0.coeff d * x ^ d) = (L * x) ^ d := by
      have hcd : P0.coeff d = L := rfl
      rw [hcd, mul_pow]
      have : L ^ (d - 1) * L = L ^ d := by
        rw [← pow_succ, Nat.sub_add_cancel hd1]
      linear_combination (x ^ d) * this
    rw [hlead, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [mul_pow]
    have hpow : L ^ (d - 1 - i) * L ^ i = L ^ (d - 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    linear_combination (P0.coeff i * x ^ i) * hpow
  let cyc := Polynomial.cyclotomic q ℤ
  let Q_rat : ℚ[X] := (P1 * cyc).map (Int.castRingHom ℚ)
  let K := Q_rat.SplittingField
  have : NumberField K := {}
  have hinjQ : Function.Injective (Int.castRingHom ℚ) := fun a b h => Int.cast_injective h
  have hQ_splits : (Q_rat.map (algebraMap ℚ K)).Splits := Polynomial.SplittingField.splits Q_rat
  have hQ_ne : Q_rat.map (algebraMap ℚ K) ≠ 0 := by
    have hP1_ne : P1 ≠ 0 := hP1_monic.ne_zero
    have hcyc_ne : cyc ≠ 0 := (Polynomial.cyclotomic.monic q ℤ).ne_zero
    rw [ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℚ K).injective,
      Polynomial.map_eq_zero_iff hinjQ]
    exact mul_ne_zero hP1_ne hcyc_ne
  have hP1_dvd : (P1.map (Int.castRingHom ℚ)).map (algebraMap ℚ K) ∣ Q_rat.map (algebraMap ℚ K) := by
    refine ⟨(cyc.map (Int.castRingHom ℚ)).map (algebraMap ℚ K), ?_⟩
    simp [Q_rat, Polynomial.map_mul]
  have hcyc_dvd : (cyc.map (Int.castRingHom ℚ)).map (algebraMap ℚ K) ∣ Q_rat.map (algebraMap ℚ K) := by
    refine ⟨(P1.map (Int.castRingHom ℚ)).map (algebraMap ℚ K), ?_⟩
    simp [Q_rat, Polynomial.map_mul, mul_comm]
  have hP1_splits : ((P1.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).Splits :=
    Polynomial.Splits.of_dvd hQ_splits hQ_ne hP1_dvd
  have hcyc_splits : ((cyc.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).Splits :=
    Polynomial.Splits.of_dvd hQ_splits hQ_ne hcyc_dvd
  have hhom_eq : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = algebraMap ℤ K :=
    RingHom.ext_int _ _
  have hhom_eq' : Int.castRingHom K = algebraMap ℤ K :=
    RingHom.ext_int _ _
  have hP1K_deg : ((P1.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ K).injective,
      Polynomial.degree_map_eq_of_injective hinjQ,
      Polynomial.degree_eq_natDegree hP1_monic.ne_zero, hP1_natDeg]
    exact_mod_cast (show d ≠ 0 by omega)
  obtain ⟨α, hα_root⟩ := Polynomial.Splits.exists_eval_eq_zero hP1_splits hP1K_deg
  have hα_aeval : Polynomial.aeval α P1 = 0 := by
    rw [Polynomial.aeval_def, ← hhom_eq]
    simpa [Polynomial.eval_map, Polynomial.eval₂_map] using hα_root
  have hα_int : IsIntegral ℤ α := ⟨P1, hP1_monic, hα_aeval⟩
  let α_int : 𝓞 K := ⟨α, hα_int⟩
  have hα_int_aeval : Polynomial.aeval α_int P1 = 0 := by
    apply NumberField.RingOfIntegers.ext
    have h1 : ((Polynomial.aeval α_int P1 : 𝓞 K) : K) = Polynomial.aeval (α_int : K) P1 :=
      (Polynomial.aeval_algebraMap_apply K α_int P1).symm
    rw [h1]
    exact hα_aeval
  have hcycK_deg : ((cyc.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ K).injective,
      Polynomial.degree_map_eq_of_injective hinjQ,
      Polynomial.degree_eq_natDegree (Polynomial.cyclotomic.monic q ℤ).ne_zero,
      Polynomial.natDegree_cyclotomic, Nat.totient_prime hq]
    have := hq.two_le
    exact_mod_cast (show q - 1 ≠ 0 by omega)
  obtain ⟨ζ, hζ_root⟩ := Polynomial.Splits.exists_eval_eq_zero hcyc_splits hcycK_deg
  have hζ_aeval : Polynomial.aeval ζ cyc = 0 := by
    rw [Polynomial.aeval_def, ← hhom_eq]
    simpa [Polynomial.eval_map, Polynomial.eval₂_map] using hζ_root
  have hζ_int : IsIntegral ℤ ζ := ⟨cyc, Polynomial.cyclotomic.monic q ℤ, hζ_aeval⟩
  let ζ_int : 𝓞 K := ⟨ζ, hζ_int⟩
  have hζ_prim_K : IsPrimitiveRoot ζ q := by
    have : NeZero q := ⟨hq.ne_zero⟩
    rw [← Polynomial.isRoot_cyclotomic_iff (R := K) (n := q)]
    rw [Polynomial.IsRoot.def]
    have hmap : Polynomial.cyclotomic q K = cyc.map (Int.castRingHom K) := by
      simp [cyc, Polynomial.map_cyclotomic]
    rw [hmap, Polynomial.eval_map, hhom_eq']
    simpa [Polynomial.aeval_def] using hζ_aeval
  have hζ_prim : IsPrimitiveRoot ζ_int q :=
    (IsPrimitiveRoot.map_iff_of_injective NumberField.RingOfIntegers.coe_injective).mp hζ_prim_K
  obtain ⟨𝔭, h𝔭0, h𝔭p, hp_prime, hp_gt⟩ :=
    exists_prime_absNorm_gt K (max (max B q) L.toNat)
  set p := Ideal.absNorm 𝔭 with hp_def
  have hB_lt : B < p := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hp_gt
  have hq_lt : q < p := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hp_gt
  have hL_lt : L.toNat < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
  have h𝔭max : 𝔭.IsMaximal := Ring.DimensionLEOne.maximalOfPrime h𝔭0 h𝔭p
  let _ : Field (𝓞 K ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  have hfin : Finite (𝓞 K ⧸ 𝔭) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭 h𝔭0
  let _ : Fintype (𝓞 K ⧸ 𝔭) := Fintype.ofFinite (𝓞 K ⧸ 𝔭)
  have hcard_F : Fintype.card (𝓞 K ⧸ 𝔭) = p := by
    have h1 : p = (Submodule.toAddSubgroup 𝔭).index := Ideal.absNorm_apply 𝔭
    rw [h1, AddSubgroup.index_eq_card, ← Nat.card_eq_fintype_card]
    rfl
  have : NeZero q := ⟨hq.ne_zero⟩
  have hcop : p.Coprime q := (Nat.coprime_primes hp_prime hq).mpr (by omega)
  have hprim_mod : IsPrimitiveRoot (Ideal.Quotient.mk 𝔭 ζ_int) q :=
    hζ_prim.idealQuotient_mk hp_prime.ne_one hcop
  have hq_dvd_p : q ∣ p - 1 := by
    have hne0 : Ideal.Quotient.mk 𝔭 ζ_int ≠ 0 := hprim_mod.ne_zero hq.ne_zero
    let u : (𝓞 K ⧸ 𝔭)ˣ := Units.mk0 (Ideal.Quotient.mk 𝔭 ζ_int) hne0
    have hu_prim : IsPrimitiveRoot u q := IsPrimitiveRoot.coe_units_iff.mp hprim_mod
    have hord : orderOf u = q := hu_prim.eq_orderOf.symm
    let _ : Fintype (𝓞 K ⧸ 𝔭)ˣ := Fintype.ofFinite _
    have hdvd := orderOf_dvd_card (x := u)
    rw [hord, ← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card, hcard_F] at hdvd
    exact hdvd
  have hchar_F : CharP (𝓞 K ⧸ 𝔭) p := by
    obtain ⟨p', f, hp', hf, hnf, hp'mem⟩ := prime_ideal_absNorm_prime_pow h𝔭0 h𝔭p
    have hp'_eq : p' = p := by
      have hd : p' ∣ p := by rw [hp_def, hnf]; exact dvd_pow_self p' (by omega)
      exact (hp_prime.eq_one_or_self_of_dvd p' hd).resolve_left hp'.ne_one
    subst hp'_eq
    have hp0 : ((p : ℕ) : 𝓞 K ⧸ 𝔭) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq_zero_iff_mem]
      exact hp'mem
    have hch_dvd : ringChar (𝓞 K ⧸ 𝔭) ∣ p := ringChar.dvd hp0
    have hch_ne1 : ringChar (𝓞 K ⧸ 𝔭) ≠ 1 := by
      intro h1
      have := ringChar.spec (𝓞 K ⧸ 𝔭) 1
      rw [h1] at this
      simp at this
    have hch_eq : ringChar (𝓞 K ⧸ 𝔭) = p := (hp_prime.eq_one_or_self_of_dvd _ hch_dvd).resolve_left hch_ne1
    rw [← hch_eq]
    exact ringChar.charP _
  have : Fact p.Prime := ⟨hp_prime⟩
  let φ : ZMod p →+* (𝓞 K ⧸ 𝔭) := ZMod.castHom (dvd_refl p) (𝓞 K ⧸ 𝔭)
  have hφ_bij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨φ.injective, by rw [ZMod.card, hcard_F]⟩
  obtain ⟨u, hu⟩ := hφ_bij.2 (Ideal.Quotient.mk 𝔭 α_int)
  set v : ℤ := (u.val : ℤ)
  have hv_cast : (v : 𝓞 K ⧸ 𝔭) = Ideal.Quotient.mk 𝔭 α_int := by
    have h1 : φ (v : ZMod p) = (v : 𝓞 K ⧸ 𝔭) := map_intCast φ v
    have h2 : (v : ZMod p) = u := by simp [v]
    rw [← h1, h2, hu]
  have hP1v_zero : ((P1.eval v : ℤ) : 𝓞 K ⧸ 𝔭) = 0 := by
    have h1 : ((P1.eval v : ℤ) : 𝓞 K ⧸ 𝔭) = Polynomial.aeval (v : 𝓞 K ⧸ 𝔭) P1 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      simp [Polynomial.eval_map]
    rw [h1, hv_cast]
    have h2 : Polynomial.aeval (Ideal.Quotient.mk 𝔭 α_int) P1 =
        Ideal.Quotient.mk 𝔭 (Polynomial.aeval α_int P1) :=
      Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℤ 𝔭) α_int P1
    rw [h2, hα_int_aeval, map_zero]
  have hp_dvd_P1v : (p : ℤ) ∣ P1.eval v :=
    (CharP.intCast_eq_zero_iff (𝓞 K ⧸ 𝔭) p (P1.eval v)).mp hP1v_zero
  have hp_ndvd_L : ¬ (p : ℤ) ∣ L := by
    intro hdiv
    have hdivN : p ∣ L.toNat := by
      have hLeq : (L.toNat : ℤ) = L := Int.toNat_of_nonneg hlc.le
      rw [← hLeq] at hdiv
      exact_mod_cast hdiv
    have hle : p ≤ L.toNat := Nat.le_of_dvd (by omega) hdivN
    omega
  have hL_ne0 : (L : ZMod p) ≠ 0 := by
    intro h0
    exact hp_ndvd_L ((ZMod.intCast_zmod_eq_zero_iff_dvd L p).mp h0)
  let xZ : ZMod p := (L : ZMod p)⁻¹ * (v : ZMod p)
  set a2 : ℕ := xZ.val
  have hLa2 : (L * (a2 : ℤ) : ZMod p) = (v : ZMod p) := by
    push_cast
    have ha2_eq : ((a2 : ℕ) : ZMod p) = xZ := ZMod.natCast_zmod_val xZ
    rw [ha2_eq]
    simp [xZ, mul_inv_cancel_left₀ hL_ne0]
  have hmod_La2 : (L * (a2 : ℤ)) ≡ v [ZMOD (p : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ p).mp (by simpa using hLa2)
  have hmod_P1 : P1.eval (L * (a2 : ℤ)) ≡ P1.eval v [ZMOD (p : ℤ)] :=
    poly_eval_modEq P1 hmod_La2
  have hp_dvd_P1a2 : (p : ℤ) ∣ P1.eval (L * (a2 : ℤ)) := by
    rw [← Int.modEq_zero_iff_dvd] at hp_dvd_P1v ⊢
    exact hmod_P1.trans hp_dvd_P1v
  rw [hP1_eval (a2 : ℤ)] at hp_dvd_P1a2
  have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
  have hp_dvd_P0 : (p : ℤ) ∣ P0.eval (a2 : ℤ) := by
    rcases hp_int_prime.dvd_or_dvd hp_dvd_P1a2 with hLpow | hP0
    · exfalso
      exact hp_ndvd_L (hp_int_prime.dvd_of_dvd_pow hLpow)
    · exact hP0
  exact ⟨p, hp_prime, hB_lt, hq_dvd_p, a2, hp_dvd_P0⟩

private lemma conjunct2 :
    ∀ P : ℚ[X], 0 < P.natDegree → 0 < P.leadingCoeff →
      (∀ j : ℕ, ∃ z : ℤ, P.eval (j : ℚ) = (z : ℚ)) →
      ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ n : ℕ,
        P.eval ((a + d * k : ℕ) : ℚ) = (n : ℚ) ∧ 1 < n ∧ ¬ n.Prime ∧
        OMA.S_oeis_a400277.remainder n ≠ 4 := by
  intro P hdeg hlc hint
  set M : ℕ := P.support.lcm (fun i => (P.coeff i).den) with hM_def
  have hM_pos : 0 < M := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [hM_def, Finset.lcm_eq_zero_iff] at h0
    rcases h0 with ⟨i, _, hi⟩
    exact (P.coeff i).den_nz hi
  let P0 : ℤ[X] := ∑ i ∈ P.support,
    Polynomial.monomial i ((P.coeff i).num * ((M / (P.coeff i).den : ℕ) : ℤ))
  have hinjQ : Function.Injective (Int.castRingHom ℚ) := fun a b h => Int.cast_injective h
  have hP0_map : P0.map (Int.castRingHom ℚ) = Polynomial.C (M : ℚ) * P := by
    ext n
    simp only [P0, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_C_mul, eq_intCast]
    by_cases hn : n ∈ P.support
    · rw [Finset.sum_eq_single n]
      · simp only [↓reduceIte, Int.cast_mul, Int.cast_natCast]
        have hdvd : (P.coeff n).den ∣ M := Finset.dvd_lcm hn
        have hden_ne : ((P.coeff n).den : ℚ) ≠ 0 := by exact_mod_cast (P.coeff n).den_nz
        have hmul : ((M / (P.coeff n).den : ℕ) : ℚ) * ((P.coeff n).den : ℚ) = (M : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hrat : (P.coeff n) = ((P.coeff n).num : ℚ) / ((P.coeff n).den : ℚ) :=
          (Rat.num_div_den (P.coeff n)).symm
        conv_rhs => rw [hrat]
        field_simp [hden_ne]
        linear_combination ((P.coeff n).num : ℚ) * hmul
      · intro b _ hbn; simp [hbn]
      · intro h; exact absurd hn h
    · rw [Finset.sum_eq_zero]
      · have h0 : P.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
        simp [h0]
      · intro b hb
        have hbn : b ≠ n := fun h => hn (h ▸ hb)
        simp [hbn]
  have hP0_natDeg : P0.natDegree = P.natDegree := by
    have h1 := Polynomial.natDegree_map_eq_of_injective hinjQ P0
    rw [hP0_map, Polynomial.natDegree_C_mul (by exact_mod_cast hM_pos.ne')] at h1
    exact h1.symm
  have hP0_lc : 0 < P0.leadingCoeff := by
    have h1 : (Int.castRingHom ℚ) P0.leadingCoeff = (P0.map (Int.castRingHom ℚ)).leadingCoeff :=
      (Polynomial.leadingCoeff_map_of_injective hinjQ P0).symm
    rw [hP0_map, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at h1
    have hpos : (0 : ℚ) < (P0.leadingCoeff : ℚ) := by
      change (0 : ℚ) < (Int.castRingHom ℚ) P0.leadingCoeff
      rw [h1]
      exact mul_pos (by exact_mod_cast hM_pos) hlc
    exact_mod_cast hpos
  have hP0_eval : ∀ x : ℕ, ((P0.eval (x : ℤ) : ℤ) : ℚ) = (M : ℚ) * P.eval (x : ℚ) := by
    intro x
    have h1 := congrArg (Polynomial.eval (x : ℚ)) hP0_map
    have h2 := Polynomial.eval_map_apply (Int.castRingHom ℚ) (x : ℤ) (p := P0)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Int.coe_castRingHom] at h1 h2
    rw [← h1]
    exact_mod_cast h2.symm
  let G : ℤ[X] := P0 + Polynomial.C (M : ℤ)
  have hP0_ne : P0 ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hP0_natDeg; omega
  have hG_deg : 0 < G.natDegree := by
    have : G.natDegree = P0.natDegree := Polynomial.natDegree_add_C
    omega
  have hG_lc : 0 < G.leadingCoeff := by
    have hP0_deg_pos : 0 < P0.natDegree := by omega
    have hdeg_lt : (Polynomial.C (M : ℤ)).degree < P0.degree := by
      rw [Polynomial.degree_eq_natDegree hP0_ne]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hP0_deg_pos)
    have : G.leadingCoeff = P0.leadingCoeff :=
      Polynomial.leadingCoeff_add_of_degree_lt' hdeg_lt
    rw [this]; exact hP0_lc
  obtain ⟨q, hq_prime, hq_gt, a1, hq_dvd_a1⟩ := schur_prime_dvd G hG_deg hG_lc (max M 2)
  have hM_lt_q : M < q := lt_of_le_of_lt (le_max_left _ _) hq_gt
  have h2_lt_q : 2 < q := lt_of_le_of_lt (le_max_right _ _) hq_gt
  obtain ⟨p, hp_prime, hp_gt, hq_dvd_p1, a2, hp_dvd_a2⟩ :=
    exists_prime_cong_one_and_dvd P0 (by omega) hP0_lc hq_prime (max M q)
  have hM_lt_p : M < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hq_lt_p : q < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr (by omega)
  let crt := Nat.chineseRemainder hcop_pq a2 a1
  set a0 : ℕ := crt.val
  have ha0_p : a0 ≡ a2 [MOD p] := crt.property.1
  have ha0_q : a0 ≡ a1 [MOD q] := crt.property.2
  obtain ⟨K0, hK0⟩ := poly_int_eventually_gt P0 (by omega) hP0_lc ((M : ℤ) * (p : ℤ))
  set d_step : ℕ := p * q
  have hd_pos : 0 < d_step := mul_pos hp_prime.pos hq_prime.pos
  refine ⟨a0 + d_step * K0, d_step, hd_pos, fun k => ?_⟩
  set x : ℕ := a0 + d_step * K0 + d_step * k
  have hx_ge : K0 ≤ x := by
    have : K0 ≤ d_step * K0 := Nat.le_mul_of_pos_left K0 hd_pos
    omega
  obtain ⟨z, hz⟩ := hint x
  have hP0x_eq : P0.eval (x : ℤ) = (M : ℤ) * z := by
    have hq_eq := hP0_eval x
    rw [hz] at hq_eq
    exact_mod_cast hq_eq
  have hz_gt_p : (p : ℤ) < z := by
    have h1 := hK0 x hx_ge
    rw [hP0x_eq] at h1
    nlinarith
  set n : ℕ := z.toNat
  have hn_eq : (n : ℤ) = z := Int.toNat_of_nonneg (by omega)
  have hp_lt_n : p < n := by omega
  have h1_lt_n : 1 < n := lt_trans hp_prime.one_lt hp_lt_n
  have hx_mod_p : (x : ℤ) ≡ (a2 : ℤ) [ZMOD (p : ℤ)] := by
    have h1 : x ≡ a0 [MOD p] := by
      have : x = a0 + p * (q * K0 + q * k) := by simp only [x, d_step]; ring
      rw [this, Nat.ModEq, Nat.add_mul_mod_self_left]
    exact Int.natCast_modEq_iff.mpr (h1.trans ha0_p)
  have hx_mod_q : (x : ℤ) ≡ (a1 : ℤ) [ZMOD (q : ℤ)] := by
    have h1 : x ≡ a0 [MOD q] := by
      have : x = a0 + q * (p * K0 + p * k) := by simp only [x, d_step]; ring
      rw [this, Nat.ModEq, Nat.add_mul_mod_self_left]
    exact Int.natCast_modEq_iff.mpr (h1.trans ha0_q)
  have hp_dvd_P0x : (p : ℤ) ∣ P0.eval (x : ℤ) := by
    have hm := poly_eval_modEq P0 hx_mod_p
    rw [← Int.modEq_zero_iff_dvd] at hp_dvd_a2 ⊢
    exact hm.trans hp_dvd_a2
  have hq_dvd_Gx : (q : ℤ) ∣ G.eval (x : ℤ) := by
    have hm := poly_eval_modEq G hx_mod_q
    rw [← Int.modEq_zero_iff_dvd] at hq_dvd_a1 ⊢
    exact hm.trans hq_dvd_a1
  have hp_dvd_n : p ∣ n := by
    rw [hP0x_eq, ← hn_eq] at hp_dvd_P0x
    have hdvdN : p ∣ M * n := by exact_mod_cast hp_dvd_P0x
    have hcop_pM : Nat.Coprime p M :=
      hp_prime.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hM_pos hd; omega)
    exact hcop_pM.dvd_of_dvd_mul_left hdvdN
  have hq_dvd_n1 : q ∣ n + 1 := by
    have hGx : G.eval (x : ℤ) = (M : ℤ) * ((n + 1 : ℕ) : ℤ) := by
      simp only [G, Polynomial.eval_add, Polynomial.eval_C, hP0x_eq, ← hn_eq]
      push_cast; ring
    rw [hGx] at hq_dvd_Gx
    have hdvdN : q ∣ M * (n + 1) := by exact_mod_cast hq_dvd_Gx
    have hcop_qM : Nat.Coprime q M :=
      hq_prime.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hM_pos hd; omega)
    exact hcop_qM.dvd_of_dvd_mul_left hdvdN
  have hn_not_prime : ¬ n.Prime := by
    intro hnp
    rcases hnp.eq_one_or_self_of_dvd p hp_dvd_n with h1 | heq
    · exact hp_prime.ne_one h1
    · omega
  have hq_dvd_tot : q ∣ n.totient := by
    have h1 : p.totient ∣ n.totient := Nat.totient_dvd_of_dvd hp_dvd_n
    rw [Nat.totient_prime hp_prime] at h1
    exact dvd_trans hq_dvd_p1 h1
  have hq_dvd_rem : q ∣ OMA.S_oeis_a400277.remainder n := by
    unfold OMA.S_oeis_a400277.remainder
    have hq_sq : q ∣ n.totient ^ 2 := dvd_pow hq_dvd_tot (by norm_num)
    have hdiv := Nat.div_add_mod (n.totient ^ 2) (n + 1)
    have hmul : q ∣ (n + 1) * (n.totient ^ 2 / (n + 1)) := dvd_mul_of_dvd_left hq_dvd_n1 _
    rw [← hdiv] at hq_sq
    exact (Nat.dvd_add_right hmul).mp hq_sq
  have hrem_ne4 : OMA.S_oeis_a400277.remainder n ≠ 4 := by
    intro h4
    rw [h4] at hq_dvd_rem
    have hle : q ≤ 4 := Nat.le_of_dvd (by norm_num) hq_dvd_rem
    have hq3 : q = 3 ∨ q = 4 := by omega
    rcases hq3 with rfl | rfl
    · norm_num at hq_dvd_rem
    · exact absurd hq_prime (by decide)
  refine ⟨n, ?_, h1_lt_n, hn_not_prime, hrem_ne4⟩
  rw [hz, ← hn_eq]
  norm_cast

/-! ### Section 4: Conjunct 1 (Continuous Real Algebraic Branches) -/

namespace AlgebraicBranch

private noncomputable def derivX (P : ℝ[X][Y]) : ℝ[X][Y] :=
  ∑ j ∈ P.support, Polynomial.monomial j (P.coeff j).derivative

private lemma evalEval_eq_sum (P : ℝ[X][Y]) (x y : ℝ) :
    P.evalEval x y = ∑ j ∈ P.support, (P.coeff j).eval x * y ^ j := by
  rw [Polynomial.evalEval]
  conv_lhs => rw [Polynomial.eval_eq_sum (p := P)]
  rw [Polynomial.sum_def, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]

private lemma evalEval_eq_sum_range (P : ℝ[X][Y]) (x y : ℝ) :
    P.evalEval x y = ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).eval x * y ^ j := by
  rw [evalEval_eq_sum]
  apply Finset.sum_subset
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j hj))
  · intro j _ hj
    rw [Polynomial.notMem_support_iff.mp hj, Polynomial.eval_zero, zero_mul]

private lemma evalEval_derivX (P : ℝ[X][Y]) (x y : ℝ) :
    (derivX P).evalEval x y = ∑ j ∈ P.support, (P.coeff j).derivative.eval x * y ^ j := by
  unfold derivX
  rw [Polynomial.evalEval, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Polynomial.eval_monomial]

private lemma evalEval_derivative (P : ℝ[X][Y]) (x y : ℝ) :
    P.derivative.evalEval x y = ∑ j ∈ P.support, (P.coeff j).eval x * ((j : ℝ) * y ^ (j - 1)) := by
  have hder : P.derivative = ∑ j ∈ P.support, Polynomial.monomial (j - 1) ((j : ℝ[X]) * P.coeff j) := by
    conv_lhs => rw [P.as_sum_support]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.derivative_monomial]
    have : Polynomial.monomial (j - 1) (P.coeff j * (j : ℝ[X])) =
        Polynomial.monomial (j - 1) ((j : ℝ[X]) * P.coeff j) := by rw [mul_comm]
    exact this
  rw [hder, Polynomial.evalEval, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Polynomial.eval_monomial, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
  ring

private lemma continuousOn_evalEval (P : ℝ[X][Y]) {s : Set ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x => P.evalEval x (f x)) s := by
  have heq : (fun x => P.evalEval x (f x)) = fun x => ∑ j ∈ P.support, (P.coeff j).eval x * (f x) ^ j := by
    ext x; exact evalEval_eq_sum P x (f x)
  rw [heq]
  exact continuousOn_finsetSum _ fun j _ =>
    ((P.coeff j).continuous.continuousOn).mul (hf.pow j)

private lemma hasDerivAt_evalEval (P : ℝ[X][Y]) {f : ℝ → ℝ} {x f' : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => P.evalEval t (f t))
      ((derivX P).evalEval x (f x) + P.derivative.evalEval x (f x) * f') x := by
  have heq : (fun t => P.evalEval t (f t)) = fun t => ∑ j ∈ P.support, (P.coeff j).eval t * (f t) ^ j := by
    ext t; exact evalEval_eq_sum P t (f t)
  rw [heq, evalEval_derivX, evalEval_derivative, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h1 : HasDerivAt (fun t => (P.coeff j).eval t) ((P.coeff j).derivative.eval x) x :=
    Polynomial.hasDerivAt (P.coeff j) x
  have h2 : HasDerivAt (fun t => (f t) ^ j) ((j : ℝ) * (f x) ^ (j - 1) * f') x :=
    hf.pow j
  have h3 := h1.mul h2
  have hval : (P.coeff j).derivative.eval x * (f x) ^ j + (P.coeff j).eval x * ((j : ℝ) * (f x) ^ (j - 1) * f') =
      (P.coeff j).derivative.eval x * (f x) ^ j + (P.coeff j).eval x * ((j : ℝ) * (f x) ^ (j - 1)) * f' := by
    ring
  rw [← hval]
  exact h3

private lemma poly_real_eventually_ne_zero (p : ℝ[X]) (hp : p ≠ 0) :
    ∀ᶠ x : ℝ in atTop, p.eval x ≠ 0 := by
  classical
  have hfin : (p.roots.toFinset : Set ℝ).Finite := p.roots.toFinset.finite_toSet
  obtain ⟨M, hM⟩ := hfin.bddAbove
  rw [Filter.eventually_atTop]
  refine ⟨M + 1, fun x hx hev => ?_⟩
  have hmem : x ∈ p.roots := (Polynomial.mem_roots hp).mpr hev
  have hle : x ≤ M := hM (Multiset.mem_toFinset.mpr hmem)
  linarith

private lemma poly_real_eventually_abs_ge (p : ℝ[X]) (hp : p ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ R : ℝ, 1 ≤ R ∧ ∀ x : ℝ, R ≤ x → c ≤ |p.eval x| := by
  by_cases hdeg : p.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hp ⊢
    have hc : p.coeff 0 ≠ 0 := by simpa using hp
    refine ⟨|p.coeff 0|, abs_pos.mpr hc, 1, le_rfl, fun x _ => by simp⟩
  · have hdeg_pos : 0 < p.degree := by
      rw [Polynomial.degree_eq_natDegree hp]
      exact_mod_cast (Nat.pos_of_ne_zero hdeg)
    have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    rcases lt_or_gt_of_ne hlc_ne with hneg | hpos
    · have hneg_deg : 0 < (-p).degree := by rwa [Polynomial.degree_neg]
      have hneg_lc : 0 ≤ (-p).leadingCoeff := by rw [Polynomial.leadingCoeff_neg]; linarith
      have htend := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (-p) hneg_deg hneg_lc
      have hev := (Filter.tendsto_atTop.mp htend) 1
      rw [Filter.eventually_atTop] at hev
      obtain ⟨R, hR⟩ := hev
      refine ⟨1, by norm_num, max R 1, le_max_right _ _, fun x hx => ?_⟩
      have h1 : 1 ≤ (-p).eval x := hR x (le_trans (le_max_left _ _) hx)
      rw [Polynomial.eval_neg] at h1
      rw [abs_of_neg (by linarith)]
      linarith
    · have htend := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg p hdeg_pos hpos.le
      have hev := (Filter.tendsto_atTop.mp htend) 1
      rw [Filter.eventually_atTop] at hev
      obtain ⟨R, hR⟩ := hev
      refine ⟨1, by norm_num, max R 1, le_max_right _ _, fun x hx => ?_⟩
      have h1 : 1 ≤ p.eval x := hR x (le_trans (le_max_left _ _) hx)
      rw [abs_of_pos (by linarith)]
      exact h1

private lemma poly_real_abs_le_mul_pow (p : ℝ[X]) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 1 ≤ x → |p.eval x| ≤ M * x ^ p.natDegree := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|,
    Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun x hx => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  calc |∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i|
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * x ^ i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ x by linarith)]
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * x ^ p.natDegree := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) (abs_nonneg _)

/-! #### Clearing denominators in `FractionRing ℝ[X]` -/

private abbrev RF := FractionRing ℝ[X]
private noncomputable abbrev ιRF : ℝ[X] →+* RF := algebraMap ℝ[X] RF
private noncomputable abbrev mapRF : ℝ[X][Y] →+* Polynomial RF := Polynomial.mapRingHom ιRF

private lemma mapRF_injective : Function.Injective mapRF :=
  Polynomial.map_injective ιRF (IsFractionRing.injective ℝ[X] RF)

private lemma clear_denom (R : Polynomial RF) :
    ∃ (c : ℝ[X]) (R0 : ℝ[X][Y]), c ≠ 0 ∧ mapRF R0 = Polynomial.C (ιRF c) * R := by
  classical
  have hcoeff : ∀ i : ℕ, ∃ (a b : ℝ[X]), b ≠ 0 ∧ ιRF b * R.coeff i = ιRF a := by
    intro i
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors ℝ[X]) (R.coeff i)
    refine ⟨a, b.1, nonZeroDivisors.ne_zero b.2, ?_⟩
    simpa [mul_comm, ιRF] using hab
  choose a b hb_ne hab using hcoeff
  let c : ℝ[X] := ∏ i ∈ R.support, b i
  have hc_ne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hb_ne i)
  let R0 : ℝ[X][Y] := ∑ i ∈ R.support,
    Polynomial.monomial i (a i * ∏ j ∈ R.support.erase i, b j)
  refine ⟨c, R0, hc_ne, ?_⟩
  ext n
  simp only [mapRF, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_C_mul,
    R0, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hn : n ∈ R.support
  · rw [Finset.sum_eq_single n]
    · simp only [↓reduceIte, map_mul, map_prod]
      have hprod : c = b n * ∏ j ∈ R.support.erase n, b j :=
        (Finset.mul_prod_erase R.support b hn).symm
      rw [hprod, map_mul, map_prod]
      calc ιRF (a n) * ∏ x ∈ R.support.erase n, ιRF (b x)
          = (ιRF (b n) * R.coeff n) * ∏ x ∈ R.support.erase n, ιRF (b x) := by rw [← hab n]
        _ = ιRF (b n) * (∏ x ∈ R.support.erase n, ιRF (b x)) * R.coeff n := by ring
    · intro j _ hjn; simp [hjn]
    · intro h; exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · have h0 : R.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      simp [h0]
    · intro j hj
      have hjn : j ≠ n := fun h => hn (h ▸ hj)
      simp [hjn]

private lemma bezout_lift {A B : ℝ[X][Y]} (hcop : IsCoprime (mapRF A) (mapRF B)) :
    ∃ (U V : ℝ[X][Y]) (D : ℝ[X]), D ≠ 0 ∧ U * A + V * B = Polynomial.C D := by
  rcases hcop with ⟨u, v, huv⟩
  obtain ⟨c1, U0, hc1, hU0⟩ := clear_denom u
  obtain ⟨c2, V0, hc2, hV0⟩ := clear_denom v
  refine ⟨Polynomial.C c2 * U0, Polynomial.C c1 * V0, c1 * c2, mul_ne_zero hc1 hc2, ?_⟩
  apply mapRF_injective
  simp only [map_add, map_mul, mapRF, Polynomial.coe_mapRingHom, Polynomial.map_C]
  have hU0' : Polynomial.map ιRF U0 = Polynomial.C (ιRF c1) * u := hU0
  have hV0' : Polynomial.map ιRF V0 = Polynomial.C (ιRF c2) * v := hV0
  rw [hU0', hV0']
  have h1 : Polynomial.C (ιRF c2) * (Polynomial.C (ιRF c1) * u) * Polynomial.map ιRF A +
      Polynomial.C (ιRF c1) * (Polynomial.C (ιRF c2) * v) * Polynomial.map ιRF B =
      Polynomial.C (ιRF c1 * ιRF c2) * (u * Polynomial.map ιRF A + v * Polynomial.map ιRF B) := by
    simp only [map_mul]
    ring
  rw [h1, ← map_mul, ← map_mul]
  change Polynomial.C (ιRF (c1 * c2)) * (u * mapRF A + v * mapRF B) = Polynomial.C (ιRF c1 * ιRF c2)
  rw [huv, mul_one, map_mul]

private lemma dvd_lift {A B : ℝ[X][Y]} (hdvd : mapRF A ∣ mapRF B) :
    ∃ (E : ℝ[X]) (W : ℝ[X][Y]), E ≠ 0 ∧ Polynomial.C E * B = W * A := by
  rcases hdvd with ⟨w, hw⟩
  obtain ⟨E, W, hE, hW⟩ := clear_denom w
  refine ⟨E, W, hE, ?_⟩
  apply mapRF_injective
  simp only [map_mul, mapRF, Polynomial.coe_mapRingHom, Polynomial.map_C]
  have hW' : Polynomial.map ιRF W = Polynomial.C (ιRF E) * w := hW
  rw [hW']
  change Polynomial.C (ιRF E) * mapRF B = Polynomial.C (ιRF E) * w * mapRF A
  rw [hw]
  ring

/-! #### Connectedness covering lemma & irreducible factor -/

private lemma exists_mem_of_disjoint_closed_cover {α : Type*} [DecidableEq α]
    (s : Finset α) (Z : α → Set ℝ) (X : Set ℝ)
    (hconn : IsConnected X)
    (hclosed : ∀ a ∈ s, IsClosed (Z a))
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (X ∩ Z a) (X ∩ Z b))
    (hcov : X ⊆ ⋃ a ∈ s, Z a) :
    ∃ a ∈ s, X ⊆ Z a := by
  induction s using Finset.induction_on with
  | empty =>
    exfalso
    obtain ⟨x, hx⟩ := hconn.nonempty
    have := hcov hx
    simp at this
  | @insert a s' ha ih =>
    let U1 : Set ℝ := Z a
    let U2 : Set ℝ := ⋃ b ∈ s', Z b
    have hU1 : IsClosed U1 := hclosed a (Finset.mem_insert_self a s')
    have hU2 : IsClosed U2 := isClosed_biUnion_finset (fun b hb => hclosed b (Finset.mem_insert_of_mem hb))
    have hcov' : X ⊆ U1 ∪ U2 := by
      intro x hx
      have hmem := hcov hx
      simp only [Set.mem_iUnion, Finset.mem_insert] at hmem
      rcases hmem with ⟨c, rfl | hc', hxc⟩
      · exact Or.inl hxc
      · exact Or.inr (Set.mem_biUnion hc' hxc)
    have hdisj' : Disjoint (X ∩ U1) (X ∩ U2) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [Set.mem_inter_iff, U1, U2, Set.mem_iUnion] at hx1 hx2
      rcases hx2.2 with ⟨b, hb, hxb⟩
      have hab : a ≠ b := fun h => ha (h ▸ hb)
      have hd := hdisj a (Finset.mem_insert_self a s') b (Finset.mem_insert_of_mem hb) hab
      exact Set.disjoint_left.mp hd ⟨hx1.1, hx1.2⟩ ⟨hx2.1, hxb⟩
    have hsub : X ⊆ U1 ∨ X ⊆ U2 := by
      have hpre := hconn.isPreconnected
      have hdisj_inter : (X ∩ (U1 ∩ U2)) = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx, hx1, hx2⟩
        exact Set.disjoint_left.mp hdisj' ⟨hx, hx1⟩ ⟨hx, hx2⟩
      by_contra hneither
      push Not at hneither
      rcases hneither with ⟨hnot1, hnot2⟩
      have hne1 : (X ∩ U1).Nonempty := by
        obtain ⟨x, hxX, hxnot2⟩ := Set.not_subset.mp hnot2
        rcases hcov' hxX with hx1 | hx2
        · exact ⟨x, hxX, hx1⟩
        · exact absurd hx2 hxnot2
      have hne2 : (X ∩ U2).Nonempty := by
        obtain ⟨x, hxX, hxnot1⟩ := Set.not_subset.mp hnot1
        rcases hcov' hxX with hx1 | hx2
        · exact absurd hx1 hxnot1
        · exact ⟨x, hxX, hx2⟩
      have hnonempty_inter := isPreconnected_closed_iff.mp hpre U1 U2 hU1 hU2 hcov' hne1 hne2
      rw [hdisj_inter] at hnonempty_inter
      exact Set.not_nonempty_empty hnonempty_inter
    rcases hsub with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s', h1⟩
    · obtain ⟨b, hb, hXb⟩ := ih
        (fun b hb => hclosed b (Finset.mem_insert_of_mem hb))
        (fun b hb c hc hbc => hdisj b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc)
        h2
      exact ⟨b, Finset.mem_insert_of_mem hb, hXb⟩

private lemma exists_irreducible_curve_factor {f : ℝ → ℝ} {T : ℝ}
    (hcurve : OMA.S_oeis_a400277.Branches.Curve f) (hcont : ContinuousOn f (Ici T)) :
    ∃ (Q : ℝ[X][Y]) (R0 : ℝ), T ≤ R0 ∧ Irreducible (mapRF Q) ∧
      ∀ x : ℝ, R0 ≤ x → Q.evalEval x (f x) = 0 := by
  classical
  rcases hcurve with ⟨P, hP_ne, hP_ev⟩
  have hP_map_ne : mapRF P ≠ 0 := fun h => hP_ne (mapRF_injective (by simpa using h))
  let S : Finset (Polynomial RF) := (UniqueFactorizationMonoid.normalizedFactors (mapRF P)).toFinset
  have hclear : ∀ r : Polynomial RF, ∃ (c : ℝ[X]) (R0 : ℝ[X][Y]), c ≠ 0 ∧ mapRF R0 = Polynomial.C (ιRF c) * r :=
    clear_denom
  choose c_of R_of hc_ne hR_eq using hclear
  have hR_irr : ∀ r ∈ S, Irreducible (mapRF (R_of r)) := by
    intro r hr
    have hprime : Prime r := UniqueFactorizationMonoid.prime_of_normalized_factor r (Multiset.mem_toFinset.mp hr)
    rw [hR_eq r]
    have hunit : IsUnit (Polynomial.C (ιRF (c_of r))) :=
      Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (fun h0 => hc_ne r (IsFractionRing.injective ℝ[X] RF (by simpa using h0))))
    exact (associated_unit_mul_left r _ hunit).symm.irreducible hprime.irreducible
  let mult : Polynomial RF → ℕ := fun r => (UniqueFactorizationMonoid.normalizedFactors (mapRF P)).count r
  have hprod_dvd : mapRF P ∣ mapRF (∏ r ∈ S, R_of r ^ mult r) := by
    have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hP_map_ne
    have hprod_S : (UniqueFactorizationMonoid.normalizedFactors (mapRF P)).prod = ∏ r ∈ S, r ^ mult r := by
      rw [Finset.prod_multiset_count]
    have hmap_prod : mapRF (∏ r ∈ S, R_of r ^ mult r) =
        (∏ r ∈ S, Polynomial.C (ιRF (c_of r)) ^ mult r) * (∏ r ∈ S, r ^ mult r) := by
      rw [map_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro r _
      rw [map_pow, hR_eq r, mul_pow]
    rw [hmap_prod, ← hprod_S]
    exact dvd_mul_of_dvd_right hassoc.symm.dvd _
  obtain ⟨E_prod, W_prod, hE_ne, hprod_eq⟩ := dvd_lift hprod_dvd
  have hpair : ∀ r1 ∈ S, ∀ r2 ∈ S, r1 ≠ r2 →
      ∃ (U V : ℝ[X][Y]) (D : ℝ[X]), D ≠ 0 ∧ U * R_of r1 + V * R_of r2 = Polynomial.C D := by
    intro r1 hr1 r2 hr2 hne
    apply bezout_lift
    have hirr1 : Irreducible (mapRF (R_of r1)) := hR_irr r1 hr1
    rw [hirr1.coprime_iff_not_dvd]
    intro hdvd
    have hirr2 : Irreducible (mapRF (R_of r2)) := hR_irr r2 hr2
    have hassoc_R : Associated (mapRF (R_of r1)) (mapRF (R_of r2)) := by
      rcases hdvd with ⟨w, hw⟩
      rcases hirr2.isUnit_or_isUnit hw with hu1 | huw
      · exact absurd hu1 hirr1.not_isUnit
      · exact ⟨huw.unit, hw.symm⟩
    have hu1 : IsUnit (Polynomial.C (ιRF (c_of r1))) :=
      Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (fun h0 => hc_ne r1 (IsFractionRing.injective ℝ[X] RF (by simpa using h0))))
    have hu2 : IsUnit (Polynomial.C (ιRF (c_of r2))) :=
      Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (fun h0 => hc_ne r2 (IsFractionRing.injective ℝ[X] RF (by simpa using h0))))
    have hassoc_r : Associated r1 r2 := by
      have h1 : Associated r1 (mapRF (R_of r1)) := by
        rw [hR_eq r1]; exact (associated_unit_mul_left r1 _ hu1).symm
      have h2 : Associated (mapRF (R_of r2)) r2 := by
        rw [hR_eq r2]; exact associated_unit_mul_left r2 _ hu2
      exact (h1.trans hassoc_R).trans h2
    have hnorm1 : normalize r1 = r1 :=
      UniqueFactorizationMonoid.normalize_normalized_factor r1 (Multiset.mem_toFinset.mp hr1)
    have hnorm2 : normalize r2 = r2 :=
      UniqueFactorizationMonoid.normalize_normalized_factor r2 (Multiset.mem_toFinset.mp hr2)
    have heq : r1 = r2 := by
      rw [← hnorm1, ← hnorm2]
      exact normalize_eq_normalize_iff.mpr ⟨hassoc_r.dvd, hassoc_r.symm.dvd⟩
    exact hne heq
  -- Collect a single threshold R_thresh
  have hE_ev := poly_real_eventually_ne_zero E_prod hE_ne
  have hpair_ev : ∀ᶠ x : ℝ in atTop,
      ∀ r1 ∈ S, ∀ r2 ∈ S, r1 ≠ r2 →
        ¬ ((R_of r1).evalEval x (f x) = 0 ∧ (R_of r2).evalEval x (f x) = 0) := by
    have hfin_all : ∀ r1 ∈ S, ∀ r2 ∈ S, ∀ᶠ x : ℝ in atTop,
        r1 ≠ r2 → ¬ ((R_of r1).evalEval x (f x) = 0 ∧ (R_of r2).evalEval x (f x) = 0) := by
      intro r1 hr1 r2 hr2
      by_cases hne : r1 = r2
      · exact Eventually.of_forall (fun _ h => absurd hne h)
      · obtain ⟨U, V, D, hD_ne, hUV⟩ := hpair r1 hr1 r2 hr2 hne
        filter_upwards [poly_real_eventually_ne_zero D hD_ne] with x hx _ ⟨h1, h2⟩
        have hev := congrArg (fun M => M.evalEval x (f x)) hUV
        simp only [Polynomial.evalEval_add, Polynomial.evalEval_mul, Polynomial.evalEval_C,
          h1, h2, mul_zero, add_zero] at hev
        exact hx hev.symm
    have h1 := Filter.eventually_all_finset S |>.mpr fun r1 hr1 =>
      (Filter.eventually_all_finset S).mpr fun r2 hr2 => hfin_all r1 hr1 r2 hr2
    exact h1
  have hall : ∀ᶠ x : ℝ in atTop,
      T ≤ x ∧ P.evalEval x (f x) = 0 ∧ E_prod.eval x ≠ 0 ∧
      (∀ r1 ∈ S, ∀ r2 ∈ S, r1 ≠ r2 →
        ¬ ((R_of r1).evalEval x (f x) = 0 ∧ (R_of r2).evalEval x (f x) = 0)) := by
    filter_upwards [Filter.eventually_ge_atTop T, hP_ev, hE_ev, hpair_ev] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rw [Filter.eventually_atTop] at hall
  obtain ⟨R0, hR0⟩ := hall
  have hTR0 : T ≤ R0 := (hR0 R0 le_rfl).1
  have hcont_R0 : ContinuousOn f (Ici R0) := hcont.mono (Set.Ici_subset_Ici.mpr hTR0)
  let Z : Polynomial RF → Set ℝ := fun r => Ici R0 ∩ {x : ℝ | (R_of r).evalEval x (f x) = 0}
  have hZ_closed : ∀ r ∈ S, IsClosed (Z r) := by
    intro r _
    have hcg : ContinuousOn (fun x => (R_of r).evalEval x (f x)) (Ici R0) :=
      continuousOn_evalEval (R_of r) hcont_R0
    exact hcg.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have hZ_disj : ∀ r1 ∈ S, ∀ r2 ∈ S, r1 ≠ r2 → Disjoint (Ici R0 ∩ Z r1) (Ici R0 ∩ Z r2) := by
    intro r1 hr1 r2 hr2 hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact (hR0 x hx1.1).2.2.2 r1 hr1 r2 hr2 hne ⟨hx1.2.2, hx2.2.2⟩
  have hZ_cov : Ici R0 ⊆ ⋃ r ∈ S, Z r := by
    intro x hx
    have hprops := hR0 x hx
    have hev := congrArg (fun M => M.evalEval x (f x)) hprod_eq
    simp only [Polynomial.evalEval_mul, Polynomial.evalEval_C, hprops.2.1] at hev
    rw [mul_zero] at hev
    have hprod0 : (∏ r ∈ S, R_of r ^ mult r).evalEval x (f x) = 0 :=
      (mul_eq_zero.mp hev).resolve_left hprops.2.2.1
    have heval_prod : (∏ r ∈ S, R_of r ^ mult r).evalEval x (f x) =
        ∏ r ∈ S, ((R_of r).evalEval x (f x)) ^ mult r := by
      have hev_eq : ∀ M : ℝ[X][Y], M.evalEval x (f x) =
          ((Polynomial.evalRingHom x).comp (Polynomial.evalRingHom (Polynomial.C (f x)))) M :=
        fun _ => rfl
      rw [hev_eq, map_prod]
      apply Finset.prod_congr rfl
      intro r _
      rw [map_pow, ← hev_eq]
    rw [heval_prod, Finset.prod_eq_zero_iff] at hprod0
    obtain ⟨r, hrS, hrpow0⟩ := hprod0
    have hr0 : (R_of r).evalEval x (f x) = 0 := eq_zero_of_pow_eq_zero hrpow0
    exact Set.mem_biUnion hrS ⟨hx, hr0⟩
  obtain ⟨r0, hr0S, hsub⟩ :=
    exists_mem_of_disjoint_closed_cover S Z (Ici R0) isConnected_Ici hZ_closed hZ_disj hZ_cov
  exact ⟨R_of r0, R0, hTR0, hR_irr r0 hr0S, fun x hx => (hsub hx).2⟩

/-! #### Direct implicit differentiation -/

private lemma hasDerivAt_of_evalEval_zero {Q : ℝ[X][Y]} {f : ℝ → ℝ} {R0 x : ℝ}
    (hx : R0 < x)
    (hcont : ContinuousOn f (Ici R0))
    (hzero : ∀ t : ℝ, R0 ≤ t → Q.evalEval t (f t) = 0)
    (hQy_ne : Q.derivative.evalEval x (f x) ≠ 0) :
    HasDerivAt f (-((derivX Q).evalEval x (f x)) / Q.derivative.evalEval x (f x)) x := by
  have hcontAt : ContinuousAt f x := hcont.continuousAt (Ici_mem_nhds hx)
  let B : ℝ → ℝ := fun t =>
    ∑ j ∈ Q.support, (Q.coeff j).eval x * (∑ k ∈ Finset.range j, (f t) ^ k * (f x) ^ (j - 1 - k))
  let Aslope : ℝ → ℝ := fun t =>
    ∑ j ∈ Q.support, (((Q.coeff j).eval t - (Q.coeff j).eval x) / (t - x)) * (f t) ^ j
  have hB_tend : Tendsto B (𝓝 x) (𝓝 (Q.derivative.evalEval x (f x))) := by
    rw [evalEval_derivative]
    apply tendsto_finsetSum
    intro j _
    have hinner : Tendsto (fun t => ∑ k ∈ Finset.range j, (f t) ^ k * (f x) ^ (j - 1 - k))
        (𝓝 x) (𝓝 ((j : ℝ) * (f x) ^ (j - 1))) := by
      have hsum_lim : ∑ k ∈ Finset.range j, (f x) ^ k * (f x) ^ (j - 1 - k) = (j : ℝ) * (f x) ^ (j - 1) := by
        have hterm : ∀ k ∈ Finset.range j, (f x) ^ k * (f x) ^ (j - 1 - k) = (f x) ^ (j - 1) := by
          intro k hk
          rw [Finset.mem_range] at hk
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← hsum_lim]
      apply tendsto_finsetSum
      intro k _
      exact ((hcontAt.tendsto.pow k).mul tendsto_const_nhds)
    exact tendsto_const_nhds.mul hinner
  have hA_tend : Tendsto Aslope (𝓝[≠] x) (𝓝 ((derivX Q).evalEval x (f x))) := by
    rw [evalEval_derivX]
    apply tendsto_finsetSum
    intro j _
    have hderiv_j : Tendsto (fun t => ((Q.coeff j).eval t - (Q.coeff j).eval x) / (t - x))
        (𝓝[≠] x) (𝓝 ((Q.coeff j).derivative.eval x)) := by
      have h1 := (Polynomial.hasDerivAt (Q.coeff j) x).tendsto_slope
      exact h1.congr (fun t => by simp [slope_def_field])
    have hf_nhds : Tendsto (fun t => (f t) ^ j) (𝓝[≠] x) (𝓝 ((f x) ^ j)) :=
      (hcontAt.tendsto.mono_left nhdsWithin_le_nhds).pow j
    exact hderiv_j.mul hf_nhds
  have hB_tend_ne : Tendsto B (𝓝[≠] x) (𝓝 (Q.derivative.evalEval x (f x))) :=
    hB_tend.mono_left nhdsWithin_le_nhds
  have hB_ev_ne : ∀ᶠ t in 𝓝[≠] x, B t ≠ 0 :=
    hB_tend_ne.eventually (isOpen_ne.mem_nhds hQy_ne)
  have hR0_ev : ∀ᶠ t in 𝓝[≠] x, R0 ≤ t :=
    nhdsWithin_le_nhds (Ici_mem_nhds hx)
  have hne_ev : ∀ᶠ t in 𝓝[≠] x, t ≠ x := self_mem_nhdsWithin
  have hslope_eq_ev : ∀ᶠ t in 𝓝[≠] x, slope f x t = - Aslope t / B t := by
    filter_upwards [hR0_ev, hB_ev_ne, hne_ev] with t htR htB htne
    have hQt : Q.evalEval t (f t) = 0 := hzero t htR
    have hQx : Q.evalEval x (f x) = 0 := hzero x hx.le
    have hdiff : Q.evalEval t (f t) - Q.evalEval x (f x) =
        (∑ j ∈ Q.support, ((Q.coeff j).eval t - (Q.coeff j).eval x) * (f t) ^ j) +
        (f t - f x) * B t := by
      rw [evalEval_eq_sum, evalEval_eq_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hgeom : (f t - f x) * ∑ k ∈ Finset.range j, (f t) ^ k * (f x) ^ (j - 1 - k) =
          (f t) ^ j - (f x) ^ j := by
        cases j with
        | zero => simp
        | succ m =>
          have h1 := geom_sum₂_mul (f t) (f x) (m + 1)
          have h2 : ∑ k ∈ Finset.range (m + 1), (f t) ^ k * (f x) ^ (m + 1 - 1 - k) =
              ∑ k ∈ Finset.range (m + 1), (f t) ^ k * (f x) ^ (m - k) := by
            apply Finset.sum_congr rfl; intro k _; rfl
          rw [h2]
          have h3 : (∑ k ∈ Finset.range (m + 1), (f t) ^ k * (f x) ^ (m - k)) * (f t - f x) =
              (f t) ^ (m + 1) - (f x) ^ (m + 1) := by
            simpa [Nat.succ_sub_one] using h1
          linarith
      calc (Q.coeff j).eval t * (f t) ^ j - (Q.coeff j).eval x * (f x) ^ j
          = ((Q.coeff j).eval t - (Q.coeff j).eval x) * (f t) ^ j +
            (Q.coeff j).eval x * ((f t) ^ j - (f x) ^ j) := by ring
        _ = ((Q.coeff j).eval t - (Q.coeff j).eval x) * (f t) ^ j +
            (f t - f x) * ((Q.coeff j).eval x * ∑ k ∈ Finset.range j, (f t) ^ k * (f x) ^ (j - 1 - k)) := by
            rw [← hgeom]; ring
    rw [hQt, hQx, sub_self] at hdiff
    have hsub_ne : t - x ≠ 0 := sub_ne_zero.mpr htne
    have hA_mul : (t - x) * Aslope t =
        ∑ j ∈ Q.support, ((Q.coeff j).eval t - (Q.coeff j).eval x) * (f t) ^ j := by
      simp only [Aslope, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      field_simp [hsub_ne]
    rw [← hA_mul] at hdiff
    rw [slope_def_field]
    field_simp [hsub_ne, htB]
    linarith
  rw [hasDerivAt_iff_tendsto_slope]
  have htend_rhs : Tendsto (fun t => - Aslope t / B t) (𝓝[≠] x)
      (𝓝 (-((derivX Q).evalEval x (f x)) / Q.derivative.evalEval x (f x))) :=
    (hA_tend.neg).div hB_tend_ne hQy_ne
  exact htend_rhs.congr' (hslope_eq_ev.mono fun _ h => h.symm)

/-! #### Forward difference and MVT -/

private def fwdDiff (h : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, g, x => g x
  | n + 1, g, x => fwdDiff h n (fun t => g (t + h) - g t) x

private lemma fwdDiff_int : ∀ (n : ℕ) (g : ℝ → ℝ) (x : ℝ),
    (∀ i ≤ n, ∃ z : ℤ, g (x + (i : ℕ)) = (z : ℝ)) →
    ∃ z : ℤ, fwdDiff 1 n g x = (z : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro g x hg
    simpa [fwdDiff] using hg 0 le_rfl
  | succ n ih =>
    intro g x hg
    apply ih (fun t => g (t + 1) - g t) x
    intro i hi
    obtain ⟨z1, hz1⟩ := hg (i + 1) (by omega)
    obtain ⟨z2, hz2⟩ := hg i (by omega)
    refine ⟨z1 - z2, ?_⟩
    push_cast at hz1 ⊢
    rw [show x + (i : ℝ) + 1 = x + ((i : ℝ) + 1) by ring, hz1, hz2]

private lemma abs_fwdDiff_le : ∀ (n : ℕ) (h : ℝ) (g : ℝ → ℝ) (x M : ℝ),
    0 ≤ M → (∀ i ≤ n, |g (x + (i : ℕ) * h)| ≤ M) →
    |fwdDiff h n g x| ≤ (2 : ℝ) ^ n * M := by
  intro n
  induction n with
  | zero =>
    intro h g x M _ hg
    simpa [fwdDiff] using hg 0 le_rfl
  | succ n ih =>
    intro h g x M hM hg
    have h1 := ih h (fun t => g (t + h) - g t) x (2 * M) (by linarith) (fun i hi => by
      have ha := hg (i + 1) (by omega)
      have hb := hg i (by omega)
      have heq : x + (i : ℕ) * h + h = x + ((i + 1 : ℕ) : ℝ) * h := by push_cast; ring
      rw [heq]
      calc |g (x + ((i + 1 : ℕ) : ℝ) * h) - g (x + (i : ℕ) * h)|
          ≤ |g (x + ((i + 1 : ℕ) : ℝ) * h)| + |g (x + (i : ℕ) * h)| := abs_sub _ _
        _ ≤ M + M := add_le_add ha hb
        _ = 2 * M := by ring)
    calc |fwdDiff h (n + 1) g x|
        ≤ (2 : ℝ) ^ n * (2 * M) := h1
      _ = (2 : ℝ) ^ (n + 1) * M := by rw [pow_succ]; ring

private lemma fwdDiff_eq_mul_der : ∀ (n : ℕ) (g : ℕ → ℝ → ℝ) (R0 x h : ℝ),
    R0 < x → 0 < h →
    (∀ m : ℕ, ∀ t : ℝ, R0 < t → HasDerivAt (g m) (g (m + 1) t) t) →
    ∃ ξ ∈ Icc x (x + (n : ℝ) * h), fwdDiff h n (g 0) x = h ^ n * g n ξ := by
  intro n
  induction n with
  | zero =>
    intro g R0 x h _ _ _
    refine ⟨x, ⟨le_rfl, by simp⟩, by simp [fwdDiff]⟩
  | succ n ih =>
    intro g R0 x h hx hh hder
    let g' : ℕ → ℝ → ℝ := fun m t => g m (t + h) - g m t
    have hder' : ∀ m : ℕ, ∀ t : ℝ, R0 < t → HasDerivAt (g' m) (g' (m + 1) t) t := by
      intro m t ht
      have h1 : HasDerivAt (fun s => g m (s + h)) (g (m + 1) (t + h)) t := by
        have hcomp := HasDerivAt.comp t (hder m (t + h) (by linarith)) ((hasDerivAt_id t).add_const h)
        simpa [Function.comp_def] using hcomp
      exact h1.sub (hder m t ht)
    obtain ⟨ξ, hξ, hval⟩ := ih g' R0 x h hx hh hder'
    have hcont_seg : ContinuousOn (g n) (Icc ξ (ξ + h)) :=
      fun t ht => (hder n t (by linarith [hξ.1, ht.1])).continuousAt.continuousWithinAt
    have hdiff_seg : ∀ t ∈ Ioo ξ (ξ + h), HasDerivAt (g n) (g (n + 1) t) t :=
      fun t ht => hder n t (by linarith [hξ.1, ht.1])
    obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (g n) (g (n + 1)) (by linarith) hcont_seg hdiff_seg
    have hsub : g n (ξ + h) - g n ξ = h * g (n + 1) η := by
      have : (g n (ξ + h) - g n ξ) / ((ξ + h) - ξ) = g (n + 1) η := hslope.symm
      rw [show (ξ + h) - ξ = h by ring] at this
      have hmul := (div_eq_iff hh.ne').mp this
      linarith
    refine ⟨η, ⟨by linarith [hξ.1, hη.1], by push_cast; linarith [hξ.2, hη.2]⟩, ?_⟩
    change fwdDiff h n (g' 0) x = h ^ (n + 1) * g (n + 1) η
    rw [hval]
    change h ^ n * (g n (ξ + h) - g n ξ) = h ^ (n + 1) * g (n + 1) η
    rw [hsub, pow_succ]
    ring

private lemma const_sign_of_continuousOn_ne_zero {g : ℝ → ℝ} {R : ℝ}
    (hcont : ContinuousOn g (Ici R)) (hne : ∀ x : ℝ, R ≤ x → g x ≠ 0) :
    (∀ x : ℝ, R ≤ x → 0 < g x) ∨ (∀ x : ℝ, R ≤ x → g x < 0) := by
  rcases lt_or_gt_of_ne (hne R le_rfl) with hneg | hpos
  · right
    intro x hx
    by_contra hge
    push Not at hge
    have hgt : 0 < g x := lt_of_le_of_ne hge (hne x hx).symm
    have hmem : (0 : ℝ) ∈ Icc (g R) (g x) := ⟨hneg.le, hgt.le⟩
    have hseg : ContinuousOn g (Icc R x) := hcont.mono (fun t ht => ht.1)
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hx hseg hmem
    exact hne c hc.1 hc0
  · left
    intro x hx
    by_contra hle
    push Not at hle
    have hlt : g x < 0 := lt_of_le_of_ne hle (hne x hx)
    have hmem : (0 : ℝ) ∈ Icc (g x) (g R) := ⟨hlt.le, hpos.le⟩
    have hseg : ContinuousOn g (Icc R x) := hcont.mono (fun t ht => ht.1)
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hx hseg hmem
    exact hne c hc.1 hc0

/-! #### Discrete antiderivative & polynomial reconstruction -/

private lemma exists_discrete_antideriv : ∀ (d : ℕ) (Q : ℚ[X]),
    Q.natDegree ≤ d → ∃ R : ℚ[X], R.comp (Polynomial.X + 1) - R = Q := by
  intro d
  induction d with
  | zero =>
    intro Q hdeg
    have hQ : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    refine ⟨Polynomial.C (Q.coeff 0) * Polynomial.X, ?_⟩
    rw [hQ]
    simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    ring
  | succ d ih =>
    intro Q hdeg
    by_cases hle : Q.natDegree ≤ d
    · exact ih Q hle
    · have hdeq : Q.natDegree = d + 1 := by omega
      set c := Q.leadingCoeff
      let R0 : ℚ[X] := Polynomial.C (c / ((d + 2 : ℕ) : ℚ)) * Polynomial.X ^ (d + 2)
      let ΔR0 : ℚ[X] := R0.comp (Polynomial.X + 1) - R0
      have hΔ_coeff : ∀ k : ℕ, d + 1 ≤ k → ΔR0.coeff k = if k = d + 1 then c else 0 := by
        intro k hk
        have h1 : ΔR0 = Polynomial.C (c / ((d + 2 : ℕ) : ℚ)) * ((Polynomial.X + 1) ^ (d + 2) - Polynomial.X ^ (d + 2)) := by
          simp [ΔR0, R0, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
          ring
        have hbin : (Polynomial.X + 1 : ℚ[X]) ^ (d + 2) - Polynomial.X ^ (d + 2) =
            ∑ i ∈ Finset.range (d + 2), Polynomial.C ((Nat.choose (d + 2) i : ℚ)) * Polynomial.X ^ i := by
          rw [add_pow, Finset.sum_range_succ]
          simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_comm]
          simp
        rw [h1, hbin, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
        split_ifs with hkd
        · subst hkd
          rw [Finset.sum_eq_single (d + 1)]
          · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
            have hch : Nat.choose (d + 2) (d + 1) = d + 2 := Nat.choose_succ_self_right (d + 1)
            rw [hch]
            have hne : ((d + 2 : ℕ) : ℚ) ≠ 0 := by positivity
            field_simp [hne]
          · intro b _ hbn
            simp [Polynomial.coeff_X_pow, hbn.symm]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · rw [Finset.sum_eq_zero]
          · ring
          · intro b hb
            rw [Finset.mem_range] at hb
            have hbk : k ≠ b := by omega
            simp [Polynomial.coeff_X_pow, hbk]
      have hQ'_deg : (Q - ΔR0).natDegree ≤ d := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk
        rw [Polynomial.coeff_sub, hΔ_coeff k (by omega)]
        by_cases hkd : k = d + 1
        · subst hkd
          simp only [↓reduceIte]
          have : Q.coeff (d + 1) = c := by rw [← hdeq]; rfl
          rw [this, sub_self]
        · simp only [hkd, ↓reduceIte, sub_zero]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      obtain ⟨R1, hR1⟩ := ih (Q - ΔR0) hQ'_deg
      refine ⟨R0 + R1, ?_⟩
      have : (R0 + R1).comp (Polynomial.X + 1) - (R0 + R1) = ΔR0 + (R1.comp (Polynomial.X + 1) - R1) := by
        simp only [ΔR0, Polynomial.add_comp]; ring
      rw [this, hR1]
      ring

private lemma poly_of_fwdDiff_eq_zero : ∀ (n : ℕ) (g : ℝ → ℝ),
    (∀ k : ℕ, ∃ z : ℤ, g k = (z : ℝ)) →
    (∀ k : ℕ, fwdDiff 1 n g k = 0) →
    ∃ P : ℚ[X], ∀ k : ℕ, ((P.eval (k : ℚ) : ℚ) : ℝ) = g k := by
  intro n
  induction n with
  | zero =>
    intro g _ h0
    refine ⟨0, fun k => ?_⟩
    simpa [fwdDiff] using (h0 k).symm
  | succ n ih =>
    intro g hg_int h0
    let g' : ℝ → ℝ := fun t => g (t + 1) - g t
    have hg'_int : ∀ k : ℕ, ∃ z : ℤ, g' k = (z : ℝ) := by
      intro k
      obtain ⟨z1, hz1⟩ := hg_int (k + 1)
      obtain ⟨z2, hz2⟩ := hg_int k
      refine ⟨z1 - z2, ?_⟩
      simp only [g']
      push_cast at hz1 ⊢
      rw [hz1, hz2]
    have hg'_zero : ∀ k : ℕ, fwdDiff 1 n g' k = 0 := h0
    obtain ⟨Q, hQ⟩ := ih g' hg'_int hg'_zero
    obtain ⟨R, hR⟩ := exists_discrete_antideriv Q.natDegree Q le_rfl
    obtain ⟨z0, hz0⟩ := hg_int 0
    let P : ℚ[X] := R + Polynomial.C ((z0 : ℚ) - R.eval 0)
    refine ⟨P, fun k => ?_⟩
    induction k with
    | zero =>
      have hP0 : P.eval (0 : ℚ) = (z0 : ℚ) := by
        simp [P]
      rw [Nat.cast_zero, hP0, Rat.cast_intCast]
      exact hz0.symm
    | succ k ihk =>
      have hstep : P.eval ((k + 1 : ℕ) : ℚ) - P.eval (k : ℚ) = Q.eval (k : ℚ) := by
        have h1 := congrArg (Polynomial.eval (k : ℚ)) hR
        simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one] at h1
        simp only [P, Polynomial.eval_add, Polynomial.eval_C, Nat.cast_add, Nat.cast_one]
        linarith
      have hstepR : ((P.eval ((k + 1 : ℕ) : ℚ) : ℚ) : ℝ) - ((P.eval (k : ℚ) : ℚ) : ℝ) = ((Q.eval (k : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast hstep
      have hQk : ((Q.eval (k : ℚ) : ℚ) : ℝ) = g ((k + 1 : ℕ) : ℝ) - g (k : ℝ) := by
        have := hQ k
        simpa [g', Nat.cast_add, Nat.cast_one] using this
      linarith

end AlgebraicBranch

open AlgebraicBranch in
private lemma conjunct1 :
    ∀ f : ℝ → ℝ, OMA.S_oeis_a400277.Branches.Curve f → ∀ T : ℝ, ContinuousOn f (Ici T) →
      (∀ᶠ j : ℕ in atTop, ∃ z : ℤ, f j = (z : ℝ)) →
      (∀ b M : ℕ, ∃ j ≥ M, (b : ℝ) < f (j : ℕ)) →
      ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ n : ℕ,
        f ((a + d * k : ℕ) : ℝ) = (n : ℝ) ∧ 1 < n ∧ ¬ n.Prime ∧
        OMA.S_oeis_a400277.remainder n ≠ 4 := by
  intro f hcurve T hcont hint hunb
  -- Step 1: Irreducible curve factor Q
  obtain ⟨Q, R_c, hTR_c, hQ_irr, hQ_zero⟩ := exists_irreducible_curve_factor hcurve hcont
  have hQ_ne : Q ≠ 0 := fun h0 => hQ_irr.ne_zero (by rw [h0, map_zero])
  have hQ_deg_pos : 0 < Q.natDegree := by
    by_contra h0
    have hdeg0 : Q.natDegree = 0 := by omega
    have hmap_deg : (mapRF Q).natDegree = 0 := by
      rw [mapRF, Polynomial.coe_mapRingHom,
        Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective ℝ[X] RF), hdeg0]
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hmap_deg
    have hne : (mapRF Q).coeff 0 ≠ 0 := by
      intro hc0; apply hQ_irr.ne_zero; rw [hC, hc0, map_zero]
    exact hQ_irr.not_isUnit (by rw [hC]; exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hne))
  -- Step 2: Bezout U * Q + V * Q_Y = C D
  have hQ_sep : IsCoprime (mapRF Q) (mapRF Q.derivative) := by
    rw [hQ_irr.coprime_iff_not_dvd]
    intro hdvd
    have hder_eq : mapRF Q.derivative = (mapRF Q).derivative := by
      simp [mapRF, Polynomial.derivative_map]
    rw [hder_eq] at hdvd
    have hmap_deg : (mapRF Q).natDegree = Q.natDegree := by
      rw [mapRF, Polynomial.coe_mapRingHom,
        Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective ℝ[X] RF)]
    have hder_ne : (mapRF Q).derivative ≠ 0 := by
      have hchar : CharZero RF := IsFractionRing.charZero ℝ[X]
      intro h0
      have hle := Polynomial.derivative_eq_zero.mp h0
      omega
    have hle := Polynomial.natDegree_le_of_dvd hdvd hder_ne
    have hlt := Polynomial.natDegree_derivative_lt (by omega : (mapRF Q).natDegree ≠ 0)
    omega
  obtain ⟨U, V, D, hD_ne, hBez⟩ := bezout_lift hQ_sep
  obtain ⟨R_D, hR_D⟩ := Filter.eventually_atTop.mp (poly_real_eventually_ne_zero D hD_ne)
  set R0 := max R_c R_D
  have hTR0 : T ≤ R0 := le_trans hTR_c (le_max_left _ _)
  have hcont_R0 : ContinuousOn f (Ici R0) := hcont.mono (Set.Ici_subset_Ici.mpr hTR0)
  have hQ_zero_R0 : ∀ t : ℝ, R0 ≤ t → Q.evalEval t (f t) = 0 :=
    fun t ht => hQ_zero t (le_trans (le_max_left _ _) ht)
  have hD_ne_R0 : ∀ t : ℝ, R0 ≤ t → D.eval t ≠ 0 :=
    fun t ht => hR_D t (le_trans (le_max_right _ _) ht)
  have hQy_ne_R0 : ∀ t : ℝ, R0 ≤ t → Q.derivative.evalEval t (f t) ≠ 0 := by
    intro t ht h0
    have hev := congrArg (fun M => M.evalEval t (f t)) hBez
    simp only [Polynomial.evalEval_add, Polynomial.evalEval_mul, Polynomial.evalEval_C,
      hQ_zero_R0 t ht, h0, mul_zero, add_zero] at hev
    exact hD_ne_R0 t ht hev.symm
  -- Step 3: Derivative sequence H m and f_der m
  let H : ℕ → ℝ[X][Y] := Nat.rec
    Polynomial.X
    (fun m Hm =>
      derivX Hm * Polynomial.C D +
      Hm.derivative * (-(derivX Q * V)) -
      Polynomial.C ((m : ℝ[X]) * D.derivative) * Hm)
  let f_der : ℕ → ℝ → ℝ := fun m x => (H m).evalEval x (f x) / (D.eval x) ^ m
  have hf_der0 : f_der 0 = f := by
    ext x
    simp [f_der, H]
  have hf_hasDeriv : ∀ x : ℝ, R0 < x →
      HasDerivAt f ((-(derivX Q * V)).evalEval x (f x) / D.eval x) x := by
    intro x hx
    have h1 := hasDerivAt_of_evalEval_zero hx hcont_R0 hQ_zero_R0 (hQy_ne_R0 x hx.le)
    have hEq : -((derivX Q).evalEval x (f x)) / Q.derivative.evalEval x (f x) =
        (-(derivX Q * V)).evalEval x (f x) / D.eval x := by
      have hev := congrArg (fun M => M.evalEval x (f x)) hBez
      simp only [Polynomial.evalEval_add, Polynomial.evalEval_mul, Polynomial.evalEval_C,
        hQ_zero_R0 x hx.le, mul_zero, zero_add] at hev
      have hDne := hD_ne_R0 x hx.le
      have hQyne := hQy_ne_R0 x hx.le
      simp only [Polynomial.evalEval_neg, Polynomial.evalEval_mul]
      field_simp [hDne, hQyne]
      linear_combination (derivX Q).evalEval x (f x) * hev
    rwa [hEq] at h1
  have hf_der_step : ∀ m : ℕ, ∀ x : ℝ, R0 < x → HasDerivAt (f_der m) (f_der (m + 1) x) x := by
    intro m x hx
    have hf' := hf_hasDeriv x hx
    have hnum := hasDerivAt_evalEval (H m) hf'
    have hden : HasDerivAt (fun t => (D.eval t) ^ m) ((m : ℝ) * (D.eval x) ^ (m - 1) * D.derivative.eval x) x :=
      (Polynomial.hasDerivAt D x).pow m
    have hDne := hD_ne_R0 x hx.le
    have hpow_ne : (D.eval x) ^ m ≠ 0 := pow_ne_zero m hDne
    have hdiv := hnum.div hden hpow_ne
    have hH_succ : H (m + 1) =
        derivX (H m) * Polynomial.C D +
        (H m).derivative * (-(derivX Q * V)) -
        Polynomial.C ((m : ℝ[X]) * D.derivative) * H m := rfl
    have heq_der : f_der (m + 1) x =
        (((derivX (H m)).evalEval x (f x) +
            (H m).derivative.evalEval x (f x) * ((-(derivX Q * V)).evalEval x (f x) / D.eval x)) *
          (D.eval x) ^ m -
          (H m).evalEval x (f x) * ((m : ℝ) * (D.eval x) ^ (m - 1) * D.derivative.eval x)) /
        ((D.eval x) ^ m) ^ 2 := by
      change (H (m + 1)).evalEval x (f x) / (D.eval x) ^ (m + 1) = _
      rw [hH_succ]
      simp only [Polynomial.evalEval_sub, Polynomial.evalEval_add, Polynomial.evalEval_mul,
        Polynomial.evalEval_C, Polynomial.eval_mul, Polynomial.eval_natCast]
      cases m with
      | zero =>
        simp only [pow_zero, Nat.cast_zero, zero_mul, sub_zero, mul_zero]
        field_simp [hDne]
        ring
      | succ k =>
        have hpow_ne' : (D.eval x) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hDne
        have hpow_k : (D.eval x) ^ k ≠ 0 := pow_ne_zero k hDne
        simp only [Nat.add_sub_cancel]
        field_simp [hDne, hpow_ne', hpow_k]
        ring
    rw [heq_der]
    exact hdiv
  have hf_der_cont : ∀ m : ℕ, ContinuousOn (f_der m) (Ici R0) := by
    intro m
    exact (continuousOn_evalEval (H m) hcont_R0).div
      ((D.continuous.continuousOn.pow m))
      (fun x hx => pow_ne_zero m (hD_ne_R0 x hx))
  -- Step 4: Cauchy root bound |f x| ≤ C * x ^ K
  set dQ := Q.natDegree
  have hdQ_pos : 1 ≤ dQ := hQ_deg_pos
  have hQ_lc_ne : Q.coeff dQ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
  obtain ⟨c_lead, hc_lead_pos, R_lead, hR_lead_ge1, hR_lead⟩ := poly_real_eventually_abs_ge (Q.coeff dQ) hQ_lc_ne
  set K : ℕ := Q.support.sup (fun j => (Q.coeff j).natDegree)
  have hcoeff_bound : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 1 ≤ x → |(Q.coeff j).eval x| ≤ M * x ^ K := by
    intro j
    by_cases hj : j ∈ Q.support
    · obtain ⟨M, hM0, hM⟩ := poly_real_abs_le_mul_pow (Q.coeff j)
      refine ⟨M, hM0, fun x hx => ?_⟩
      have hdeg_le : (Q.coeff j).natDegree ≤ K := Finset.le_sup (f := fun i => (Q.coeff i).natDegree) hj
      exact le_trans (hM x hx) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hdeg_le) hM0)
    · refine ⟨0, le_rfl, fun x _ => ?_⟩
      rw [Polynomial.notMem_support_iff.mp hj, Polynomial.eval_zero, abs_zero, zero_mul]
  choose M_j hM_j0 hM_j using hcoeff_bound
  set C : ℝ := max 1 ((∑ j ∈ Finset.range dQ, M_j j) / c_lead)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set R1 := max R0 R_lead
  have hR1_ge1 : 1 ≤ R1 := le_trans hR_lead_ge1 (le_max_right _ _)
  have hf_growth : ∀ x : ℝ, R1 ≤ x → |f x| ≤ C * x ^ K := by
    intro x hx
    have hx1 : 1 ≤ x := le_trans hR1_ge1 hx
    have hxR0 : R0 ≤ x := le_trans (le_max_left _ _) hx
    have hxRl : R_lead ≤ x := le_trans (le_max_right _ _) hx
    by_cases hfx1 : |f x| ≤ 1
    · calc |f x| ≤ 1 := hfx1
        _ = 1 * 1 := by ring
        _ ≤ C * x ^ K := mul_le_mul (le_max_left _ _) (one_le_pow₀ hx1) (by norm_num) hC_pos.le
    · push Not at hfx1
      have hfx_pos : 0 < |f x| := by linarith
      have hQ0 : Q.evalEval x (f x) = 0 := hQ_zero_R0 x hxR0
      rw [evalEval_eq_sum_range, Finset.sum_range_succ] at hQ0
      have hlead_eq : (Q.coeff dQ).eval x * (f x) ^ dQ =
          - ∑ j ∈ Finset.range dQ, (Q.coeff j).eval x * (f x) ^ j := by
        linarith
      have hpow_pos : 0 < |f x| ^ (dQ - 1) := pow_pos hfx_pos _
      have habs_lead : |(Q.coeff dQ).eval x| * |f x| ^ dQ ≤
          (∑ j ∈ Finset.range dQ, M_j j) * x ^ K * |f x| ^ (dQ - 1) := by
        calc |(Q.coeff dQ).eval x| * |f x| ^ dQ
            = |(Q.coeff dQ).eval x * (f x) ^ dQ| := by rw [abs_mul, abs_pow]
          _ = |∑ j ∈ Finset.range dQ, (Q.coeff j).eval x * (f x) ^ j| := by rw [hlead_eq, abs_neg]
          _ ≤ ∑ j ∈ Finset.range dQ, |(Q.coeff j).eval x * (f x) ^ j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range dQ, (M_j j * x ^ K) * |f x| ^ (dQ - 1) := by
              apply Finset.sum_le_sum
              intro j hj
              rw [Finset.mem_range] at hj
              rw [abs_mul, abs_pow]
              exact mul_le_mul (hM_j j x hx1) (pow_le_pow_right₀ hfx1.le (by omega))
                (pow_nonneg hfx_pos.le _) (mul_nonneg (hM_j0 j) (pow_nonneg (by linarith) _))
          _ = (∑ j ∈ Finset.range dQ, M_j j) * x ^ K * |f x| ^ (dQ - 1) := by
              rw [Finset.sum_mul, Finset.sum_mul]
      have hpow_split : |f x| ^ dQ = |f x| * |f x| ^ (dQ - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hdQ_pos]
      rw [hpow_split, ← mul_assoc] at habs_lead
      have hcancel : |(Q.coeff dQ).eval x| * |f x| ≤ (∑ j ∈ Finset.range dQ, M_j j) * x ^ K :=
        le_of_mul_le_mul_right habs_lead hpow_pos
      have hclead_le : c_lead * |f x| ≤ (∑ j ∈ Finset.range dQ, M_j j) * x ^ K :=
        le_trans (mul_le_mul_of_nonneg_right (hR_lead x hxRl) hfx_pos.le) hcancel
      have hdiv : |f x| ≤ ((∑ j ∈ Finset.range dQ, M_j j) / c_lead) * x ^ K := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc_lead_pos]
        linarith
      exact le_trans hdiv (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (by linarith) _))
  -- Step 5: Zero-finiteness of f_der m
  have hf_der_dichot : ∀ m : ℕ,
      (∀ᶠ x : ℝ in atTop, f_der m x = 0) ∨ (∀ᶠ x : ℝ in atTop, f_der m x ≠ 0) := by
    intro m
    by_cases hdvd : mapRF Q ∣ mapRF (H m)
    · left
      obtain ⟨E, W, hE_ne, hEW⟩ := dvd_lift hdvd
      filter_upwards [Filter.eventually_ge_atTop R0, poly_real_eventually_ne_zero E hE_ne] with x hxR hxE
      have hev := congrArg (fun M => M.evalEval x (f x)) hEW
      simp only [Polynomial.evalEval_mul, Polynomial.evalEval_C, hQ_zero_R0 x hxR, mul_zero] at hev
      have hHm0 : (H m).evalEval x (f x) = 0 := (mul_eq_zero.mp hev).resolve_left hxE
      simp [f_der, hHm0]
    · right
      have hcop : IsCoprime (mapRF Q) (mapRF (H m)) := hQ_irr.coprime_iff_not_dvd.mpr hdvd
      obtain ⟨U', V', E, hE_ne, hBez'⟩ := bezout_lift hcop
      filter_upwards [Filter.eventually_ge_atTop R0, poly_real_eventually_ne_zero E hE_ne] with x hxR hxE
      have hHm_ne : (H m).evalEval x (f x) ≠ 0 := by
        intro h0
        have hev := congrArg (fun M => M.evalEval x (f x)) hBez'
        simp only [Polynomial.evalEval_add, Polynomial.evalEval_mul, Polynomial.evalEval_C,
          hQ_zero_R0 x hxR, h0, mul_zero, add_zero] at hev
        exact hxE hev.symm
      exact div_ne_zero hHm_ne (pow_ne_zero m (hD_ne_R0 x hxR))
  -- Step 6: No positive lower bound on |f_der (K + 1)|
  set m := K + 1
  have hno_lb : ∀ (ε Rstar : ℝ), 0 < ε → ¬ (∀ x : ℝ, Rstar ≤ x → ε ≤ |f_der m x|) := by
    intro ε Rstar hε hlb
    set Rbase := max (max Rstar (R0 + 1)) (max R1 1)
    have hRbase_gt : R0 < Rbase := by
      have : R0 + 1 ≤ Rbase := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    have hRbase_R1 : R1 ≤ Rbase := le_trans (le_max_left _ _) (le_max_right _ _)
    have hRbase_Rstar : Rstar ≤ Rbase := le_trans (le_max_left _ _) (le_max_left _ _)
    have hRbase_ge1 : 1 ≤ Rbase := le_trans (le_max_right _ _) (le_max_right _ _)
    set Aconst : ℝ := (2 : ℝ) ^ m * C * (Rbase + (m : ℝ)) ^ K
    set h : ℝ := max 1 (Aconst / ε + 1)
    have hh1 : 1 ≤ h := le_max_left _ _
    have hh_pos : 0 < h := by linarith
    obtain ⟨ξ, hξ, hdiff⟩ := fwdDiff_eq_mul_der m f_der R0 Rbase h hRbase_gt hh_pos hf_der_step
    rw [hf_der0] at hdiff
    have hlower : ε * h ^ m ≤ |fwdDiff h m f Rbase| := by
      rw [hdiff, abs_mul, abs_pow, abs_of_pos hh_pos]
      have hξ_star : Rstar ≤ ξ := le_trans hRbase_Rstar hξ.1
      have hεξ : ε ≤ |f_der m ξ| := hlb ξ hξ_star
      calc ε * h ^ m = h ^ m * ε := by ring
        _ ≤ h ^ m * |f_der m ξ| := mul_le_mul_of_nonneg_left hεξ (pow_nonneg hh_pos.le _)
    have hupper : |fwdDiff h m f Rbase| ≤ Aconst * h ^ K := by
      have hbound_pts : ∀ i ≤ m, |f (Rbase + (i : ℕ) * h)| ≤ C * (Rbase + (m : ℝ)) ^ K * h ^ K := by
        intro i hi
        have hpt_ge : R1 ≤ Rbase + (i : ℕ) * h := by
          have : (0 : ℝ) ≤ (i : ℕ) * h := by positivity
          linarith
        have hpt_le : Rbase + (i : ℕ) * h ≤ (Rbase + (m : ℝ)) * h := by
          have hi_le : ((i : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi
          have h1 : Rbase ≤ Rbase * h := le_mul_of_one_le_right (by linarith) hh1
          nlinarith
        have hpt_nonneg : 0 ≤ Rbase + (i : ℕ) * h := by positivity
        calc |f (Rbase + (i : ℕ) * h)|
            ≤ C * (Rbase + (i : ℕ) * h) ^ K := hf_growth _ hpt_ge
          _ ≤ C * ((Rbase + (m : ℝ)) * h) ^ K :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpt_nonneg hpt_le K) hC_pos.le
          _ = C * (Rbase + (m : ℝ)) ^ K * h ^ K := by rw [mul_pow]; ring
      have h2 := abs_fwdDiff_le m h f Rbase (C * (Rbase + (m : ℝ)) ^ K * h ^ K)
        (by positivity) hbound_pts
      calc |fwdDiff h m f Rbase|
          ≤ (2 : ℝ) ^ m * (C * (Rbase + (m : ℝ)) ^ K * h ^ K) := h2
        _ = Aconst * h ^ K := by simp only [Aconst]; ring
    have hlt_h : Aconst / ε < h := by
      have : Aconst / ε + 1 ≤ h := le_max_right _ _
      linarith
    have hcontra : Aconst * h ^ K < ε * h ^ m := by
      have h1 : Aconst < ε * h := by
        have := (div_lt_iff₀ hε).mp hlt_h
        linarith
      have hpow_pos : 0 < h ^ K := pow_pos hh_pos K
      have hm_eq : h ^ m = h * h ^ K := by simp only [m, pow_succ']
      rw [hm_eq, ← mul_assoc]
      exact mul_lt_mul_of_pos_right h1 hpow_pos
    linarith
  -- Step 7: Eventually |f_der m x| < 1
  have hsmall : ∃ N2 : ℕ, ∀ x : ℝ, (N2 : ℝ) ≤ x → |f_der m x| < 1 := by
    rcases hf_der_dichot m with hzm | hnem
    · rw [Filter.eventually_atTop] at hzm
      obtain ⟨R', hR'⟩ := hzm
      obtain ⟨N2, hN2⟩ := exists_nat_gt R'
      refine ⟨N2, fun x hx => ?_⟩
      rw [hR' x (by linarith)]
      norm_num
    · rcases hf_der_dichot (m + 1) with hzm1 | hnem1
      · exfalso
        rw [Filter.eventually_atTop] at hnem hzm1
        obtain ⟨Ra, hRa⟩ := hnem
        obtain ⟨Rb, hRb⟩ := hzm1
        set Rstar := max (max Ra Rb) (R0 + 1)
        have hconst : ∀ x : ℝ, Rstar ≤ x → f_der m x = f_der m Rstar := by
          intro x hx
          rcases eq_or_lt_of_le hx with rfl | hlt
          · rfl
          · have hcont_seg : ContinuousOn (f_der m) (Icc Rstar x) :=
              (hf_der_cont m).mono (fun t ht => by
                have : R0 + 1 ≤ Rstar := le_max_right _ _
                change R0 ≤ t
                linarith [ht.1])
            have hdiff_seg : ∀ t ∈ Ioo Rstar x, HasDerivAt (f_der m) (f_der (m + 1) t) t :=
              fun t ht => hf_der_step m t (by
                have : R0 + 1 ≤ Rstar := le_max_right _ _
                linarith [ht.1])
            obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (f_der m) (f_der (m + 1)) hlt hcont_seg hdiff_seg
            have hc0 : f_der (m + 1) c = 0 := hRb c (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc.1.le)
            rw [hc0] at hslope
            have hne : x - Rstar ≠ 0 := by linarith
            have := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
            linarith
        have hpos_val : 0 < |f_der m Rstar| :=
          abs_pos.mpr (hRa Rstar (le_trans (le_max_left _ _) (le_max_left _ _)))
        exact hno_lb |f_der m Rstar| Rstar hpos_val (fun x hx => by rw [hconst x hx])
      · rw [Filter.eventually_atTop] at hnem hnem1
        obtain ⟨Ra, hRa⟩ := hnem
        obtain ⟨Rb, hRb⟩ := hnem1
        set Rstar := max (max Ra Rb) (R0 + 1)
        have hR0_lt : R0 < Rstar := by
          have : R0 + 1 ≤ Rstar := le_max_right _ _
          linarith
        have hne_m : ∀ x : ℝ, Rstar ≤ x → f_der m x ≠ 0 :=
          fun x hx => hRa x (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx)
        have hne_m1 : ∀ x : ℝ, Rstar ≤ x → f_der (m + 1) x ≠ 0 :=
          fun x hx => hRb x (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx)
        have hsign_m := const_sign_of_continuousOn_ne_zero
          ((hf_der_cont m).mono (Set.Ici_subset_Ici.mpr hR0_lt.le)) hne_m
        have hsign_m1 := const_sign_of_continuousOn_ne_zero
          ((hf_der_cont (m + 1)).mono (Set.Ici_subset_Ici.mpr hR0_lt.le)) hne_m1
        -- Monotonicity of f_der m on Ici Rstar
        have hmono_or_anti :
            (∀ x y : ℝ, Rstar ≤ x → x ≤ y → f_der m x ≤ f_der m y) ∨
            (∀ x y : ℝ, Rstar ≤ x → x ≤ y → f_der m y ≤ f_der m x) := by
          rcases hsign_m1 with hpos1 | hneg1
          · left
            intro x y hx hxy
            rcases eq_or_lt_of_le hxy with rfl | hlt
            · exact le_rfl
            · have hcont_seg : ContinuousOn (f_der m) (Icc x y) :=
                (hf_der_cont m).mono (fun t ht => by change R0 ≤ t; linarith [ht.1])
              have hdiff_seg : ∀ t ∈ Ioo x y, HasDerivAt (f_der m) (f_der (m + 1) t) t :=
                fun t ht => hf_der_step m t (by linarith [ht.1])
              obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (f_der m) (f_der (m + 1)) hlt hcont_seg hdiff_seg
              have hcpos : 0 < f_der (m + 1) c := hpos1 c (by linarith [hc.1])
              have hdiv_pos : 0 < (f_der m y - f_der m x) / (y - x) := by linarith
              have := (div_pos_iff_of_pos_right (by linarith : 0 < y - x)).mp hdiv_pos
              linarith
          · right
            intro x y hx hxy
            rcases eq_or_lt_of_le hxy with rfl | hlt
            · exact le_rfl
            · have hcont_seg : ContinuousOn (f_der m) (Icc x y) :=
                (hf_der_cont m).mono (fun t ht => by change R0 ≤ t; linarith [ht.1])
              have hdiff_seg : ∀ t ∈ Ioo x y, HasDerivAt (f_der m) (f_der (m + 1) t) t :=
                fun t ht => hf_der_step m t (by linarith [ht.1])
              obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (f_der m) (f_der (m + 1)) hlt hcont_seg hdiff_seg
              have hcneg : f_der (m + 1) c < 0 := hneg1 c (by linarith [hc.1])
              have hdiv_neg : (f_der m y - f_der m x) / (y - x) < 0 := by linarith
              have := (div_neg_iff.mp hdiv_neg).resolve_left (fun h => by linarith [h.2])
              linarith
        -- By hno_lb (ε = 1), ∃ x0 ≥ Rstar with |f_der m x0| < 1
        have hex : ∃ x0 : ℝ, Rstar ≤ x0 ∧ |f_der m x0| < 1 := by
          by_contra hall_ge
          push Not at hall_ge
          exact hno_lb 1 Rstar (by norm_num) hall_ge
        obtain ⟨x0, hx0, hx0_lt⟩ := hex
        rcases hsign_m with hpos_m | hneg_m
        · rcases hmono_or_anti with hinc | hdec
          · exfalso
            exact hno_lb (f_der m Rstar) Rstar (hpos_m Rstar le_rfl) (fun x hx => by
              rw [abs_of_pos (hpos_m x hx)]
              exact hinc Rstar x le_rfl hx)
          · obtain ⟨N2, hN2⟩ := exists_nat_gt x0
            refine ⟨N2, fun x hx => ?_⟩
            have hx_ge : x0 ≤ x := by linarith
            rw [abs_of_pos (hpos_m x (le_trans hx0 hx_ge))]
            have hle := hdec x0 x hx0 hx_ge
            rw [abs_of_pos (hpos_m x0 hx0)] at hx0_lt
            linarith
        · rcases hmono_or_anti with hinc | hdec
          · obtain ⟨N2, hN2⟩ := exists_nat_gt x0
            refine ⟨N2, fun x hx => ?_⟩
            have hx_ge : x0 ≤ x := by linarith
            rw [abs_of_neg (hneg_m x (le_trans hx0 hx_ge))]
            have hle := hinc x0 x hx0 hx_ge
            rw [abs_of_neg (hneg_m x0 hx0)] at hx0_lt
            linarith
          · exfalso
            exact hno_lb (- f_der m Rstar) Rstar (by linarith [hneg_m Rstar le_rfl]) (fun x hx => by
              rw [abs_of_neg (hneg_m x hx)]
              linarith [hdec Rstar x le_rfl hx])
  -- Step 8: fwdDiff 1 m f j = 0 for all j ≥ N1, reconstruct P ∈ ℚ[X]
  obtain ⟨N2, hN2⟩ := hsmall
  rw [Filter.eventually_atTop] at hint
  obtain ⟨N3, hN3⟩ := hint
  obtain ⟨N4, hN4⟩ := exists_nat_gt R0
  set N1 := max (max N2 N3) N4
  have hN1_R0 : R0 < (N1 : ℝ) := by
    have : N4 ≤ N1 := le_max_right _ _
    have : (N4 : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast this
    linarith
  have hN1_N2 : N2 ≤ N1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN1_N3 : N3 ≤ N1 := le_trans (le_max_right _ _) (le_max_left _ _)
  let g : ℝ → ℝ := fun t => f ((N1 : ℝ) + t)
  have hg_int : ∀ k : ℕ, ∃ z : ℤ, g k = (z : ℝ) := by
    intro k
    have h1 := hN3 (N1 + k) (by omega)
    simpa [g, Nat.cast_add] using h1
  have hg_diff0 : ∀ k : ℕ, fwdDiff 1 m g k = 0 := by
    intro k
    have hshift : fwdDiff 1 m g k = fwdDiff 1 m f ((N1 : ℝ) + (k : ℝ)) := by
      have hgen : ∀ (n : ℕ) (h1 : ℝ → ℝ) (c x : ℝ),
          fwdDiff 1 n (fun t => h1 (c + t)) x = fwdDiff 1 n h1 (c + x) := by
        intro n
        induction n with
        | zero => intro h1 c x; rfl
        | succ n ih =>
          intro h1 c x
          change fwdDiff 1 n (fun t => h1 (c + (t + 1)) - h1 (c + t)) x =
            fwdDiff 1 n (fun t => h1 (t + 1) - h1 t) (c + x)
          have heq : (fun t => h1 (c + (t + 1)) - h1 (c + t)) =
              (fun t => (fun s => h1 (s + 1) - h1 s) (c + t)) := by
            ext t; simp [add_assoc]
          rw [heq]
          exact ih (fun s => h1 (s + 1) - h1 s) c x
      exact hgen m f (N1 : ℝ) (k : ℝ)
    rw [hshift]
    obtain ⟨ξ, hξ, hval⟩ := fwdDiff_eq_mul_der m f_der R0 ((N1 : ℝ) + (k : ℝ)) 1
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num) hf_der_step
    rw [hf_der0, one_pow, one_mul] at hval
    have hξ_ge : (N2 : ℝ) ≤ ξ := by
      have : (N2 : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast hN1_N2
      linarith [hξ.1, Nat.cast_nonneg (α := ℝ) k]
    have hlt1 : |fwdDiff 1 m f ((N1 : ℝ) + (k : ℝ))| < 1 := by
      rw [hval]
      exact hN2 ξ hξ_ge
    obtain ⟨z, hz⟩ := fwdDiff_int m f ((N1 : ℝ) + (k : ℝ)) (fun i _ => by
      have h1 := hN3 (N1 + k + i) (by omega)
      simpa [Nat.cast_add, add_assoc] using h1)
    rw [hz] at hlt1 ⊢
    have hz_abs : |z| < 1 := by exact_mod_cast hlt1
    have hz_bnd : -1 < z ∧ z < 1 := abs_lt.mp hz_abs
    have hz0 : z = 0 := by omega
    simp [hz0]
  obtain ⟨P, hP_eq⟩ := poly_of_fwdDiff_eq_zero m g hg_int hg_diff0
  have hP_int : ∀ k : ℕ, ∃ z : ℤ, P.eval (k : ℚ) = (z : ℚ) := by
    intro k
    obtain ⟨z, hz⟩ := hg_int k
    refine ⟨z, ?_⟩
    have hR : ((P.eval (k : ℚ) : ℚ) : ℝ) = ((z : ℚ) : ℝ) := by
      rw [hP_eq k, hz]; norm_cast
    exact Rat.cast_injective hR
  have hP_deg : 0 < P.natDegree := by
    by_contra h0
    have hdeg0 : P.natDegree = 0 := by omega
    have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    obtain ⟨b, hb⟩ := exists_nat_gt |(P.coeff 0 : ℝ)|
    obtain ⟨j, hj, hfj⟩ := hunb b N1
    have hval : f (j : ℕ) = (P.coeff 0 : ℝ) := by
      have hj_eq : (j : ℝ) = (N1 : ℝ) + ((j - N1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le hj).symm
      have h1 := hP_eq (j - N1)
      rw [hPC, Polynomial.eval_C] at h1
      simpa [g, ← hj_eq] using h1.symm
    rw [hval] at hfj
    have hle : (P.coeff 0 : ℝ) ≤ |(P.coeff 0 : ℝ)| := le_abs_self _
    linarith
  have hP_lc : 0 < P.leadingCoeff := by
    have hP_ne : P ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
    have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    rcases lt_or_gt_of_ne hlc_ne with hneg | hpos
    · exfalso
      let Q_real : ℝ[X] := (-P).map (Rat.castHom ℝ)
      have hinjR : Function.Injective (Rat.castHom ℝ) := fun a b h => Rat.cast_injective h
      have hneg_ne : -P ≠ 0 := neg_ne_zero.mpr hP_ne
      have hdegR : 0 < Q_real.degree := by
        rw [Polynomial.degree_map_eq_of_injective hinjR, Polynomial.degree_eq_natDegree hneg_ne,
          Polynomial.natDegree_neg]
        exact_mod_cast hP_deg
      have hlcR : 0 ≤ Q_real.leadingCoeff := by
        rw [Polynomial.leadingCoeff_map_of_injective hinjR, Polynomial.leadingCoeff_neg]
        change (0 : ℝ) ≤ ((-P.leadingCoeff : ℚ) : ℝ)
        have : (0 : ℚ) ≤ -P.leadingCoeff := by linarith
        exact_mod_cast this
      have htend := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg Q_real hdegR hlcR).comp
        tendsto_natCast_atTop_atTop
      obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp htend) 1)
      obtain ⟨j, hj, hfj⟩ := hunb 0 (N1 + K0)
      have hk_ge : K0 ≤ j - N1 := by omega
      have h1 : 1 ≤ Q_real.eval ((j - N1 : ℕ) : ℝ) := hK0 (j - N1) hk_ge
      have h2 : Q_real.eval ((j - N1 : ℕ) : ℝ) = - (((P.eval ((j - N1 : ℕ) : ℚ) : ℚ) : ℝ)) := by
        have hmap := Polynomial.eval_map_apply (Rat.castHom ℝ) ((j - N1 : ℕ) : ℚ) (p := -P)
        change ((-P).map (Rat.castHom ℝ)).eval ((Rat.castHom ℝ) ((j - N1 : ℕ) : ℚ)) = _
        rw [hmap]
        simp
      rw [h2, hP_eq (j - N1)] at h1
      have hj_eq : (j : ℝ) = (N1 : ℝ) + ((j - N1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le (by omega : N1 ≤ j)).symm
      have hfj' : (0 : ℝ) < g ((j - N1 : ℕ) : ℝ) := by
        simpa [g, ← hj_eq] using hfj
      linarith
    · exact hpos
  obtain ⟨a', d, hd_pos, hprog⟩ := conjunct2 P hP_deg hP_lc hP_int
  refine ⟨N1 + a', d, hd_pos, fun k => ?_⟩
  obtain ⟨n, hPn, hn1, hnp, hrem⟩ := hprog k
  refine ⟨n, ?_, hn1, hnp, hrem⟩
  have heq : f ((N1 + a' + d * k : ℕ) : ℝ) = g ((a' + d * k : ℕ) : ℝ) := by
    simp only [g]
    congr 1
    push_cast
    ring
  rw [heq, ← hP_eq (a' + d * k), hPn]
  norm_cast

end OMA_A400277

theorem OMA.solution : type_of% @OMA.S_oeis_a400277.main :=
  ⟨OMA_A400277.conjunct1, OMA_A400277.conjunct2, OMA_A400277.conjunct3⟩
