import OMAStatements.S_mo_421688
import Mathlib

open Polynomial

namespace MO421688

open OMA.S_mo_421688

lemma zpow_split {K : Type*} [DivisionRing K] (x : K) (a : ℤ) :
    x ^ a = x ^ a.toNat * (x ^ (-a).toNat)⁻¹ := by
  rcases le_or_gt 0 a with h | h
  · have h1 : (-a).toNat = 0 := by omega
    rw [h1, pow_zero, inv_one, mul_one]
    conv_lhs => rw [← Int.toNat_of_nonneg h]
    rw [zpow_natCast]
  · have h1 : a.toNat = 0 := by omega
    rw [h1, pow_zero, one_mul]
    have : a = -(((-a).toNat : ℕ) : ℤ) := by omega
    conv_lhs => rw [this]
    rw [zpow_neg, zpow_natCast]

lemma eval_prod (m : ℕ) (a : ℕ → ℤ) (ζ : ℂ) :
    aeval ζ (exponentProduct m a) = ∏ k ∈ Finset.range m, (1 + ζ ^ k) ^ (a k).toNat := by
  simp [exponentProduct, map_prod]

theorem final : ∀ (m : ℕ) (a : ℕ → ℤ), 2 ≤ m →
    (∑ k ∈ Finset.range m, a k) = 0 →
    let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / m)
    (∏ k ∈ Finset.range m, (1 + ζ ^ k) ^ a k) = 1 ↔
      (∀ k : ℕ, k < m → 2 * k = m → a k = 0) ∧
      ∀ j : ℕ, j < m.totient → (relationRemainder m a).coeff j = 0 := by
  intro m a hm _ ζ
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (by omega)
  -- which factors vanish
  have hzero : ∀ k, k < m → (1 + ζ ^ k = 0 ↔ 2 * k = m) := by
    intro k hk
    constructor
    · intro h
      have h1 : ζ ^ k = -1 := by linear_combination h
      have h2 : ζ ^ (2 * k) = 1 := by rw [pow_mul', h1]; norm_num
      have hd := (hζ.pow_eq_one_iff_dvd _).1 h2
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0; rw [pow_zero] at h1; norm_num at h1
      · obtain ⟨c, hc⟩ := hd
        have : c = 1 := by
          rcases c with _ | _ | c
          · omega
          · rfl
          · nlinarith
        subst this; omega
    · intro h
      have h2 : ζ ^ k ≠ 1 := fun h' => by
        have := hζ.dvd_of_pow_eq_one k h'
        have := Nat.le_of_dvd (by omega) this
        omega
      have h3 : (ζ ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, h, hζ.pow_eq_one]
      have : (ζ ^ k - 1) * (ζ ^ k + 1) = 0 := by linear_combination h3
      rcases mul_eq_zero.1 this with h4 | h4
      · exact absurd (sub_eq_zero.1 h4) h2
      · linear_combination h4
  -- the polynomial side
  have hΦ : (cyclotomic m ℤ).Monic := cyclotomic.monic m ℤ
  have hrem : (∀ j : ℕ, j < m.totient → (relationRemainder m a).coeff j = 0) ↔
      aeval ζ (exponentProduct m a) = aeval ζ (exponentProduct m (fun k => -a k)) := by
    have hdeg : (relationRemainder m a).degree < m.totient := by
      have := degree_modByMonic_lt
        (exponentProduct m a - exponentProduct m (fun k => -a k)) hΦ
      rwa [degree_cyclotomic] at this
    constructor
    · intro hc
      have h0 : relationRemainder m a = 0 := by
        ext j
        rw [coeff_zero]
        by_cases hj : j < m.totient
        · exact hc j hj
        · apply coeff_eq_zero_of_degree_lt
          exact lt_of_lt_of_le hdeg (by exact_mod_cast not_lt.1 hj)
      unfold relationRemainder at h0
      rw [modByMonic_eq_zero_iff_dvd hΦ] at h0
      obtain ⟨q, hq⟩ := h0
      have := congrArg (aeval ζ) hq
      rw [map_mul, map_sub] at this
      · have hc0 : aeval ζ (cyclotomic m ℤ) = 0 := by
          rw [cyclotomic_eq_minpoly hζ (by omega)]; exact minpoly.aeval ℤ ζ
        rw [hc0, zero_mul] at this
        exact sub_eq_zero.1 this
    · intro h j _
      have h0 : relationRemainder m a = 0 := by
        unfold relationRemainder
        rw [modByMonic_eq_zero_iff_dvd hΦ, cyclotomic_eq_minpoly hζ (by omega)]
        apply minpoly.isIntegrallyClosed_dvd (hζ.isIntegral (by omega))
        rw [map_sub, h, sub_self]
      rw [h0, coeff_zero]
  rw [hrem, eval_prod, eval_prod]
  by_cases hbad : ∃ k, k < m ∧ 2 * k = m ∧ a k ≠ 0
  · obtain ⟨k, hk, h2k, hak⟩ := hbad
    have hprod : (∏ k ∈ Finset.range m, (1 + ζ ^ k) ^ a k) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_range.2 hk)
      rw [(hzero k hk).2 h2k, zero_zpow _ hak]
    rw [hprod]
    simp only [zero_ne_one, false_iff, not_and]
    intro h; exact absurd (h k hk h2k) hak
  · push Not at hbad
    have hgood : ∀ k, k < m → 2 * k = m → a k = 0 := fun k hk h => hbad k hk h
    refine Iff.trans ?_ (and_iff_right hgood).symm
    have hN : (∏ k ∈ Finset.range m, (1 + ζ ^ k) ^ (-a k).toNat) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro k hk
      by_cases h2 : 2 * k = m
      · rw [hgood k (Finset.mem_range.1 hk) h2]; simp
      · exact pow_ne_zero _ (fun h => h2 ((hzero k (Finset.mem_range.1 hk)).1 h))
    rw [Finset.prod_congr rfl (fun k _ => zpow_split (1 + ζ ^ k) (a k)), Finset.prod_mul_distrib,
      Finset.prod_inv_distrib, mul_inv_eq_one₀ hN]

end MO421688

theorem OMA.solution : type_of% @OMA.S_mo_421688.main := MO421688.final
