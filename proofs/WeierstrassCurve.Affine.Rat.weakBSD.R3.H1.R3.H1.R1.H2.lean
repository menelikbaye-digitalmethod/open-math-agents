import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1
import Mathlib

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H2:
-- hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1
-- Credit: @meat-daemon-404

/-!
# Absolute convergence of Dirichlet series bounded by d(n) * sqrt(n) for Re(s) > 3/2
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H2

lemma divisorsAntidiagonal_card_eq_divisors_card (n : ℕ) :
    n.divisorsAntidiagonal.card = n.divisors.card := by
  refine Finset.card_bij (fun ab _ ↦ ab.1) (fun ab hab ↦ ?_) (fun a₁ h₁ a₂ h₂ h ↦ ?_)
    (fun d hd ↦ ?_)
  · exact Nat.mem_divisors.mpr ⟨dvd_of_mul_right_eq _ (Nat.mem_divisorsAntidiagonal.mp hab).1,
      (Nat.mem_divisorsAntidiagonal.mp hab).2⟩
  · obtain ⟨h1, hne⟩ := Nat.mem_divisorsAntidiagonal.mp h₁
    obtain ⟨h2, _⟩ := Nat.mem_divisorsAntidiagonal.mp h₂
    have ha1 : a₁.1 ≠ 0 := left_ne_zero_of_mul (h1.symm ▸ hne)
    ext
    · exact h
    · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha1) (by rw [h1, h, h2])
  · obtain ⟨⟨k, hk⟩, hne⟩ := Nat.mem_divisors.mp hd
    exact ⟨(d, k), Nat.mem_divisorsAntidiagonal.mpr ⟨hk.symm, hne⟩, rfl⟩

lemma prime_power_divisor_bound {p k : ℕ} (hp : p.Prime) {ε : ℝ} (hε : 0 < ε) :
    (k : ℝ) + 1 ≤ (1 / (ε * Real.log 2) + 1) * ((p ^ k : ℕ) : ℝ) ^ ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 < ε * Real.log 2 := mul_pos hε hlog2
  have hexp : 1 + (k : ℝ) * (ε * Real.log 2) ≤ Real.exp ((k : ℝ) * (ε * Real.log 2)) :=
    by linarith [Real.add_one_le_exp ((k : ℝ) * (ε * Real.log 2))]
  have h2pow : Real.exp ((k : ℝ) * (ε * Real.log 2)) = ((2 : ℝ) ^ (k : ℝ)) ^ ε := by
    rw [← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    ring_nf
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hrpow : ((2 : ℝ) ^ (k : ℝ)) ^ ε ≤ ((p ^ k : ℕ) : ℝ) ^ ε := by
    rw [Nat.cast_pow]
    refine Real.rpow_le_rpow (by positivity) ?_ (le_of_lt hε)
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) hp2 k
  have hbase : 1 + (k : ℝ) * (ε * Real.log 2) ≤ ((p ^ k : ℕ) : ℝ) ^ ε :=
    hexp.trans (h2pow ▸ hrpow)
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hmul : (k : ℝ) + 1 ≤ (1 / (ε * Real.log 2) + 1) * (1 + (k : ℝ) * (ε * Real.log 2)) := by
    have hdiv : (1 / (ε * Real.log 2)) * ((k : ℝ) * (ε * Real.log 2)) = (k : ℝ) := by
      field_simp [ht.ne']
    nlinarith [div_nonneg zero_le_one (le_of_lt ht)]
  exact hmul.trans (mul_le_mul_of_nonneg_left hbase (by positivity))

lemma prime_power_divisor_large {p k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hp : 2 ^ (1 / ε) ≤ (p : ℝ)) :
    (k : ℝ) + 1 ≤ ((p ^ k : ℕ) : ℝ) ^ ε := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by positivity) hp
  have h2p : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
    have h1 := Real.rpow_le_rpow (by positivity) hp (le_of_lt hε)
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at h1
    exact h1
  have hk2_nat : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have hk2 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast hk2_nat
  refine hk2.trans ?_
  rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (le_of_lt hp_pos),
    mul_comm (k : ℝ) ε, Real.rpow_mul (le_of_lt hp_pos), Real.rpow_natCast]
  exact pow_le_pow_left₀ (by norm_num) h2p k

lemma card_divisorsAntidiagonal_le_const_mul_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisorsAntidiagonal.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let P₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε))
  let C₁ : ℝ := 1 / (ε * Real.log 2) + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₁ : 1 ≤ C₁ := by
    have : 0 ≤ 1 / (ε * Real.log 2) := by positivity
    linarith
  refine ⟨C₁ ^ P₀, by positivity, fun n hn ↦ ?_⟩
  rw [divisorsAntidiagonal_card_eq_divisors_card, Nat.card_divisors hn.ne', Nat.cast_prod]
  let small := n.primeFactors.filter (fun p ↦ p < P₀)
  let large := n.primeFactors.filter (fun p ↦ ¬ p < P₀)
  have hpart : (∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)) =
      (∏ p ∈ small, ((n.factorization p : ℝ) + 1)) *
      (∏ p ∈ large, ((n.factorization p : ℝ) + 1)) :=
    (Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p ↦ p < P₀)
      (fun p ↦ (n.factorization p : ℝ) + 1)).symm
  have hsmall : ∏ p ∈ small, ((n.factorization p : ℝ) + 1) ≤
      ∏ p ∈ small, (C₁ * ((p ^ n.factorization p : ℕ) : ℝ) ^ ε) := by
    refine Finset.prod_le_prod (fun p _ ↦ by positivity) fun p hp ↦ ?_
    exact prime_power_divisor_bound (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) hε
  have hlarge : ∏ p ∈ large, ((n.factorization p : ℝ) + 1) ≤
      ∏ p ∈ large, ((p ^ n.factorization p : ℕ) : ℝ) ^ ε := by
    refine Finset.prod_le_prod (fun p _ ↦ by positivity) fun p hp ↦ ?_
    have hge : P₀ ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
    have hP₀ : (2 : ℝ) ^ (1 / ε) ≤ (P₀ : ℝ) := Nat.le_ceil _
    exact prime_power_divisor_large hε (hP₀.trans (by exact_mod_cast hge))
  have hsmall_prod : (∏ p ∈ small, (C₁ * ((p ^ n.factorization p : ℕ) : ℝ) ^ ε)) =
      C₁ ^ small.card * ∏ p ∈ small, ((p ^ n.factorization p : ℕ) : ℝ) ^ ε := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hsmall_card : small.card ≤ P₀ := by
    calc small.card ≤ (Finset.range P₀).card := Finset.card_le_card fun p hp ↦
          Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      _ = P₀ := Finset.card_range P₀
  have hCpow : C₁ ^ small.card ≤ C₁ ^ P₀ := pow_le_pow_right₀ hC₁ hsmall_card
  have hpow_prod : (∏ p ∈ small, ((p ^ n.factorization p : ℕ) : ℝ) ^ ε) *
      (∏ p ∈ large, ((p ^ n.factorization p : ℕ) : ℝ) ^ ε) = (n : ℝ) ^ ε := by
    rw [Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p ↦ p < P₀)
      (fun p ↦ ((p ^ n.factorization p : ℕ) : ℝ) ^ ε)]
    have hfp := Real.finsetProd_rpow n.primeFactors (fun p ↦ ((p ^ n.factorization p : ℕ) : ℝ))
      (fun p _ ↦ Nat.cast_nonneg _) ε
    refine hfp.trans ?_
    congr 1
    norm_cast
    exact Nat.prod_factorization_pow_eq_self hn.ne'
  push_cast; rw [hpart]
  calc (∏ p ∈ small, ((n.factorization p : ℝ) + 1)) * ∏ p ∈ large, ((n.factorization p : ℝ) + 1)
      ≤ (C₁ ^ small.card * ∏ p ∈ small, ((p ^ n.factorization p : ℕ) : ℝ) ^ ε) *
        (∏ p ∈ large, ((p ^ n.factorization p : ℕ) : ℝ) ^ ε) := by
        refine mul_le_mul (hsmall.trans_eq hsmall_prod) hlarge (Finset.prod_nonneg fun _ _ ↦ by positivity)
          (by positivity)
    _ = C₁ ^ small.card * ((∏ p ∈ small, ((p ^ n.factorization p : ℕ) : ℝ) ^ ε) *
        (∏ p ∈ large, ((p ^ n.factorization p : ℕ) : ℝ) ^ ε)) := by ring
    _ = C₁ ^ small.card * (n : ℝ) ^ ε := by rw [hpow_prod]
    _ ≤ C₁ ^ P₀ * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hCpow (by positivity)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H2

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1.H2 := by
  intro a s hs ha
  let ε : ℝ := (s.re - 3 / 2) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C, hC_nn, hC⟩ :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H2.card_divisorsAntidiagonal_le_const_mul_rpow hε
  refine LSeriesSummable_of_le_const_mul_rpow (x := 3 / 2 + ε) (by dsimp [ε]; linarith) ⟨C, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have h1 := ha n hn_pos
  have h2 := hC n hn_pos
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnrpow : (n : ℝ) ^ ε * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (3 / 2 + ε - 1) := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr hn_pos)]
    congr 1; ring
  calc ‖a n‖
      ≤ (n.divisorsAntidiagonal.card : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := h1
    _ ≤ (C * (n : ℝ) ^ ε) * (n : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hn_nn _)
    _ = C * ((n : ℝ) ^ ε * (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
    _ = C * (n : ℝ) ^ (3 / 2 + ε - 1) := by rw [hnrpow]
