import OMAStatements.S_mo_508991
import Mathlib

namespace Aux508991
open OMA.S_mo_508991 Filter Asymptotics

lemma count_nonneg (α β : ℝ) (j₁ j₂ j₃ : ℕ) (X : ℝ) : 0 ≤ count α β j₁ j₂ j₃ X := by
  unfold count
  exact Nat.cast_nonneg _

lemma count_le_one (α β : ℝ) (j₁ j₂ j₃ : ℕ) (h : 1 ≤ β * j₃) (X : ℝ)
    (hX : 1 ≤ X) : count α β j₁ j₂ j₃ X ≤ 1 := by
  classical
  have hR : X ≤ (X ^ β) ^ j₃ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
      _ ≤ X ^ (β * j₃) := Real.rpow_le_rpow_of_exponent_le hX h
  have key : ∀ z : ℕ, z ∈ Finset.Icc 1 ⌊X⌋₊ →
      (∃ v ∈ z.divisors, hits z v j₁ (X ^ β) ∧ hits z v j₂ (X ^ β) ∧ hits z v j₃ (X ^ β)) →
      (z : ℝ) = X := by
    intro z hz hv
    obtain ⟨v, hvz, -, -, d, hdz, hd1, -⟩ := hv
    rw [Finset.mem_Icc] at hz
    have hzX : (z : ℝ) ≤ X := (Nat.le_floor_iff (by linarith)).mp hz.2
    have hv1 : (1 : ℝ) ≤ v := by
      exact_mod_cast Nat.pos_of_mem_divisors hvz
    have hdz' : (d : ℝ) ≤ z := by
      exact_mod_cast Nat.divisor_le hdz
    have hRpos : 0 ≤ (X ^ β) ^ j₃ := by linarith
    have h2 : (X ^ β) ^ j₃ ≤ (v : ℝ) * (X ^ β) ^ j₃ := le_mul_of_one_le_left hRpos hv1
    linarith
  unfold count
  simp only
  rw [Nat.cast_le_one]
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  have ha' := (@Finset.mem_filter ℕ _ _ _ a).mp ha
  have hb' := (@Finset.mem_filter ℕ _ _ _ b).mp hb
  have h1 := key a ha'.1 ha'.2.2
  have h2 := key b hb'.1 hb'.2.2
  exact_mod_cast h1.trans h2.symm

lemma exists_divisor_window (R Y : ℝ) (hR : 1 < R) (hYR : Y ≤ R) (j : ℕ) :
    ∀ z : ℕ, 0 < z → (∀ p ∈ z.primeFactors, (p : ℝ) ≤ Y) → R ^ j ≤ (z : ℝ) →
      ∃ d ∈ z.divisors, R ^ j ≤ (d : ℝ) ∧ (d : ℝ) < R ^ (j + 1) := by
  intro z
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    intro hz hs hge
    by_cases hlt : (z : ℝ) < R ^ (j + 1)
    · exact ⟨z, Nat.mem_divisors_self z hz.ne', hge, hlt⟩
    · push Not at hlt
      have hz1 : z ≠ 1 := by
        rintro rfl
        have h1 : (1 : ℝ) < R ^ (j + 1) := one_lt_pow₀ hR (by omega)
        simp at hlt
        linarith
      obtain ⟨p, hp, hpz⟩ := Nat.exists_prime_and_dvd hz1
      obtain ⟨m, rfl⟩ := hpz
      have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hz)
      have hpY : (p : ℝ) ≤ Y :=
        hs p (Nat.mem_primeFactors.mpr ⟨hp, Dvd.intro _ rfl, hz.ne'⟩)
      have hmlt : m < p * m := by nlinarith [hp.two_le]
      have hmge : R ^ j ≤ (m : ℝ) := by
        have h1 : R ^ j * R ≤ (p : ℝ) * m := by
          rw [← pow_succ]
          exact_mod_cast hlt
        have hpR : (p : ℝ) ≤ R := hpY.trans hYR
        have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
        by_contra hc
        push Not at hc
        have h2 := mul_pos hppos (sub_pos.mpr hc)
        have h3 := mul_nonneg (sub_nonneg.mpr hpR) (pow_pos (by linarith : (0 : ℝ) < R) j).le
        nlinarith
      obtain ⟨d, hd, h1, h2⟩ := ih m hmlt hm
        (fun q hq => hs q (Nat.primeFactors_mono (Dvd.intro_left p rfl) hz.ne' hq)) hmge
      exact ⟨d, Nat.mem_divisors.mpr
        ⟨(Nat.mem_divisors.mp hd).1.trans (Dvd.intro_left p rfl), hz.ne'⟩, h1, h2⟩

noncomputable def smoothCount (Y X : ℝ) : ℕ := by
  classical
  exact ((Finset.Icc 1 ⌊X⌋₊).filter fun z : ℕ => ∀ p ∈ z.primeFactors, (p : ℝ) ≤ Y).card

noncomputable def Psi (N : ℕ) (y : ℝ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter fun z : ℕ => ∀ p ∈ z.primeFactors, (p : ℝ) ≤ y).card

noncomputable def primesI (y : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 ⌊y⌋₊).filter fun p : ℕ => p.Prime ∧ y ^ ((1 : ℝ) / 8) < (p : ℝ)

lemma log_factorial_eq (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      ((n.factorial).factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (fun p _ => by simp)
  intro p hp
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hp.1.pos, (hp.1.dvd_factorial).mp hp.2.1⟩, hp.1⟩

lemma lowerL (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n
      ≤ 2 * n * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (Nat.cast_nonneg n) n
    have hpos : (0 : ℝ) < (n : ℝ) ^ n / n.factorial := by positivity
    have h2 := Real.log_le_log hpos h
    rw [Real.log_exp, Real.log_div (by positivity) (by positivity), Real.log_pow] at h2
    linarith
  rw [log_factorial_eq] at h1
  refine h1.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.mem_filter] at hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hv : ((n.factorial).factorization p : ℝ) ≤ 2 * n / p := by
    have h3 := Nat.factorization_factorial_le_div_pred hp.2 n
    have h4 : ((n / (p - 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h5 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.2.one_le]
      simp
    have h6 : (n : ℝ) / ((p : ℝ) - 1) ≤ 2 * n / p := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hp2)]
    have h7 : ((n.factorial).factorization p : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast h3
    rw [h5] at h4
    exact h7.trans (h4.trans h6)
  calc ((n.factorial).factorization p : ℝ) * Real.log p
      ≤ 2 * n / p * Real.log p := mul_le_mul_of_nonneg_right hv hlog
    _ = 2 * n * (Real.log p / p) := by ring

lemma upperL (m : ℕ) (hm : 1 ≤ m) :
    ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, Real.log p / p ≤ 2 * Real.log m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : Real.log (m.factorial : ℝ) ≤ m * Real.log m := by
    have h2 : ((m.factorial : ℕ) : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
    have h3 := Real.log_le_log (by positivity) h2
    rwa [Real.log_pow] at h3
  rw [log_factorial_eq] at h1
  have h2 : (m : ℝ) / 2 * ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, Real.log p / p
      ≤ m * Real.log m := by
    refine le_trans ?_ h1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    have hpp := hp.2
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    have hv : (m : ℝ) / (2 * p) ≤ ((m.factorial).factorization p : ℝ) := by
      have h3 : m / p ≤ (m.factorial).factorization p := by
        rw [Nat.factorization_factorial hpp (by omega : Nat.log p m < Nat.log p m + 2)]
        have h4 := Finset.single_le_sum (f := fun i => m / p ^ i) (fun _ _ => Nat.zero_le _)
          (show 1 ∈ Finset.Ico 1 (Nat.log p m + 2) by simp)
        simpa using h4
      have hq1 : 1 ≤ m / p := Nat.div_pos hp.1.2 hpp.pos
      have hq2 : m < p * (m / p + 1) := Nat.lt_mul_div_succ m hpp.pos
      have hq1' : (1 : ℝ) ≤ ((m / p : ℕ) : ℝ) := by exact_mod_cast hq1
      have hq2' : (m : ℝ) < p * (((m / p : ℕ) : ℝ) + 1) := by exact_mod_cast hq2
      have hq3 : (m : ℝ) / (2 * p) ≤ ((m / p : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hq4 : ((m / p : ℕ) : ℝ) ≤ ((m.factorial).factorization p : ℝ) := by
        exact_mod_cast h3
      exact hq3.trans hq4
    calc (m : ℝ) / 2 * (Real.log p / p) = (m : ℝ) / (2 * p) * Real.log p := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hv hlog
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)] at h2
  have h3 : (m : ℝ) * ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, Real.log p / p
      ≤ m * (2 * Real.log m) := by linarith
  exact le_of_mul_le_mul_left h3 hm0

lemma prime_sum : ∃ y0 : ℝ, ∀ y : ℝ, y0 ≤ y → (1 / 8 : ℝ) ≤ ∑ p ∈ primesI y, (1 : ℝ) / p := by
  classical
  refine ⟨Real.exp 8, fun y hy => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 8) hy
  have hy8 : 8 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hy
  have hy2 : 9 ≤ y := by
    have h := Real.add_one_le_exp (8 : ℝ)
    linarith
  have hw1 : 1 ≤ y ^ ((1 : ℝ) / 8) := Real.one_le_rpow (by linarith) (by norm_num)
  have hn1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using (by linarith : (1 : ℝ) ≤ y))
  have hm1 : 1 ≤ ⌊y ^ ((1 : ℝ) / 8)⌋₊ := Nat.le_floor (by simpa using hw1)
  have hnle : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le hy0.le
  have hngt : y - 1 < ((⌊y⌋₊ : ℕ) : ℝ) := Nat.sub_one_lt_floor y
  have hmle : ((⌊y ^ ((1 : ℝ) / 8)⌋₊ : ℕ) : ℝ) ≤ y ^ ((1 : ℝ) / 8) := Nat.floor_le (by linarith)
  have hlogn : Real.log y - 1 ≤ Real.log ((⌊y⌋₊ : ℕ) : ℝ) := by
    have h1 : y / 2 ≤ ((⌊y⌋₊ : ℕ) : ℝ) := by linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div hy0.ne' (by norm_num)] at h2
    have h3 : Real.log 2 ≤ 1 := by
      have h4 := Real.log_two_lt_d9
      linarith
    linarith
  have hlogm : Real.log ((⌊y ^ ((1 : ℝ) / 8)⌋₊ : ℕ) : ℝ) ≤ Real.log y / 8 := by
    have h1 := Real.log_le_log (by exact_mod_cast hm1) hmle
    rw [Real.log_rpow hy0] at h1
    linarith
  have hL := lowerL ⌊y⌋₊ hn1
  have hU := upperL ⌊y ^ ((1 : ℝ) / 8)⌋₊ hm1
  have hn0 : (0 : ℝ) < ((⌊y⌋₊ : ℕ) : ℝ) := by exact_mod_cast hn1
  have hL' : (Real.log y - 2) / 2
      ≤ ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log p / p := by
    have h1 : ((⌊y⌋₊ : ℕ) : ℝ) * ((Real.log y - 2) / 2 * 2)
        ≤ ((⌊y⌋₊ : ℕ) : ℝ) *
          (2 * ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log p / p) := by
      nlinarith
    have h2 := le_of_mul_le_mul_left h1 hn0
    linarith
  have hsub : (Finset.Icc 1 ⌊y ^ ((1 : ℝ) / 8)⌋₊).filter Nat.Prime
      ⊆ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    refine ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_le_floor ?_)⟩, hp.2⟩
    calc y ^ ((1 : ℝ) / 8) ≤ y ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = y := Real.rpow_one y
  have hI : primesI y = (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime
      \ (Finset.Icc 1 ⌊y ^ ((1 : ℝ) / 8)⌋₊).filter Nat.Prime := by
    ext p
    unfold primesI
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, fun h4 => ?_⟩
      have h5 : (p : ℝ) ≤ y ^ ((1 : ℝ) / 8) := (Nat.le_floor_iff (by linarith)).mp h4.1.2
      linarith
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, ?_⟩
      by_contra h4
      push Not at h4
      exact h3 ⟨⟨h1.1, Nat.le_floor h4⟩, h2⟩
  have hdiff : ∑ p ∈ primesI y, Real.log p / p
      = ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log p / p
        - ∑ p ∈ (Finset.Icc 1 ⌊y ^ ((1 : ℝ) / 8)⌋₊).filter Nat.Prime, Real.log p / p := by
    rw [hI, ← Finset.sum_sdiff hsub]
    ring
  have hlogy : 0 < Real.log y := by linarith
  have hterm : ∀ p ∈ primesI y, Real.log p / p / Real.log y ≤ (1 : ℝ) / p := by
    intro p hp
    rw [hI, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hp
    have hppos : (0 : ℝ) < p := by exact_mod_cast hp.1.2.pos
    have hpy : (p : ℝ) ≤ y := (Nat.le_floor_iff hy0.le).mp hp.1.1.2
    have h1 : Real.log p ≤ Real.log y := Real.log_le_log hppos hpy
    rw [div_div, div_le_div_iff₀ (by positivity) hppos]
    nlinarith
  have hsum : (∑ p ∈ primesI y, Real.log p / p) / Real.log y
      ≤ ∑ p ∈ primesI y, (1 : ℝ) / p := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum hterm
  refine le_trans ?_ hsum
  rw [le_div_iff₀ hlogy, hdiff]
  linarith

/-- Double counting, the map (p, m) to p * m has fibres of size at most k. -/
lemma double_count (y : ℝ) (hy : 1 < y) (k N : ℕ) (hN : (N : ℝ) ≤ y ^ (((k : ℝ) + 1) / 8)) :
    ∑ p ∈ primesI y, Psi (N / p) y ≤ k * Psi N y := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset ℕ, A = (Finset.Icc 1 N).filter
      fun z : ℕ => ∀ p ∈ z.primeFactors, (p : ℝ) ≤ y := ⟨_, rfl⟩
  have hPsi : Psi N y = A.card := by rw [hA]; rfl
  have hmemI : ∀ p ∈ primesI y, p.Prime ∧ y ^ ((1 : ℝ) / 8) < (p : ℝ) ∧ (p : ℝ) ≤ y := by
    intro p hp
    unfold primesI at hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpI, hpp, hpl⟩ := hp
    exact ⟨hpp, hpl, (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hpI).2⟩
  have hstep : ∀ p ∈ primesI y, Psi (N / p) y ≤ (A.filter fun z => p ∣ z).card := by
    intro p hp
    obtain ⟨hpp, hpl, hpy⟩ := hmemI p hp
    unfold Psi
    refine Finset.card_le_card_of_injOn (fun m => p * m) ?_ ?_
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_filter] at hm
      obtain ⟨hmI, hms⟩ := hm
      rw [Finset.mem_Icc] at hmI
      rw [Finset.mem_coe, Finset.mem_filter, hA, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨Nat.mul_pos hpp.pos hmI.1, ?_⟩, ?_⟩, Dvd.intro _ rfl⟩
      · calc p * m ≤ p * (N / p) := Nat.mul_le_mul_left p hmI.2
          _ ≤ N := Nat.mul_div_le N p
      · intro q hq
        rw [Nat.primeFactors_mul hpp.ne_zero (by omega), Finset.mem_union] at hq
        rcases hq with hq | hq
        · rw [hpp.primeFactors, Finset.mem_singleton] at hq
          rw [hq]
          exact hpy
        · exact hms q hq
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left hpp.pos hab
  have hfib : ∀ z ∈ A, ((primesI y).filter fun p => p ∣ z).card ≤ k := by
    intro z hz
    rw [hA, Finset.mem_filter, Finset.mem_Icc] at hz
    obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (primesI y).filter fun p => p ∣ z := ⟨_, rfl⟩
    rw [← hT]
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · rw [hTe]
      simp
    have hTmem : ∀ p ∈ T, p.Prime ∧ y ^ ((1 : ℝ) / 8) < (p : ℝ) ∧ p ∣ z := by
      intro p hp
      rw [hT, Finset.mem_filter] at hp
      exact ⟨(hmemI p hp.1).1, (hmemI p hp.1).2.1, hp.2⟩
    have hdvd : ∏ p ∈ T, p ∣ z :=
      Finset.prod_primes_dvd z (fun p hp => (hTmem p hp).1.prime) (fun p hp => (hTmem p hp).2.2)
    have hle : ∏ p ∈ T, p ≤ z := Nat.le_of_dvd hz.1.1 hdvd
    have hy4 : 0 < y ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos (by linarith) _
    have hlt : ∏ _p ∈ T, y ^ ((1 : ℝ) / 8) < ∏ p ∈ T, (p : ℝ) :=
      Finset.prod_lt_prod_of_nonempty (fun p _ => hy4) (fun p hp => (hTmem p hp).2.1) hTne
    rw [Finset.prod_const] at hlt
    have hle' : (∏ p ∈ T, (p : ℝ)) ≤ N := by
      have h1 : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ N := by exact_mod_cast hle.trans hz.1.2
      push_cast at h1
      exact h1
    have hlt2 : y ^ ((T.card : ℝ) / 8) < y ^ (((k : ℝ) + 1) / 8) := by
      have h2 : (y ^ ((1 : ℝ) / 8)) ^ T.card = y ^ ((T.card : ℝ) / 8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        congr 1
        ring
      rw [← h2]
      exact lt_of_lt_of_le hlt (hle'.trans hN)
    rw [Real.rpow_lt_rpow_left_iff hy] at hlt2
    have h3 : (T.card : ℝ) < (k : ℝ) + 1 := by linarith
    have h4 : T.card < k + 1 := by exact_mod_cast h3
    omega
  calc ∑ p ∈ primesI y, Psi (N / p) y
      ≤ ∑ p ∈ primesI y, (A.filter fun z => p ∣ z).card := Finset.sum_le_sum hstep
    _ = ∑ z ∈ A, ((primesI y).filter fun p => p ∣ z).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ ≤ ∑ _z ∈ A, k := Finset.sum_le_sum hfib
    _ = k * Psi N y := by rw [Finset.sum_const, smul_eq_mul, hPsi, mul_comm]

lemma Psi_small (N : ℕ) (y : ℝ) (h : (N : ℝ) ≤ y) : Psi N y = N := by
  classical
  unfold Psi
  rw [Finset.filter_true_of_mem]
  · simp
  · intro z hz p hp
    have h1 : p ≤ z := Nat.le_of_dvd (Finset.mem_Icc.mp hz).1 (Nat.dvd_of_mem_primeFactors hp)
    have h2 : z ≤ N := (Finset.mem_Icc.mp hz).2
    calc (p : ℝ) ≤ N := by exact_mod_cast h1.trans h2
      _ ≤ y := h

lemma claim (k : ℕ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ y0 : ℝ, 1 < y0 ∧ ∀ y : ℝ, y0 ≤ y →
    ∀ N : ℕ, (N : ℝ) ≤ y ^ ((k : ℝ) / 8) → δ * N ≤ Psi N y := by
  classical
  induction k with
  | zero =>
    refine ⟨1, one_pos, le_rfl, 2, by norm_num, fun y hy N hN => ?_⟩
    have h1 : (N : ℝ) ≤ 1 := by simpa using hN
    have h2 : (1 : ℝ) ≤ y := by linarith
    rw [Psi_small N y (h1.trans h2)]
    simp
  | succ k ih =>
    obtain ⟨δ, hδ, hδ1, y0, hy0, hc⟩ := ih
    obtain ⟨y1, hy1⟩ := prime_sum
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hd1 : δ / (16 * ((k : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    refine ⟨δ / (16 * ((k : ℝ) + 1)), by positivity, hd1, max y0 y1, lt_max_of_lt_left hy0,
      fun y hy N hN => ?_⟩
    have hyy0 : y0 ≤ y := (le_max_left _ _).trans hy
    have hyy1 : y1 ≤ y := (le_max_right _ _).trans hy
    have hy1' : 1 < y := lt_of_lt_of_le hy0 hyy0
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    by_cases hNy : (N : ℝ) ≤ y
    · rw [Psi_small N y hNy]
      nlinarith
    · push Not at hNy
      push_cast at hN
      have hdc := double_count y hy1' k N hN
      have hsplit : y ^ (((k : ℝ) + 1) / 8) = y ^ ((k : ℝ) / 8) * y ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_add (by linarith)]
        congr 1
        ring
      have hterm : ∀ p ∈ primesI y, δ * ((N : ℝ) / (2 * p)) ≤ (Psi (N / p) y : ℝ) := by
        intro p hp
        unfold primesI at hp
        rw [Finset.mem_filter] at hp
        obtain ⟨hpI, hpp, hpl⟩ := hp
        have hpy : (p : ℝ) ≤ y :=
          (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hpI).2
        have hppos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        have hpN : p ≤ N := by exact_mod_cast (hpy.trans hNy.le)
        have hq1 : 1 ≤ N / p := Nat.div_pos hpN hpp.pos
        have hq2 : N < p * (N / p + 1) := Nat.lt_mul_div_succ N hpp.pos
        have hq1' : (1 : ℝ) ≤ ((N / p : ℕ) : ℝ) := by exact_mod_cast hq1
        have hq2' : (N : ℝ) < p * (((N / p : ℕ) : ℝ) + 1) := by exact_mod_cast hq2
        have hq3 : (N : ℝ) / (2 * p) ≤ ((N / p : ℕ) : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        have hq4 : ((N / p : ℕ) : ℝ) ≤ y ^ ((k : ℝ) / 8) := by
          have h5 : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := Nat.cast_div_le
          have h6 : (N : ℝ) / p ≤ y ^ ((k : ℝ) / 8) := by
            rw [div_le_iff₀ hppos]
            have h7 : 0 ≤ y ^ ((k : ℝ) / 8) := Real.rpow_nonneg (by linarith) _
            nlinarith
          exact h5.trans h6
        have h8 := hc y hyy0 (N / p) hq4
        nlinarith
      have hsum : δ * (N : ℝ) / 16 ≤ ∑ p ∈ primesI y, (Psi (N / p) y : ℝ) := by
        calc δ * (N : ℝ) / 16 = δ * N / 2 * (1 / 8) := by ring
          _ ≤ δ * N / 2 * ∑ p ∈ primesI y, (1 : ℝ) / p :=
            mul_le_mul_of_nonneg_left (hy1 y hyy1) (by positivity)
          _ = ∑ p ∈ primesI y, δ * ((N : ℝ) / (2 * p)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
          _ ≤ _ := Finset.sum_le_sum hterm
      have hdc' : ∑ p ∈ primesI y, (Psi (N / p) y : ℝ) ≤ (k : ℝ) * Psi N y := by
        exact_mod_cast hdc
      have hP : (0 : ℝ) ≤ Psi N y := Nat.cast_nonneg _
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith

lemma smooth_density (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ X in atTop, δ * X ≤ (smoothCount (X ^ c) X : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (8 / c)
  obtain ⟨δ, hδ, -, y0, hy0, hcl⟩ := claim k
  refine ⟨δ / 2, by positivity, Eventually.frequently ?_⟩
  have ht : Tendsto (fun X : ℝ => X ^ c) atTop atTop := tendsto_rpow_atTop hc0
  filter_upwards [ht.eventually (eventually_ge_atTop y0), eventually_ge_atTop (2 : ℝ)]
    with X hXy hX2
  have hX0 : 0 < X := by linarith
  have hy1 : 1 < X ^ c := lt_of_lt_of_le hy0 hXy
  have hfl : ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := Nat.floor_le hX0.le
  have hfl2 : X - 1 < ((⌊X⌋₊ : ℕ) : ℝ) := Nat.sub_one_lt_floor X
  have hpow : X ≤ (X ^ c) ^ ((k : ℝ) / 8) := by
    rw [← Real.rpow_mul hX0.le]
    have h1 : 1 ≤ c * ((k : ℝ) / 8) := by
      rw [div_le_iff₀ hc0] at hk
      linarith
    calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
      _ ≤ X ^ (c * ((k : ℝ) / 8)) := Real.rpow_le_rpow_of_exponent_le (by linarith) h1
  have h3 := hcl (X ^ c) hXy ⌊X⌋₊ (hfl.trans hpow)
  have h4 : (smoothCount (X ^ c) X : ℝ) = (Psi ⌊X⌋₊ (X ^ c) : ℝ) := rfl
  rw [h4]
  nlinarith

lemma count_ge (α β : ℝ) (hα1 : α < 1) (hβ0 : 0 < β)
    (j₁ j₂ j₃ : ℕ) (h12 : j₁ < j₂) (h23 : j₂ < j₃) (X : ℝ) (hX : 1 < X) :
    (smoothCount ((X ^ β) ^ α) X : ℝ) ≤ count α β j₁ j₂ j₃ X + (X ^ β) ^ j₃ := by
  classical
  have hR : 1 < X ^ β := Real.one_lt_rpow hX hβ0
  have hYR : (X ^ β) ^ α ≤ X ^ β := by
    calc (X ^ β) ^ α ≤ (X ^ β) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR.le hα1.le
      _ = X ^ β := Real.rpow_one _
  have hT : 0 ≤ (X ^ β) ^ j₃ := by positivity
  unfold smoothCount count
  simp only
  have hsub : (Finset.Icc 1 ⌊X⌋₊).filter
        (fun z : ℕ => ∀ p ∈ z.primeFactors, (p : ℝ) ≤ (X ^ β) ^ α) ⊆
      ((Finset.Icc 1 ⌊X⌋₊).filter fun z =>
        (∀ p : ℕ, p ∈ z.primeFactors → (p : ℝ) ≤ (X ^ β) ^ α) ∧
          ∃ v ∈ z.divisors, hits z v j₁ (X ^ β) ∧ hits z v j₂ (X ^ β) ∧ hits z v j₃ (X ^ β))
        ∪ Finset.Icc 1 ⌊(X ^ β) ^ j₃⌋₊ := by
    intro z hz
    rw [Finset.mem_filter] at hz
    rw [Finset.mem_union]
    by_cases hzT : z ≤ ⌊(X ^ β) ^ j₃⌋₊
    · right
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hz.1).1, hzT⟩
    · left
      push Not at hzT
      have hzge : (X ^ β) ^ j₃ ≤ (z : ℝ) := (Nat.lt_of_floor_lt hzT).le
      have hzpos : 0 < z := (Finset.mem_Icc.mp hz.1).1
      have hw : ∀ j : ℕ, j ≤ j₃ → hits z 1 j (X ^ β) := by
        intro j hj
        have hge : (X ^ β) ^ j ≤ (z : ℝ) := (pow_le_pow_right₀ hR.le hj).trans hzge
        obtain ⟨d, hd, h1, h2⟩ :=
          exists_divisor_window (X ^ β) ((X ^ β) ^ α) hR hYR j z hzpos hz.2 hge
        exact ⟨d, hd, by simpa using h1, by simpa using h2⟩
      rw [Finset.mem_filter]
      exact ⟨hz.1, hz.2, 1, Nat.one_mem_divisors.mpr hzpos.ne', hw j₁ (by omega),
        hw j₂ (by omega), hw j₃ le_rfl⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  have hfl : ((⌊(X ^ β) ^ j₃⌋₊ : ℕ) : ℝ) ≤ (X ^ β) ^ j₃ := Nat.floor_le hT
  have hc2 := (Nat.cast_le (α := ℝ)).mpr hcard
  push_cast at hc2
  linarith

lemma lower (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (j₁ j₂ j₃ : ℕ) (h1 : 0 < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃) (h : β * j₃ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ X in atTop, δ * X ≤ count α β j₁ j₂ j₃ X := by
  obtain ⟨δ, hδ, hf⟩ := smooth_density (β * α) (by positivity) (by nlinarith)
  refine ⟨δ / 2, by positivity, ?_⟩
  have ht : Tendsto (fun X : ℝ => X ^ (β * j₃ - 1)) atTop (nhds 0) := by
    have h0 := tendsto_rpow_neg_atTop (show 0 < 1 - β * j₃ by linarith)
    simpa [neg_sub] using h0
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 2 by positivity))
  refine (hf.and_eventually (hev.and (eventually_gt_atTop (1 : ℝ)))).mono ?_
  rintro X ⟨h1, h2, h3⟩
  have hX0 : 0 < X := by linarith
  have hge := count_ge α β hα1 hβ0 j₁ j₂ j₃ h12 h23 X h3
  rw [← Real.rpow_mul hX0.le] at hge
  have hpow : (X ^ β) ^ j₃ = X ^ (β * j₃ - 1) * X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le, Real.rpow_sub_one hX0.ne',
      div_mul_cancel₀ _ hX0.ne']
  rw [hpow] at hge
  have h4 := mul_lt_mul_of_pos_right h2 hX0
  linarith

lemma upper_o (α β : ℝ) (j₁ j₂ j₃ : ℕ) (h : 1 ≤ β * j₃) :
    count α β j₁ j₂ j₃ =o[atTop] (fun X : ℝ => X) := by
  have hO : count α β j₁ j₂ j₃ =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    rw [Real.norm_of_nonneg (count_nonneg _ _ _ _ _ _)]
    simpa using count_le_one α β j₁ j₂ j₃ h X hX
  exact hO.trans_isLittleO (isLittleO_const_id_atTop (1 : ℝ))

lemma upper_O (α β : ℝ) (j₁ j₂ j₃ : ℕ) (h : 1 ≤ β * j₃) :
    count α β j₁ j₂ j₃ =O[atTop] (fun X : ℝ => X / (Real.log X) ^ (1 : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
  rw [Real.norm_of_nonneg (count_nonneg _ _ _ _ _ _), Real.rpow_one, one_mul]
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hle : Real.log X ≤ X := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h1 : 1 ≤ X / Real.log X := (one_le_div hlog).mpr hle
  rw [Real.norm_of_nonneg (by linarith)]
  exact (count_le_one α β j₁ j₂ j₃ h X (by linarith)).trans h1

lemma not_o (α β : ℝ) (j₁ j₂ j₃ : ℕ)
    (hl : ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ X in atTop, δ * X ≤ count α β j₁ j₂ j₃ X) :
    ¬ count α β j₁ j₂ j₃ =o[atTop] (fun X : ℝ => X) := by
  obtain ⟨δ, hδ, hf⟩ := hl
  intro ho
  have hb := ho.bound (show (0 : ℝ) < δ / 2 by positivity)
  have hfe := hf.and_eventually (hb.and (eventually_gt_atTop (0 : ℝ)))
  obtain ⟨X, h1, h2, h3⟩ := hfe.exists
  rw [Real.norm_of_nonneg (count_nonneg _ _ _ _ _ _), Real.norm_of_nonneg h3.le] at h2
  nlinarith

lemma not_O (α β : ℝ) (j₁ j₂ j₃ : ℕ)
    (hl : ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ X in atTop, δ * X ≤ count α β j₁ j₂ j₃ X) :
    ¬ ∃ A : ℝ, 0 < A ∧
      count α β j₁ j₂ j₃ =O[atTop] (fun X : ℝ => X / (Real.log X) ^ A) := by
  obtain ⟨δ, hδ, hf⟩ := hl
  rintro ⟨A, hA, hO⟩
  obtain ⟨C, hC⟩ := hO.bound
  have hlogA : Tendsto (fun X : ℝ => (Real.log X) ^ A) atTop atTop :=
    (tendsto_rpow_atTop hA).comp Real.tendsto_log_atTop
  have hev := hlogA.eventually (eventually_gt_atTop (max (C / δ) 1))
  have hfe := hf.and_eventually (hC.and (hev.and (eventually_gt_atTop (0 : ℝ))))
  obtain ⟨X, h1, h2, h3, h4⟩ := hfe.exists
  have hL : 0 < (Real.log X) ^ A := lt_of_lt_of_le one_pos ((le_max_right _ _).trans h3.le)
  have hCL : C / δ < (Real.log X) ^ A := lt_of_le_of_lt (le_max_left _ _) h3
  rw [Real.norm_of_nonneg (count_nonneg _ _ _ _ _ _),
    Real.norm_of_nonneg (div_nonneg h4.le hL.le)] at h2
  have h5 : δ * X ≤ C * (X / (Real.log X) ^ A) := h1.trans h2
  have h6 : C * (X / (Real.log X) ^ A) = C * X / (Real.log X) ^ A := by ring
  rw [h6, le_div_iff₀ hL] at h5
  have h7 : C < δ * (Real.log X) ^ A := by
    rw [div_lt_iff₀ hδ] at hCL
    linarith
  nlinarith

end Aux508991

theorem OMA.solution : type_of% @OMA.S_mo_508991.main := by
  intro α β hα0 hα1 hβ0 hβ1 j₁ j₂ j₃ h1 h12 h23
  constructor
  · constructor
    · intro ho
      by_contra hlt
      push Not at hlt
      exact Aux508991.not_o α β j₁ j₂ j₃
        (Aux508991.lower α β hα0 hα1 hβ0 hβ1 j₁ j₂ j₃ h1 h12 h23 hlt) ho
    · exact Aux508991.upper_o α β j₁ j₂ j₃
  · constructor
    · intro hO
      by_contra hlt
      push Not at hlt
      exact Aux508991.not_O α β j₁ j₂ j₃
        (Aux508991.lower α β hα0 hα1 hβ0 hβ1 j₁ j₂ j₃ h1 h12 h23 hlt) hO
    · intro h
      exact ⟨1, one_pos, Aux508991.upper_O α β j₁ j₂ j₃ h⟩
