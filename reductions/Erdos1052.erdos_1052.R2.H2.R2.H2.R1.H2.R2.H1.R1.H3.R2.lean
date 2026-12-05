import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
# Ascending Supplier-Chain Compression, Universal Euler Excess, and Closing-Parity Reduction (R2)

Reduction of `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R2.H1.R1.H3` (by `@heavydawson`,
building on `@ubuwaits`, `@adammcarter`, `@Rexarrior`, and `@g7adrian`).

Unconditionally proves inside this reduction:
1. `c = 1` vacuity (`9 ≤ c`), closing-prime ordering (`3 ≤ x < y`), `v / k - P = 1 + x + y`,
   and unconditional resolution of `x = 3` (`K = 3`).
2. Universal odd-powerful Euler-product bound `3 * Uc < 4 * c` for all odd powerful `c`.
3. Exact unitary-perfect balance, exact 2-adic conservation, and exact `p`-adic valuation
   conservation at `p ∈ c.primeFactors` (`p ∣ k`), forcing `3 * 2 ^ (1 + n).factorization 2 ≤ k`.
4. Extraction of an ascending supplier chain `C ⊆ T` starting above `n`, unconditional
   resolution of core-exit chains (`q_top ∣ Uc` with `K = Uc`), Cunningham `p`-adic / surplus-2-adic
   / 3x-step trichotomy on `C`, off-chain Euler excess (`(T \ C).Nonempty`, eliminating `T = C`),
   and cancelled integer 2-adic chain compression (`6 * x * y - 2 ≤ ...`, yielding `41 * x < 16 * M`
   when `x % 4 = 1` and `115 * ux * uy ≤ 24 * M` when `x % 4 = 3`).
5. Lossless two-way split (`lossless_equivalence : Target ↔ H1 ∧ H2`) into the unit-2-adic closing
   regime (`x % 4 = 1, 5 ≤ x`) and the surplus-2-adic closing regime (`x % 4 = 3, 7 ≤ x, 11 ≤ y`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H1_R1_H3_R2

open scoped BigOperators Classical

/- Section 1: Universal Odd-Powerful Euler-Product Bound `3 * Uc < 4 * c` -/

lemma exp_le_inv_one_sub {t : ℝ} (ht1 : t < 1) :
    Real.exp t ≤ 1 / (1 - t) := by
  have h1 : 1 - t ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t)
    linarith
  have hpos : 0 < 1 - t := by linarith
  have hexp : 0 < Real.exp t := Real.exp_pos t
  rw [le_div_iff₀ hpos]
  calc Real.exp t * (1 - t)
      ≤ Real.exp t * Real.exp (-t) := mul_le_mul_of_nonneg_left h1 hexp.le
    _ = Real.exp (t + -t) := (Real.exp_add t (-t)).symm
    _ = 1 := by simp

lemma sum_Ico_inv_sub (N : ℕ) :
    ∑ m ∈ Finset.Ico 3 (N + 3), (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) ≤ 1 / 2 := by
  have htel : ∀ k : ℕ,
      ∑ m ∈ Finset.Ico 3 (k + 3), (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
        1 / 2 - 1 / ((k : ℝ) + 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show k + 1 + 3 = (k + 3) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : 3 ≤ k + 3), ih]
      push_cast
      ring
  rw [htel N]
  have hpos : (0 : ℝ) ≤ 1 / ((N : ℝ) + 2) := by positivity
  linarith

lemma three_mul_Uc_lt_four_mul_c {c : ℕ} (hc : Odd c)
    (hpow : ∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) :
    3 * (∏ l ∈ c.primeFactors, (1 + l ^ c.factorization l)) < 4 * c := by
  have hc_pos : 0 < c := hc.pos
  have hc0 : c ≠ 0 := hc_pos.ne'
  set Uc := ∏ l ∈ c.primeFactors, (1 + l ^ c.factorization l)
  have hc_prod : ∏ l ∈ c.primeFactors, l ^ c.factorization l = c :=
    OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hc0
  have h2not : 2 ∉ c.primeFactors := fun h2 => by
    obtain ⟨d, hd⟩ := Nat.dvd_of_mem_primeFactors h2
    obtain ⟨m, hm⟩ := hc
    omega
  have hl_odd : ∀ l ∈ c.primeFactors, l.Prime ∧ Odd l ∧ 3 ≤ l := by
    intro l hl
    have hlp : l.Prime := Nat.prime_of_mem_primeFactors hl
    have hl2 : l ≠ 2 := fun h => h2not (h ▸ hl)
    have hlo : Odd l := hlp.odd_of_ne_two hl2
    exact ⟨hlp, hlo, by have := hlp.two_le; omega⟩
  have hratio : (Uc : ℝ) / (c : ℝ) =
      ∏ l ∈ c.primeFactors, (1 + 1 / (l : ℝ) ^ c.factorization l) := by
    conv_lhs => rw [← hc_prod]
    simp only [Uc, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun l hl => ?_
    have hlp : (0 : ℝ) < (l : ℝ) ^ c.factorization l := by
      have := (hl_odd l hl).1.pos
      positivity
    field_simp
    ring
  set S5 := c.primeFactors.erase 3
  have hsplit3 : ∏ l ∈ c.primeFactors, (1 + 1 / (l : ℝ) ^ c.factorization l) ≤
      (10 / 9 : ℝ) * ∏ l ∈ S5, (1 + 1 / (l : ℝ) ^ c.factorization l) := by
    have hprod_nonneg : 0 ≤ ∏ l ∈ S5, (1 + 1 / (l : ℝ) ^ c.factorization l) :=
      Finset.prod_nonneg fun l _ => by positivity
    by_cases h3 : 3 ∈ c.primeFactors
    · rw [← Finset.mul_prod_erase c.primeFactors _ h3]
      apply mul_le_mul_of_nonneg_right _ hprod_nonneg
      have he3 : 2 ≤ c.factorization 3 := hpow 3 h3
      have hpow3 : (9 : ℝ) ≤ (3 : ℝ) ^ c.factorization 3 := by
        calc (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
          _ ≤ (3 : ℝ) ^ c.factorization 3 := pow_le_pow_right₀ (by norm_num) he3
      have hdiv3 : 1 / (3 : ℝ) ^ c.factorization 3 ≤ 1 / 9 :=
        one_div_le_one_div_of_le (by norm_num) hpow3
      linarith
    · have hS5 : S5 = c.primeFactors := Finset.erase_eq_of_notMem h3
      rw [hS5] at hprod_nonneg ⊢
      linarith
  have hprod5_exp : ∏ l ∈ S5, (1 + 1 / (l : ℝ) ^ c.factorization l) ≤
      Real.exp (∑ l ∈ S5, 1 / (l : ℝ) ^ 2) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun l _ => by positivity) fun l hl => ?_
    have hlc : l ∈ c.primeFactors := Finset.mem_of_mem_erase hl
    have hl_pos : (1 : ℝ) ≤ (l : ℝ) := by
      have := (hl_odd l hlc).2.2
      exact_mod_cast (by omega : 1 ≤ l)
    have hpowl : (l : ℝ) ^ 2 ≤ (l : ℝ) ^ c.factorization l :=
      pow_le_pow_right₀ hl_pos (hpow l hlc)
    have hsq_pos : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
    have h1 : 1 + 1 / (l : ℝ) ^ c.factorization l ≤ 1 + 1 / (l : ℝ) ^ 2 := by
      linarith [one_div_le_one_div_of_le hsq_pos hpowl]
    exact h1.trans (by linarith [Real.add_one_le_exp (1 / (l : ℝ) ^ 2)])
  set S7 := S5.erase 5
  have hsum5 : ∑ l ∈ S5, 1 / (l : ℝ) ^ 2 ≤ 1 / 25 + ∑ l ∈ S7, 1 / (l : ℝ) ^ 2 := by
    by_cases h5 : 5 ∈ S5
    · have hsplit5 := Finset.add_sum_erase S5 (fun l : ℕ => 1 / (l : ℝ) ^ 2) h5
      change 1 / (5 : ℝ) ^ 2 + ∑ l ∈ S7, 1 / (l : ℝ) ^ 2 = ∑ l ∈ S5, 1 / (l : ℝ) ^ 2 at hsplit5
      linarith [show (1 / (5 : ℝ) ^ 2) = 1 / 25 by norm_num]
    · have hS7 : S7 = S5 := Finset.erase_eq_of_notMem h5
      rw [hS7]
      linarith
  have hsum7 : ∑ l ∈ S7, 1 / (l : ℝ) ^ 2 ≤ 1 / 8 := by
    have hl7 : ∀ l ∈ S7, 7 ≤ l ∧ Odd l ∧ l ≤ c := by
      intro l hl
      have hl5_ne : l ≠ 5 := (Finset.mem_erase.mp hl).1
      have hlS5 : l ∈ S5 := (Finset.mem_erase.mp hl).2
      have hl3_ne : l ≠ 3 := (Finset.mem_erase.mp hlS5).1
      have hlc : l ∈ c.primeFactors := (Finset.mem_erase.mp hlS5).2
      obtain ⟨-, hlo, hl3⟩ := hl_odd l hlc
      obtain ⟨r, hr⟩ := hlo
      have hle_c : l ≤ c := Nat.le_of_dvd hc_pos (Nat.dvd_of_mem_primeFactors hlc)
      exact ⟨by omega, ⟨r, hr⟩, hle_c⟩
    let g : ℕ → ℝ := fun m => 1 / ((m : ℝ) - 1) - 1 / (m : ℝ)
    have hterm : ∀ l ∈ S7, 1 / (l : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * g (l / 2) := by
      intro l hl
      obtain ⟨h7, ⟨r, hr⟩, -⟩ := hl7 l hl
      have hr_eq : l / 2 = r := by omega
      have hr3 : 3 ≤ r := by omega
      dsimp only [g]
      rw [hr_eq, hr]
      push_cast
      have hr_real : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
      have hpos1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
      have hpos2 : (0 : ℝ) < (r : ℝ) := by linarith
      have hpos3 : (0 : ℝ) < (2 * (r : ℝ) + 1) ^ 2 := by positivity
      rw [div_le_iff₀ hpos3]
      field_simp
      nlinarith
    calc ∑ l ∈ S7, 1 / (l : ℝ) ^ 2
        ≤ ∑ l ∈ S7, (1 / 4 : ℝ) * g (l / 2) := Finset.sum_le_sum hterm
      _ = (1 / 4 : ℝ) * ∑ l ∈ S7, g (l / 2) := (Finset.mul_sum _ _ _).symm
      _ = (1 / 4 : ℝ) * ∑ m ∈ S7.image (fun x : ℕ => x / 2), g m := by
          congr 1
          refine (Finset.sum_image ?_).symm
          intro a ha b hb hab
          dsimp only at hab
          obtain ⟨-, ⟨ra, hra⟩, -⟩ := hl7 a ha
          obtain ⟨-, ⟨rb, hrb⟩, -⟩ := hl7 b hb
          omega
      _ ≤ (1 / 4 : ℝ) * ∑ m ∈ Finset.Ico 3 (c + 3), g m := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro m hm
            rcases Finset.mem_image.mp hm with ⟨l, hl, rfl⟩
            obtain ⟨h7, -, hle_c⟩ := hl7 l hl
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro m hm _
            dsimp only [g]
            have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
            have : 1 / (m : ℝ) ≤ 1 / ((m : ℝ) - 1) :=
              one_div_le_one_div_of_le (by linarith) (by linarith)
            linarith
      _ ≤ (1 / 4 : ℝ) * (1 / 2) :=
          mul_le_mul_of_nonneg_left (sum_Ico_inv_sub c) (by norm_num)
      _ = 1 / 8 := by norm_num
  have hsum_tot : ∑ l ∈ S5, 1 / (l : ℝ) ^ 2 ≤ 33 / 200 := by linarith
  have hexp_bound : Real.exp (∑ l ∈ S5, 1 / (l : ℝ) ^ 2) ≤ 200 / 167 := by
    calc Real.exp (∑ l ∈ S5, 1 / (l : ℝ) ^ 2)
        ≤ Real.exp (33 / 200 : ℝ) := Real.exp_le_exp.mpr hsum_tot
      _ ≤ 1 / (1 - 33 / 200 : ℝ) := exp_le_inv_one_sub (by norm_num)
      _ = 200 / 167 := by norm_num
  have hUc_div : (Uc : ℝ) / (c : ℝ) < 4 / 3 := by
    calc (Uc : ℝ) / (c : ℝ)
        ≤ (10 / 9 : ℝ) * ∏ l ∈ S5, (1 + 1 / (l : ℝ) ^ c.factorization l) :=
          hratio ▸ hsplit3
      _ ≤ (10 / 9 : ℝ) * Real.exp (∑ l ∈ S5, 1 / (l : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod5_exp (by norm_num)
      _ ≤ (10 / 9 : ℝ) * (200 / 167 : ℝ) :=
          mul_le_mul_of_nonneg_left hexp_bound (by norm_num)
      _ < 4 / 3 := by norm_num
  have hc_real : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hmul : 3 * (Uc : ℝ) < 4 * (c : ℝ) := by
    have := (div_lt_iff₀ hc_real).mp hUc_div
    linarith
  exact_mod_cast hmul

/- Section 2: Chain Abundancy, Even-Multiplier Steps, and Cunningham p-Adic Trap -/

lemma sum_toFinset_of_nodup {L : List ℕ} (hnd : L.Nodup) (f : ℕ → ℕ) :
    ∑ x ∈ L.toFinset, f x = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (mt List.mem_toFinset.mp hnd.1),
      List.map_cons, List.sum_cons, ih hnd.2]

lemma prod_toFinset_of_nodup_real {L : List ℕ} (hnd : L.Nodup) (f : ℕ → ℝ) :
    ∏ x ∈ L.toFinset, f x = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.prod_insert (mt List.mem_toFinset.mp hnd.1),
      List.map_cons, List.prod_cons, ih hnd.2]

lemma chain_abundancy_telescope :
    ∀ (L : List ℕ) (prev m : ℕ), 0 < m → m < prev →
      List.IsChain (fun q₁ q₂ => 2 * q₁ ≤ 1 + q₂) (prev :: L) →
      (1 + 1 / (prev : ℝ)) * (L.map (fun q : ℕ => 1 + 1 / (q : ℝ))).prod ≤
        Real.exp (2 / (m : ℝ) - 1 / ((m : ℝ) * (2 : ℝ) ^ L.length))
  | [], prev, m, hm, hmp, _ => by
      simp only [List.map_nil, List.prod_nil, mul_one, List.length_nil, pow_zero, mul_one]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have h1 : 1 / (prev : ℝ) ≤ 1 / (m : ℝ) :=
        one_div_le_one_div_of_le hm_pos (by exact_mod_cast hmp.le)
      have h2 : 1 + 1 / (prev : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (m : ℝ))]
      rwa [show (2 : ℝ) / (m : ℝ) - 1 / (m : ℝ) = 1 / (m : ℝ) by ring]
  | b :: L', prev, m, hm, hmp, hch => by
      rw [List.isChain_cons_cons] at hch
      rcases hch with ⟨hstep, hrest⟩
      have h2mb : 2 * m < b := by omega
      have ih := chain_abundancy_telescope L' b (2 * m) (by omega) h2mb hrest
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have h1 : 1 / (prev : ℝ) ≤ 1 / (m : ℝ) :=
        one_div_le_one_div_of_le hm_pos (by exact_mod_cast hmp.le)
      have hprev_exp : 1 + 1 / (prev : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (m : ℝ))]
      have hprod_nonneg : 0 ≤ (1 + 1 / (b : ℝ)) * (L'.map (fun q : ℕ => 1 + 1 / (q : ℝ))).prod := by
        apply mul_nonneg (by positivity)
        exact List.prod_nonneg (by intro r hr; rcases List.mem_map.mp hr with ⟨q, _, rfl⟩; positivity)
      calc (1 + 1 / (prev : ℝ)) * ((1 + 1 / (b : ℝ)) * (L'.map (fun q : ℕ => 1 + 1 / (q : ℝ))).prod)
          ≤ Real.exp (1 / (m : ℝ)) *
              Real.exp (2 / ((2 * m : ℕ) : ℝ) - 1 / (((2 * m : ℕ) : ℝ) * (2 : ℝ) ^ L'.length)) :=
            mul_le_mul hprev_exp ih hprod_nonneg (Real.exp_pos _).le
        _ = Real.exp (1 / (m : ℝ) +
              (2 / ((2 * m : ℕ) : ℝ) - 1 / (((2 * m : ℕ) : ℝ) * (2 : ℝ) ^ L'.length))) :=
            (Real.exp_add _ _).symm
        _ = Real.exp (2 / (m : ℝ) - 1 / ((m : ℝ) * (2 : ℝ) ^ (L'.length + 1))) := by
            congr 1
            push_cast
            rw [pow_succ]
            field_simp
            ring

lemma step_even_mult {q₁ q₂ : ℕ} (hq₁ : Odd q₁) (hq₁3 : 3 ≤ q₁) (hq₂ : Odd q₂)
    (hdvd : q₁ ∣ 1 + q₂) :
    q₁ < q₂ ∧ 2 * q₁ ≤ 1 + q₂ ∧
      2 ^ (1 + q₂).factorization 2 * (q₁ - 1) ≤ q₂ - 1 ∧
      (1 + q₂ = 2 * q₁ ∨ 4 ∣ 1 + q₂ ∨
        3 * 2 ^ (1 + q₂).factorization 2 * (q₁ - 1) ≤ q₂ - 1) := by
  obtain ⟨h, hh⟩ := hdvd
  have hh0 : h ≠ 0 := by rintro rfl; omega
  have h2_1q2 : 2 ∣ 1 + q₂ := by obtain ⟨r, hr⟩ := hq₂; omega
  have hcop2 : Nat.Coprime 2 q₁ := Nat.coprime_two_left.mpr hq₁
  have h2h : 2 ∣ h := hcop2.dvd_of_dvd_mul_left (hh ▸ h2_1q2)
  have hh2 : 2 ≤ h := Nat.le_of_dvd (by omega) h2h
  have hlt : q₁ < q₂ := by nlinarith
  have h2q : 2 * q₁ ≤ 1 + q₂ := by nlinarith
  have hfac2 : (1 + q₂).factorization 2 = h.factorization 2 := by
    rw [hh, Nat.factorization_mul (by omega) hh0, Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun hd => by obtain ⟨r, hr⟩ := hq₁; omega), zero_add]
  have hpow_dvd : 2 ^ (1 + q₂).factorization 2 ∣ h := by
    rw [hfac2]; exact Nat.ordProj_dvd h 2
  have hpow_le : 2 ^ (1 + q₂).factorization 2 ≤ h :=
    Nat.le_of_dvd (by omega) hpow_dvd
  obtain ⟨d, rfl⟩ : ∃ d, q₁ = d + 3 := ⟨q₁ - 3, by omega⟩
  have hq2_sub : q₂ - 1 = (d + 3) * h - 2 := by omega
  have hstep_base : 2 ^ (1 + q₂).factorization 2 * ((d + 3) - 1) ≤ q₂ - 1 := by
    calc 2 ^ (1 + q₂).factorization 2 * ((d + 3) - 1)
        ≤ h * (d + 2) := Nat.mul_le_mul_right _ hpow_le
      _ ≤ (d + 3) * h - 2 := by
          have : h * (d + 2) + 2 ≤ (d + 3) * h := by nlinarith
          omega
      _ = q₂ - 1 := hq2_sub.symm
  refine ⟨hlt, h2q, hstep_base, ?_⟩
  by_cases hh_eq2 : h = 2
  · left; rw [hh, hh_eq2, mul_comm]
  · right
    by_cases h4 : 4 ∣ h
    · left; rw [hh]; exact h4.trans (dvd_mul_left h (d + 3))
    · right
      obtain ⟨m, rfl⟩ := h2h
      have hm_odd : m % 2 = 1 := by omega
      have hm3 : 3 ≤ m := by omega
      have hfac_one : (1 + q₂).factorization 2 = 1 := by
        rw [hfac2, Nat.factorization_mul (by omega) (by omega), Finsupp.coe_add, Pi.add_apply,
          Nat.Prime.factorization_self Nat.prime_two,
          Nat.factorization_eq_zero_of_not_dvd (by omega), add_zero]
      rw [hfac_one, pow_one, show q₂ - 1 = (d + 3) * (2 * m) - 2 by omega]
      have : 6 * (d + 2) + 2 ≤ (d + 3) * (2 * m) := by nlinarith
      omega

lemma isChain_dvd_props :
    ∀ (L : List ℕ) (hne : L ≠ []) (prev : ℕ),
      Odd prev → 3 ≤ prev → (∀ q ∈ L, Odd q ∧ 3 ≤ q) →
      List.IsChain (fun q₁ q₂ => q₁ ∣ 1 + q₂) (prev :: L) →
      (∀ q ∈ L, prev < q ∧ q ≤ L.getLast hne) ∧
        L.Pairwise (· < ·) ∧
        List.IsChain (fun q₁ q₂ => 2 * q₁ ≤ 1 + q₂) (prev :: L) ∧
        2 ^ (L.map (fun q => (1 + q).factorization 2)).sum * (prev - 1) ≤ L.getLast hne - 1 ∧
        (List.IsChain (fun q₁ q₂ => 1 + q₂ = 2 * q₁) (prev :: L) ∨
          (∃ q ∈ L, 4 ∣ 1 + q) ∨
          3 * 2 ^ (L.map (fun q => (1 + q).factorization 2)).sum * (prev - 1) ≤ L.getLast hne - 1)
  | [], hne, _, _, _, _, _ => absurd rfl hne
  | [b], _, prev, hpo, hp3, hL, hch => by
      rw [List.isChain_cons_cons] at hch
      rcases hL b List.mem_cons_self with ⟨hbo, hb3⟩
      obtain ⟨hlt, h2q, hbase, htri⟩ := step_even_mult hpo hp3 hbo hch.1
      simp only [List.mem_singleton, List.getLast_singleton, List.pairwise_singleton,
        List.isChain_cons_cons, List.isChain_singleton, and_true, List.map_singleton,
        List.sum_singleton]
      refine ⟨fun q hq => by subst hq; exact ⟨hlt, le_rfl⟩, trivial, h2q, hbase, ?_⟩
      rcases htri with h1 | h4 | h3x
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨b, rfl, h4⟩)
      · exact Or.inr (Or.inr h3x)
  | b :: b₂ :: L'', _, prev, hpo, hp3, hL, hch => by
      rw [List.isChain_cons_cons] at hch
      rcases hL b List.mem_cons_self with ⟨hbo, hb3⟩
      obtain ⟨hlt, h2q, hbase, htri⟩ := step_even_mult hpo hp3 hbo hch.1
      set tail := b₂ :: L''
      have hne' : tail ≠ [] := List.cons_ne_nil b₂ L''
      have hL' : ∀ q ∈ tail, Odd q ∧ 3 ≤ q :=
        fun q hq => hL q (List.mem_cons_of_mem b hq)
      obtain ⟨hbounds', hpair', h2ch', hbase', htri'⟩ :=
        isChain_dvd_props tail hne' b hbo hb3 hL' hch.2
      have hlast_eq : (b :: tail).getLast (List.cons_ne_nil _ _) =
          tail.getLast hne' := List.getLast_cons hne'
      have hsum_cons : ((b :: tail).map (fun q => (1 + q).factorization 2)).sum =
          (1 + b).factorization 2 + (tail.map (fun q => (1 + q).factorization 2)).sum := by
        simp [List.map_cons, List.sum_cons]
      rw [hlast_eq, hsum_cons, pow_add]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨hlt, (hbounds' b₂ List.mem_cons_self).1.le.trans (hbounds' b₂ List.mem_cons_self).2⟩
        · exact ⟨hlt.trans (hbounds' q hq').1, (hbounds' q hq').2⟩
      · exact List.pairwise_cons.mpr ⟨fun q hq => (hbounds' q hq).1, hpair'⟩
      · exact List.isChain_cons_cons.mpr ⟨h2q, h2ch'⟩
      · calc 2 ^ (1 + b).factorization 2 *
            2 ^ (tail.map (fun q => (1 + q).factorization 2)).sum * (prev - 1)
            = 2 ^ (tail.map (fun q => (1 + q).factorization 2)).sum *
                (2 ^ (1 + b).factorization 2 * (prev - 1)) := by ring
          _ ≤ 2 ^ (tail.map (fun q => (1 + q).factorization 2)).sum * (b - 1) :=
                Nat.mul_le_mul_left _ hbase
          _ ≤ tail.getLast hne' - 1 := hbase'
      · rcases htri with h1 | h4 | h3x
        · rcases htri' with h1' | ⟨q, hq, h4'⟩ | h3x'
          · exact Or.inl (List.isChain_cons_cons.mpr ⟨h1, h1'⟩)
          · exact Or.inr (Or.inl ⟨q, List.mem_cons_of_mem b hq, h4'⟩)
          · refine Or.inr (Or.inr ?_)
            calc 3 * (2 ^ (1 + b).factorization 2 *
                  2 ^ (tail.map (fun q => (1 + q).factorization 2)).sum) * (prev - 1)
                = 3 * 2 ^ (tail.map (fun q => (1 + q).factorization 2)).sum *
                    (2 ^ (1 + b).factorization 2 * (prev - 1)) := by ring
              _ ≤ 3 * 2 ^ (tail.map (fun q => (1 + q).factorization 2)).sum * (b - 1) :=
                    Nat.mul_le_mul_left _ hbase
              _ ≤ tail.getLast hne' - 1 := h3x'
        · exact Or.inr (Or.inl ⟨b, List.mem_cons_self, h4⟩)
        · refine Or.inr (Or.inr ?_)
          calc 3 * (2 ^ (1 + b).factorization 2 *
                2 ^ (tail.map (fun q => (1 + q).factorization 2)).sum) * (prev - 1)
              = 2 ^ (tail.map (fun q => (1 + q).factorization 2)).sum *
                  (3 * 2 ^ (1 + b).factorization 2 * (prev - 1)) := by ring
            _ ≤ 2 ^ (tail.map (fun q => (1 + q).factorization 2)).sum * (b - 1) :=
                  Nat.mul_le_mul_left _ h3x
            _ ≤ tail.getLast hne' - 1 := hbase'

lemma isChain_eq2_get :
    ∀ (L : List ℕ) (prev : ℕ), 1 ≤ prev →
      List.IsChain (fun q₁ q₂ => 1 + q₂ = 2 * q₁) (prev :: L) →
      ∀ (i : ℕ) (hi : i < L.length), L[i] - 1 = 2 ^ (i + 1) * (prev - 1)
  | [], _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | b :: L', prev, hp1, hch, 0, _ => by
      rw [List.isChain_cons_cons] at hch
      simp only [List.getElem_cons_zero, zero_add, pow_one]
      omega
  | b :: L', prev, hp1, hch, j + 1, hi => by
      rw [List.isChain_cons_cons] at hch
      have hb1 : 1 ≤ b := by omega
      have hj : j < L'.length := Nat.lt_of_succ_lt_succ hi
      have ih := isChain_eq2_get L' b hb1 hch.2 j hj
      simp only [List.getElem_cons_succ]
      rw [ih, show b - 1 = 2 * (prev - 1) by omega, pow_succ]
      ring

lemma isChain_eq2_cunningham_trap {L : List ℕ} {n p b : ℕ}
    (hn1 : 1 ≤ n) (hpp : p.Prime) (hp_odd : Odd p) (hp_n1 : p ∣ n + 1) (hp_b : p ∣ b)
    (hL : ∀ q ∈ L, q.Prime ∧ ¬ q ∣ b)
    (hch : List.IsChain (fun q₁ q₂ => 1 + q₂ = 2 * q₁) (n :: L)) :
    L.length + 3 ≤ p := by
  have hp3 : 3 ≤ p := by
    have := hpp.two_le
    obtain ⟨r, hr⟩ := hp_odd
    omega
  by_contra hlt
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 3 := ⟨p - 3, by omega⟩
  have hm_lt : m < L.length := by omega
  set q := L[m]
  have hq_mem : q ∈ L := List.getElem_mem hm_lt
  obtain ⟨hqp, hqnb⟩ := hL q hq_mem
  have hq1 : 1 ≤ q := hqp.pos
  have hq_eq : q - 1 = 2 ^ (m + 1) * (n - 1) := isChain_eq2_get L n hn1 hch m hm_lt
  obtain ⟨n₀, rfl⟩ : ∃ n₀, n = n₀ + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hq_eq
  have hq_val : q = 2 ^ (m + 1) * n₀ + 1 := by omega
  have hring : 2 * (2 ^ (m + 1) * n₀ + 1) + 2 ^ (m + 3) =
      2 ^ (m + 2) * ((n₀ + 1) + 1) + 2 := by ring
  have h2le : 2 ≤ 2 ^ (m + 3) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hid : 2 * q + (2 ^ (m + 3) - 2) = 2 ^ (m + 2) * ((n₀ + 1) + 1) := by
    rw [hq_val]; omega
  have : Fact (m + 3).Prime := ⟨hpp⟩
  have hp_fermat : m + 3 ∣ 2 ^ (m + 3) - 2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h2le, Nat.cast_pow, ZMod.pow_card, sub_self]
  have hp_rhs : m + 3 ∣ 2 ^ (m + 2) * ((n₀ + 1) + 1) := hp_n1.trans (dvd_mul_left _ _)
  have hp_2q : m + 3 ∣ 2 * q := (Nat.dvd_add_left hp_fermat).mp (hid ▸ hp_rhs)
  have hp_q : m + 3 ∣ q := (Nat.coprime_two_right.mpr hp_odd).dvd_of_dvd_mul_left hp_2q
  have heq : m + 3 = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp hp_q
  exact hqnb (heq ▸ hp_b)

lemma build_supplier_list {T : Finset ℕ} {n u M : ℕ}
    (hT_le : ∀ q ∈ T, q ≤ u)
    (hT_odd : ∀ q ∈ T, Odd q ∧ 3 ≤ q)
    (hstep : ∀ q ∈ T, n < q → q ∣ M ∨ ∃ q' ∈ T, q ∣ 1 + q') :
    ∀ (fuel q : ℕ), q ∈ T → n < q → u - q ≤ fuel →
      ∃ L : List ℕ, ∃ hne : L ≠ [],
        L.head hne = q ∧
        (∀ r ∈ L, r ∈ T) ∧
        List.IsChain (fun q₁ q₂ => q₁ ∣ 1 + q₂) L ∧
        L.getLast hne ∣ M := by
  intro fuel
  induction fuel with
  | zero =>
    intro q hqT hnq hfuel
    rcases hstep q hqT hnq with hexit | ⟨q', hq'T, hdvd⟩
    · exact ⟨[q], List.cons_ne_nil _ _, rfl,
        fun r hr => (List.mem_singleton.mp hr).symm ▸ hqT,
        List.isChain_singleton q, hexit⟩
    · obtain ⟨hlt, -, -, -⟩ := step_even_mult (hT_odd q hqT).1 (hT_odd q hqT).2 (hT_odd q' hq'T).1 hdvd
      have := hT_le q' hq'T
      have := hT_le q hqT
      omega
  | succ f ih =>
    intro q hqT hnq hfuel
    rcases hstep q hqT hnq with hexit | ⟨q', hq'T, hdvd⟩
    · exact ⟨[q], List.cons_ne_nil _ _, rfl,
        fun r hr => (List.mem_singleton.mp hr).symm ▸ hqT,
        List.isChain_singleton q, hexit⟩
    · obtain ⟨hlt, -, -, -⟩ := step_even_mult (hT_odd q hqT).1 (hT_odd q hqT).2 (hT_odd q' hq'T).1 hdvd
      have hq'le : q' ≤ u := hT_le q' hq'T
      obtain ⟨L', hne', hhead', hsub', hch', hlast'⟩ :=
        ih q' hq'T (hnq.trans hlt) (by omega)
      refine ⟨q :: L', List.cons_ne_nil _ _, rfl, ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact hqT
        · exact hsub' r hr'
      · cases L' with
        | nil => exact absurd rfl hne'
        | cons r₀ tl =>
          simp only [List.head_cons] at hhead'
          subst hhead'
          exact List.isChain_cons_cons.mpr ⟨hdvd, hch'⟩
      · rw [List.getLast_cons hne']
        exact hlast'

/- Section 3: Standalone Valuation, Propagation, Euler-Excess, and Compression Lemmas -/

lemma valuation_conservation {a c Uc n k x y p : ℕ} {T W : Finset ℕ}
    (ha : 1 ≤ a) (hc : Odd c) (hUc0 : Uc ≠ 0) (hk0 : k ≠ 0)
    (hx_odd : Odd x) (hy_odd : Odd y)
    (hW_odd : ∀ l ∈ W, l.Prime ∧ Odd l)
    (hpp : p.Prime) (hp_odd : Odd p) (hp_not_W : ∀ l ∈ W, ¬ p ∣ l)
    (hxW : x ∈ W) (hyW : y ∈ W)
    (hkP : k * (x * y) = n + 1)
    (hprodW_1 : ∏ l ∈ W, (1 + l) = (1 + n) * ((1 + x) * ((1 + y) * ∏ l ∈ T, (1 + l))))
    (hmaster : (1 + 2 ^ a) * Uc * (∏ l ∈ W, (1 + l)) = 2 * (2 ^ a * c) * (∏ l ∈ W, l)) :
    (1 + n).factorization 2 = k.factorization 2 ∧
      Uc.factorization 2 + ∑ l ∈ W, (1 + l).factorization 2 = a + 1 ∧
      (1 + 2 ^ a).factorization p + Uc.factorization p +
        (∑ l ∈ T, (1 + l).factorization p) + k.factorization p +
        (1 + x).factorization p + (1 + y).factorization p = c.factorization p := by
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hx0 : x ≠ 0 := by obtain ⟨r, rfl⟩ := hx_odd; omega
  have hy0 : y ≠ 0 := by obtain ⟨r, rfl⟩ := hy_odd; omega
  have hxy0 : x * y ≠ 0 := mul_ne_zero hx0 hy0
  have hxy_f2 : (x * y).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    rcases Nat.prime_two.dvd_mul.mp hd with hdx | hdy
    · obtain ⟨r, hr⟩ := hx_odd; omega
    · obtain ⟨r, hr⟩ := hy_odd; omega
  have hn1_f2 : (1 + n).factorization 2 = k.factorization 2 := by
    rw [add_comm 1 n, ← hkP, Nat.factorization_mul hk0 hxy0, Finsupp.coe_add, Pi.add_apply,
      hxy_f2, add_zero]
  have h12a0 : 1 + 2 ^ a ≠ 0 := by positivity
  have hprodW1_0 : ∏ l ∈ W, (1 + l) ≠ 0 := (Finset.prod_pos fun l _ => by positivity).ne'
  have hprodW_0 : ∏ l ∈ W, l ≠ 0 :=
    (Finset.prod_pos fun l hl => (hW_odd l hl).1.pos).ne'
  have h2b_eq : 2 * (2 ^ a * c) * ∏ l ∈ W, l = 2 ^ (a + 1) * (c * ∏ l ∈ W, l) := by
    rw [pow_succ']; ring
  have h2adic : Uc.factorization 2 + ∑ l ∈ W, (1 + l).factorization 2 = a + 1 := by
    have hf := congr_arg (fun z : ℕ => z.factorization 2) hmaster
    have h12a_f2 : (1 + 2 ^ a).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      omega
    have hc_f2 : c.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd => by obtain ⟨r, hr⟩ := hc; omega
    have hW_f2 : (∏ l ∈ W, l).factorization 2 = 0 := by
      rw [Nat.factorization_prod (fun l hl => (hW_odd l hl).1.ne_zero),
        Finsupp.finsetSum_apply, Finset.sum_eq_zero]
      intro l hl
      exact Nat.factorization_eq_zero_of_not_dvd fun hd => by
        obtain ⟨r, hr⟩ := (hW_odd l hl).2; omega
    rw [Nat.factorization_mul (mul_ne_zero h12a0 hUc0) hprodW1_0,
      Nat.factorization_mul h12a0 hUc0,
      Nat.factorization_prod (fun l _ => by omega),
      h2b_eq, Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (mul_ne_zero hc0 hprodW_0),
      Nat.factorization_mul hc0 hprodW_0,
      Nat.Prime.factorization_pow Nat.prime_two] at hf
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply,
      Finsupp.single_eq_same, h12a_f2, hc_f2, hW_f2, zero_add, add_zero] at hf
    exact hf
  have hpadic : (1 + 2 ^ a).factorization p + Uc.factorization p +
      (∑ l ∈ T, (1 + l).factorization p) + k.factorization p +
      (1 + x).factorization p + (1 + y).factorization p = c.factorization p := by
    have hf := congr_arg (fun z : ℕ => z.factorization p) hmaster
    have hxy_fp : (x * y).factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      rcases hpp.dvd_mul.mp hd with hdx | hdy
      · exact hp_not_W x hxW hdx
      · exact hp_not_W y hyW hdy
    have hn1_fp : (1 + n).factorization p = k.factorization p := by
      rw [add_comm 1 n, ← hkP, Nat.factorization_mul hk0 hxy0, Finsupp.coe_add, Pi.add_apply,
        hxy_fp, add_zero]
    have h2pow_fp : (2 ^ (a + 1)).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd => by
        have hp2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow hd)
        obtain ⟨r, hr⟩ := hp_odd; omega
    have hW_fp : (∏ l ∈ W, l).factorization p = 0 := by
      rw [Nat.factorization_prod (fun l hl => (hW_odd l hl).1.ne_zero),
        Finsupp.finsetSum_apply, Finset.sum_eq_zero]
      intro l hl
      exact Nat.factorization_eq_zero_of_not_dvd (hp_not_W l hl)
    have hT1_0 : ∏ l ∈ T, (1 + l) ≠ 0 := (Finset.prod_pos fun l _ => by positivity).ne'
    have hprod_split_fp : (∏ l ∈ W, (1 + l)).factorization p =
        k.factorization p + (1 + x).factorization p + (1 + y).factorization p +
          ∑ l ∈ T, (1 + l).factorization p := by
      rw [hprodW_1,
        Nat.factorization_mul (by omega) (mul_ne_zero (by omega) (mul_ne_zero (by omega) hT1_0)),
        Nat.factorization_mul (by omega) (mul_ne_zero (by omega) hT1_0),
        Nat.factorization_mul (by omega) hT1_0,
        Nat.factorization_prod (fun l _ => by omega)]
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, hn1_fp]
      ring
    rw [Nat.factorization_mul (mul_ne_zero h12a0 hUc0) hprodW1_0,
      Nat.factorization_mul h12a0 hUc0,
      h2b_eq, Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (mul_ne_zero hc0 hprodW_0),
      Nat.factorization_mul hc0 hprodW_0] at hf
    simp only [Finsupp.coe_add, Pi.add_apply, hprod_split_fp, h2pow_fp, hW_fp,
      zero_add, add_zero] at hf
    linarith
  exact ⟨hn1_f2, h2adic, hpadic⟩

lemma supplier_step_W {M_core B_rhs n k x y : ℕ} {T W : Finset ℕ}
    (hn_odd : Odd n) (hk6 : 6 ≤ k) (hx3 : 3 ≤ x) (hy3 : 3 ≤ y)
    (hkP : k * (x * y) = n + 1)
    (hT_W : ∀ q ∈ T, q ∈ W)
    (hW_odd : ∀ l ∈ W, l.Prime ∧ Odd l)
    (hprodW_1 : ∏ l ∈ W, (1 + l) = (1 + n) * ((1 + x) * ((1 + y) * ∏ l ∈ T, (1 + l))))
    (hmaster : M_core * (∏ l ∈ W, (1 + l)) = B_rhs * (∏ l ∈ W, l)) :
    ∀ q ∈ T, n < q → q ∣ M_core ∨ ∃ q' ∈ T, q ∣ 1 + q' := by
  intro q hqT hnq
  have hqW : q ∈ W := hT_W q hqT
  obtain ⟨hqp, hqo⟩ := hW_odd q hqW
  have hq_dvd_rhs : q ∣ B_rhs * ∏ l ∈ W, l :=
    (Finset.dvd_prod_of_mem (fun l : ℕ => l) hqW).trans (dvd_mul_left _ _)
  rw [← hmaster, hprodW_1] at hq_dvd_rhs
  rcases hqp.dvd_mul.mp hq_dvd_rhs with hexit | hrest1
  · exact Or.inl hexit
  · rcases hqp.dvd_mul.mp hrest1 with hqn1 | hrest2
    · exfalso
      have hq_le : q ≤ 1 + n := Nat.le_of_dvd (by omega) hqn1
      obtain ⟨rq, hrq⟩ := hqo
      obtain ⟨rn, hrn⟩ := hn_odd
      omega
    · rcases hqp.dvd_mul.mp hrest2 with hqx1 | hrest3
      · exfalso
        have hq_le : q ≤ 1 + x := Nat.le_of_dvd (by omega) hqx1
        have h18y : 18 ≤ k * y := Nat.mul_le_mul hk6 hy3
        have hx_lt : 1 + x < n := by nlinarith
        omega
      · rcases hqp.dvd_mul.mp hrest3 with hqy1 | hqTprod
        · exfalso
          have hq_le : q ≤ 1 + y := Nat.le_of_dvd (by omega) hqy1
          have h18x : 18 ≤ k * x := Nat.mul_le_mul hk6 hx3
          have hy_lt : 1 + y < n := by nlinarith
          omega
        · obtain ⟨q', hq'T, hqq'⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hqTprod
          exact Or.inr ⟨q', hq'T, hqq'⟩

lemma off_chain_abundancy_excess {a c Uc n x y x₀ y₀ num den : ℕ} {T C W : Finset ℕ}
    (ha : 5 ≤ a) (hc_pos : 0 < c) (hUc_euler : 3 * Uc < 4 * c)
    (hn1 : 1 ≤ n) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hC_sub_T : C ⊆ T) (hC_pos : ∀ l ∈ C, 1 ≤ l)
    (hchain_abund : ((1 + n : ℕ) : ℝ) * (∏ l ∈ C, ((1 + l : ℕ) : ℝ)) ≤
      (104 / 103 : ℝ) * ((n : ℝ) * (∏ l ∈ C, (l : ℝ))))
    (hprodW_1 : ∏ l ∈ W, (1 + l) = (1 + n) * ((1 + x) * ((1 + y) * ∏ l ∈ T, (1 + l))))
    (hprodW_id : ∏ l ∈ W, l = n * (x * (y * ∏ l ∈ T, l)))
    (hmaster : (1 + 2 ^ a) * Uc * (∏ l ∈ W, (1 + l)) = 2 * (2 ^ a * c) * (∏ l ∈ W, l))
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hxx₀ : x₀ ≤ x) (hyy₀ : y₀ ≤ y) (hden : 0 < den)
    (hconst : (33 / 32 : ℝ) * (4 / 3 : ℝ) * (((x₀ + 1 : ℕ) : ℝ) / (x₀ : ℝ)) *
      (((y₀ + 1 : ℕ) : ℝ) / (y₀ : ℝ)) * (104 / 103 : ℝ) = (2 * num : ℝ) / (den : ℝ)) :
    den * (∏ l ∈ T \ C, l) < num * (∏ l ∈ T \ C, (1 + l)) := by
  have hT_split1 : ∏ l ∈ T, (1 + l) = (∏ l ∈ T \ C, (1 + l)) * (∏ l ∈ C, (1 + l)) :=
    (Finset.prod_sdiff hC_sub_T).symm
  have hT_split2 : ∏ l ∈ T, l = (∏ l ∈ T \ C, l) * (∏ l ∈ C, l) :=
    (Finset.prod_sdiff hC_sub_T).symm
  have hmaster_r : ((1 + 2 ^ a : ℕ) : ℝ) * (Uc : ℝ) *
      (((1 + n : ℕ) : ℝ) * (∏ l ∈ C, ((1 + l : ℕ) : ℝ))) *
      ((1 + (x : ℝ)) * (1 + (y : ℝ))) *
      (∏ l ∈ T \ C, ((1 + l : ℕ) : ℝ)) =
      2 * ((2 : ℝ) ^ a * (c : ℝ) * ((n : ℝ) * (∏ l ∈ C, (l : ℝ))) *
        ((x : ℝ) * (y : ℝ))) * (∏ l ∈ T \ C, (l : ℝ)) := by
    have hm_cast := congr_arg (fun z : ℕ => (z : ℝ)) hmaster
    rw [hprodW_1, hprodW_id, hT_split1, hT_split2] at hm_cast
    push_cast at hm_cast ⊢
    linarith
  have h2a_r : ((1 + 2 ^ a : ℕ) : ℝ) ≤ (33 / 32 : ℝ) * (2 : ℝ) ^ a := by
    have h32 : (32 : ℝ) ≤ (2 : ℝ) ^ a := by
      calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
        _ ≤ (2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) ha
    push_cast; linarith
  have hUc_r : (Uc : ℝ) < (4 / 3 : ℝ) * (c : ℝ) := by
    have : 3 * (Uc : ℝ) < 4 * (c : ℝ) := by exact_mod_cast hUc_euler
    linarith
  have hx_r : 1 + (x : ℝ) ≤ (((x₀ + 1 : ℕ) : ℝ) / (x₀ : ℝ)) * (x : ℝ) := by
    have hx₀_r : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast hx₀
    have hle_x : (x₀ : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxx₀
    rw [div_mul_eq_mul_div, le_div_iff₀ hx₀_r]
    push_cast; nlinarith
  have hy_r : 1 + (y : ℝ) ≤ (((y₀ + 1 : ℕ) : ℝ) / (y₀ : ℝ)) * (y : ℝ) := by
    have hy₀_r : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast hy₀
    have hle_y : (y₀ : ℝ) ≤ (y : ℝ) := by exact_mod_cast hyy₀
    rw [div_mul_eq_mul_div, le_div_iff₀ hy₀_r]
    push_cast; nlinarith
  set Base := (2 : ℝ) ^ a * (c : ℝ) * ((n : ℝ) * (∏ l ∈ C, (l : ℝ))) * ((x : ℝ) * (y : ℝ))
  have hC_pos_r : (0 : ℝ) < ∏ l ∈ C, (l : ℝ) :=
    Finset.prod_pos fun l hl => by exact_mod_cast (by have := hC_pos l hl; omega : 0 < l)
  have hc_pos_r : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hx_pos_r : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  have hy_pos_r : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hBase_pos : 0 < Base := by positivity
  have hR1_pos : (0 : ℝ) < ∏ l ∈ T \ C, ((1 + l : ℕ) : ℝ) :=
    Finset.prod_pos fun l _ => by positivity
  have hprod_strict : ((1 + 2 ^ a : ℕ) : ℝ) * (Uc : ℝ) *
      (((1 + n : ℕ) : ℝ) * (∏ l ∈ C, ((1 + l : ℕ) : ℝ))) *
      ((1 + (x : ℝ)) * (1 + (y : ℝ))) <
      ((2 * num : ℝ) / (den : ℝ)) * Base := by
    have h12 : ((1 + 2 ^ a : ℕ) : ℝ) * (Uc : ℝ) <
        ((33 / 32 : ℝ) * (4 / 3 : ℝ)) * ((2 : ℝ) ^ a * (c : ℝ)) := by
      have h12a_pos : (0 : ℝ) < ((1 + 2 ^ a : ℕ) : ℝ) := by positivity
      calc ((1 + 2 ^ a : ℕ) : ℝ) * (Uc : ℝ)
          < ((1 + 2 ^ a : ℕ) : ℝ) * ((4 / 3 : ℝ) * (c : ℝ)) :=
            mul_lt_mul_of_pos_left hUc_r h12a_pos
        _ ≤ ((33 / 32 : ℝ) * (2 : ℝ) ^ a) * ((4 / 3 : ℝ) * (c : ℝ)) :=
            mul_le_mul_of_nonneg_right h2a_r (by positivity)
        _ = ((33 / 32 : ℝ) * (4 / 3 : ℝ)) * ((2 : ℝ) ^ a * (c : ℝ)) := by ring
    have hxy_le : (1 + (x : ℝ)) * (1 + (y : ℝ)) ≤
        ((((x₀ + 1 : ℕ) : ℝ) / (x₀ : ℝ)) * (((y₀ + 1 : ℕ) : ℝ) / (y₀ : ℝ))) *
          ((x : ℝ) * (y : ℝ)) := by
      calc (1 + (x : ℝ)) * (1 + (y : ℝ))
          ≤ ((((x₀ + 1 : ℕ) : ℝ) / (x₀ : ℝ)) * (x : ℝ)) *
              ((((y₀ + 1 : ℕ) : ℝ) / (y₀ : ℝ)) * (y : ℝ)) :=
            mul_le_mul hx_r hy_r (by positivity) (by positivity)
        _ = ((((x₀ + 1 : ℕ) : ℝ) / (x₀ : ℝ)) * (((y₀ + 1 : ℕ) : ℝ) / (y₀ : ℝ))) *
              ((x : ℝ) * (y : ℝ)) := by ring
    have h34 : (((1 + n : ℕ) : ℝ) * (∏ l ∈ C, ((1 + l : ℕ) : ℝ))) *
        ((1 + (x : ℝ)) * (1 + (y : ℝ))) ≤
        ((104 / 103 : ℝ) * ((((x₀ + 1 : ℕ) : ℝ) / (x₀ : ℝ)) *
          (((y₀ + 1 : ℕ) : ℝ) / (y₀ : ℝ)))) *
          (((n : ℝ) * (∏ l ∈ C, (l : ℝ))) * ((x : ℝ) * (y : ℝ))) := by
      have hx₀_r : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast hx₀
      have hy₀_r : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast hy₀
      calc (((1 + n : ℕ) : ℝ) * (∏ l ∈ C, ((1 + l : ℕ) : ℝ))) *
            ((1 + (x : ℝ)) * (1 + (y : ℝ)))
          ≤ ((104 / 103 : ℝ) * ((n : ℝ) * (∏ l ∈ C, (l : ℝ)))) *
              (((((x₀ + 1 : ℕ) : ℝ) / (x₀ : ℝ)) * (((y₀ + 1 : ℕ) : ℝ) / (y₀ : ℝ))) *
                ((x : ℝ) * (y : ℝ))) :=
            mul_le_mul hchain_abund hxy_le (by positivity) (by positivity)
        _ = ((104 / 103 : ℝ) * ((((x₀ + 1 : ℕ) : ℝ) / (x₀ : ℝ)) *
              (((y₀ + 1 : ℕ) : ℝ) / (y₀ : ℝ)))) *
              (((n : ℝ) * (∏ l ∈ C, (l : ℝ))) * ((x : ℝ) * (y : ℝ))) := by ring
    have h34_pos : 0 < (((1 + n : ℕ) : ℝ) * (∏ l ∈ C, ((1 + l : ℕ) : ℝ))) *
        ((1 + (x : ℝ)) * (1 + (y : ℝ))) := by
      apply mul_pos
      · exact mul_pos (by positivity) (Finset.prod_pos fun l _ => by positivity)
      · positivity
    have hx₀_r : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast hx₀
    have hy₀_r : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast hy₀
    calc ((1 + 2 ^ a : ℕ) : ℝ) * (Uc : ℝ) *
          (((1 + n : ℕ) : ℝ) * (∏ l ∈ C, ((1 + l : ℕ) : ℝ))) *
          ((1 + (x : ℝ)) * (1 + (y : ℝ)))
        = (((1 + 2 ^ a : ℕ) : ℝ) * (Uc : ℝ)) *
            ((((1 + n : ℕ) : ℝ) * (∏ l ∈ C, ((1 + l : ℕ) : ℝ))) *
              ((1 + (x : ℝ)) * (1 + (y : ℝ)))) := by ring
      _ < (((33 / 32 : ℝ) * (4 / 3 : ℝ)) * ((2 : ℝ) ^ a * (c : ℝ))) *
            ((((1 + n : ℕ) : ℝ) * (∏ l ∈ C, ((1 + l : ℕ) : ℝ))) *
              ((1 + (x : ℝ)) * (1 + (y : ℝ)))) :=
          mul_lt_mul_of_pos_right h12 h34_pos
      _ ≤ (((33 / 32 : ℝ) * (4 / 3 : ℝ)) * ((2 : ℝ) ^ a * (c : ℝ))) *
            (((104 / 103 : ℝ) * ((((x₀ + 1 : ℕ) : ℝ) / (x₀ : ℝ)) *
              (((y₀ + 1 : ℕ) : ℝ) / (y₀ : ℝ)))) *
              (((n : ℝ) * (∏ l ∈ C, (l : ℝ))) * ((x : ℝ) * (y : ℝ)))) :=
          mul_le_mul_of_nonneg_left h34 (by positivity)
      _ = ((33 / 32 : ℝ) * (4 / 3 : ℝ) * (((x₀ + 1 : ℕ) : ℝ) / (x₀ : ℝ)) *
            (((y₀ + 1 : ℕ) : ℝ) / (y₀ : ℝ)) * (104 / 103 : ℝ)) * Base := by
          dsimp only [Base]; ring
      _ = ((2 * num : ℝ) / (den : ℝ)) * Base := by rw [hconst]
  have hineq : 2 * Base * (∏ l ∈ T \ C, (l : ℝ)) <
      ((2 * num : ℝ) / (den : ℝ)) * Base * (∏ l ∈ T \ C, ((1 + l : ℕ) : ℝ)) := by
    rw [← hmaster_r]
    exact mul_lt_mul_of_pos_right hprod_strict hR1_pos
  have hden_r : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hineq2 : (den : ℝ) * (2 * Base * (∏ l ∈ T \ C, (l : ℝ))) <
      (den : ℝ) * (((2 * num : ℝ) / (den : ℝ)) * Base *
        (∏ l ∈ T \ C, ((1 + l : ℕ) : ℝ))) :=
    mul_lt_mul_of_pos_left hineq hden_r
  rw [show (den : ℝ) * (((2 * num : ℝ) / (den : ℝ)) * Base *
        (∏ l ∈ T \ C, ((1 + l : ℕ) : ℝ))) =
      (2 * Base) * ((num : ℝ) * (∏ l ∈ T \ C, ((1 + l : ℕ) : ℝ))) by
        field_simp,
      show (den : ℝ) * (2 * Base * (∏ l ∈ T \ C, (l : ℝ))) =
      (2 * Base) * ((den : ℝ) * (∏ l ∈ T \ C, (l : ℝ))) by ring] at hineq2
  have hfinal_r : (den : ℝ) * (∏ l ∈ T \ C, (l : ℝ)) <
      (num : ℝ) * (∏ l ∈ T \ C, ((1 + l : ℕ) : ℝ)) :=
    lt_of_mul_lt_mul_left hineq2 (by positivity)
  have hcast : ((den * (∏ l ∈ T \ C, l) : ℕ) : ℝ) <
      ((num * (∏ l ∈ T \ C, (1 + l)) : ℕ) : ℝ) := by
    push_cast at hfinal_r ⊢
    exact hfinal_r
  exact Nat.cast_lt.mp hcast

lemma chain_2adic_compression {a Uc n k x y qtop : ℕ} {T C W : Finset ℕ}
    (hn1 : 1 ≤ n) (hx5 : 5 ≤ x) (hy7 : 7 ≤ y)
    (hk_fac2_pos : 1 ≤ (1 + n).factorization 2)
    (hk_ge_pow : 3 * 2 ^ (1 + n).factorization 2 ≤ k)
    (hkP : k * (x * y) = n + 1)
    (hqtop_2a1 : qtop ∣ 2 ^ a + 1)
    (hC_2adic : 2 ^ (∑ l ∈ C, (1 + l).factorization 2) * (n - 1) ≤ qtop - 1)
    (hW_sum_split : ∑ l ∈ W, (1 + l).factorization 2 =
      (1 + n).factorization 2 + (1 + x).factorization 2 + (1 + y).factorization 2 +
        (∑ l ∈ T \ C, (1 + l).factorization 2) + (∑ l ∈ C, (1 + l).factorization 2))
    (h2adic : Uc.factorization 2 + ∑ l ∈ W, (1 + l).factorization 2 = a + 1) :
    6 * x * y - 2 ≤ 2 ^ (Uc.factorization 2 + (1 + x).factorization 2 +
      (1 + y).factorization 2 + ∑ l ∈ T \ C, (1 + l).factorization 2) ∧
    (x % 4 = 1 →
      6 * x * y - 2 ≤ 2 ^ (Uc.factorization 2 + 1 + (1 + y).factorization 2 +
        ∑ l ∈ T \ C, (1 + l).factorization 2) ∧
      41 * x < 16 * 2 ^ (Uc.factorization 2 + ∑ l ∈ T \ C, (1 + l).factorization 2)) ∧
    (7 ≤ x → 11 ≤ y →
      115 * ((1 + x) / 2 ^ (1 + x).factorization 2) *
        ((1 + y) / 2 ^ (1 + y).factorization 2) ≤
        24 * 2 ^ (Uc.factorization 2 + ∑ l ∈ T \ C, (1 + l).factorization 2)) := by
  set E_out := Uc.factorization 2 + (1 + x).factorization 2 +
    (1 + y).factorization 2 + ∑ l ∈ T \ C, (1 + l).factorization 2
  have ha1_split : a + 1 = (∑ l ∈ C, (1 + l).factorization 2) +
      ((1 + n).factorization 2 + E_out) := by
    rw [← h2adic, hW_sum_split]
    dsimp only [E_out]
    ring
  have hqtop_le_2a1 : qtop ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) hqtop_2a1
  have hqtop_sub_le : qtop - 1 ≤ 2 ^ a := Nat.sub_le_iff_le_add.mpr hqtop_le_2a1
  have h2_chain_2a1 : 2 ^ (∑ l ∈ C, (1 + l).factorization 2) * (2 * (n - 1)) ≤ 2 ^ (a + 1) := by
    calc 2 ^ (∑ l ∈ C, (1 + l).factorization 2) * (2 * (n - 1))
        = 2 * (2 ^ (∑ l ∈ C, (1 + l).factorization 2) * (n - 1)) := by ring
      _ ≤ 2 * (qtop - 1) := Nat.mul_le_mul_left 2 hC_2adic
      _ ≤ 2 * 2 ^ a := Nat.mul_le_mul_left 2 hqtop_sub_le
      _ = 2 ^ (a + 1) := (pow_succ' 2 a).symm
  rw [ha1_split, pow_add] at h2_chain_2a1
  have h2n1_le : 2 * (n - 1) ≤ 2 ^ ((1 + n).factorization 2 + E_out) :=
    Nat.le_of_mul_le_mul_left h2_chain_2a1 (by positivity)
  have h2pow_n_ge2 : 2 ≤ 2 ^ (1 + n).factorization 2 := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (1 + n).factorization 2 := Nat.pow_le_pow_right (by norm_num) hk_fac2_pos
  have hlhs_le : 2 ^ (1 + n).factorization 2 * (6 * x * y - 2) ≤ 2 * (n - 1) := by
    have h1 : 2 * (3 * 2 ^ (1 + n).factorization 2 * (x * y)) ≤ 2 * (n + 1) := by
      rw [← hkP]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (x * y) hk_ge_pow)
    have hxy35 : 35 ≤ x * y := Nat.mul_le_mul hx5 hy7
    have hdist : 2 ^ (1 + n).factorization 2 * (6 * x * y - 2) +
        2 * 2 ^ (1 + n).factorization 2 =
        2 * (3 * 2 ^ (1 + n).factorization 2 * (x * y)) := by
      rw [Nat.mul_sub_left_distrib, show 2 ^ (1 + n).factorization 2 * (6 * x * y) =
          2 * (3 * 2 ^ (1 + n).factorization 2 * (x * y)) by ring,
        show 2 ^ (1 + n).factorization 2 * 2 = 2 * 2 ^ (1 + n).factorization 2 by ring]
      refine Nat.sub_add_cancel ?_
      calc 2 * 2 ^ (1 + n).factorization 2
          ≤ 2 * (3 * 2 ^ (1 + n).factorization 2 * 1) := by omega
        _ ≤ 2 * (3 * 2 ^ (1 + n).factorization 2 * (x * y)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by omega))
    omega
  rw [pow_add] at h2n1_le
  have h6xy : 6 * x * y - 2 ≤ 2 ^ E_out :=
    Nat.le_of_mul_le_mul_left (hlhs_le.trans h2n1_le) (by positivity)
  set M := 2 ^ (Uc.factorization 2 + ∑ l ∈ T \ C, (1 + l).factorization 2)
  refine ⟨h6xy, ?_, ?_⟩
  · intro hx4_1
    have hx_f2_eq1 : (1 + x).factorization 2 = 1 := by
      have h2_1x : 2 ∣ 1 + x := by omega
      have hn4_1x : ¬ 2 ^ 2 ∣ 1 + x := by norm_num; omega
      have hge1 := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp h2_1x
      have hlt2 := mt (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr hn4_1x
      omega
    have h6xy_H1 : 6 * x * y - 2 ≤ 2 ^ (Uc.factorization 2 + 1 + (1 + y).factorization 2 +
        ∑ l ∈ T \ C, (1 + l).factorization 2) := by
      dsimp only [E_out] at h6xy
      rwa [hx_f2_eq1] at h6xy
    refine ⟨h6xy_H1, ?_⟩
    have hpow_y_le : 2 ^ (1 + y).factorization 2 ≤ 1 + y :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (1 + y) 2)
    have hpow_split : 2 ^ (Uc.factorization 2 + 1 + (1 + y).factorization 2 +
        ∑ l ∈ T \ C, (1 + l).factorization 2) =
        2 * M * 2 ^ (1 + y).factorization 2 := by
      dsimp only [M]
      rw [show Uc.factorization 2 + 1 + (1 + y).factorization 2 +
            ∑ l ∈ T \ C, (1 + l).factorization 2 =
          1 + (Uc.factorization 2 + ∑ l ∈ T \ C, (1 + l).factorization 2) +
            (1 + y).factorization 2 by ring,
        pow_add, pow_add, pow_one]
    have hmul7 : 7 * (6 * x * y - 2) ≤ 16 * M * y := by
      calc 7 * (6 * x * y - 2)
          ≤ 7 * (2 * M * 2 ^ (1 + y).factorization 2) :=
            Nat.mul_le_mul_left 7 (hpow_split ▸ h6xy_H1)
        _ ≤ 7 * (2 * M * (1 + y)) :=
            Nat.mul_le_mul_left 7 (Nat.mul_le_mul_left (2 * M) hpow_y_le)
        _ = 2 * M * (7 * (1 + y)) := by ring
        _ ≤ 2 * M * (8 * y) := Nat.mul_le_mul_left (2 * M) (by omega)
        _ = 16 * M * y := by ring
    have hstrict_y : (41 * x) * y < (16 * M) * y := by
      have hxy35 : 35 ≤ x * y := Nat.mul_le_mul hx5 hy7
      have h41 : (41 * x) * y < 7 * (6 * x * y - 2) := by
        rw [Nat.mul_sub_left_distrib, show 7 * (6 * x * y) = 41 * (x * y) + x * y by ring,
          show (41 * x) * y = 41 * (x * y) by ring]
        omega
      exact lt_of_lt_of_le h41 hmul7
    exact lt_of_mul_lt_mul_right hstrict_y (by omega)
  · intro hx7 hy11
    set ux := (1 + x) / 2 ^ (1 + x).factorization 2
    set uy := (1 + y) / 2 ^ (1 + y).factorization 2
    have hux_eq : ux * 2 ^ (1 + x).factorization 2 = 1 + x :=
      Nat.div_mul_cancel (Nat.ordProj_dvd (1 + x) 2)
    have huy_eq : uy * 2 ^ (1 + y).factorization 2 = 1 + y :=
      Nat.div_mul_cancel (Nat.ordProj_dvd (1 + y) 2)
    have hpow_split : 2 ^ E_out =
        M * 2 ^ (1 + x).factorization 2 * 2 ^ (1 + y).factorization 2 := by
      dsimp only [E_out, M]
      rw [show Uc.factorization 2 + (1 + x).factorization 2 +
            (1 + y).factorization 2 + ∑ l ∈ T \ C, (1 + l).factorization 2 =
          (Uc.factorization 2 + ∑ l ∈ T \ C, (1 + l).factorization 2) +
            (1 + x).factorization 2 + (1 + y).factorization 2 by ring,
        pow_add, pow_add]
    have hmul77 : 77 * (ux * uy) * (6 * x * y - 2) ≤ 96 * M * (x * y) := by
      calc 77 * (ux * uy) * (6 * x * y - 2)
          ≤ 77 * (ux * uy) * (M * 2 ^ (1 + x).factorization 2 * 2 ^ (1 + y).factorization 2) :=
            Nat.mul_le_mul_left _ (hpow_split ▸ h6xy)
        _ = M * (7 * (ux * 2 ^ (1 + x).factorization 2)) *
              (11 * (uy * 2 ^ (1 + y).factorization 2)) := by ring
        _ = M * (7 * (1 + x)) * (11 * (1 + y)) := by rw [hux_eq, huy_eq]
        _ ≤ M * (8 * x) * (12 * y) := by
            apply Nat.mul_le_mul
            · exact Nat.mul_le_mul_left M (by omega)
            · omega
        _ = 96 * M * (x * y) := by ring
    have h460_le : (460 * ux * uy) * (x * y) ≤ (96 * M) * (x * y) := by
      have hxy77 : 77 ≤ x * y := Nat.mul_le_mul hx7 hy11
      have hle460 : (460 * ux * uy) * (x * y) ≤ 77 * (ux * uy) * (6 * x * y - 2) := by
        have h2_77 : 77 * (ux * uy) * 2 ≤ 2 * (ux * uy) * (x * y) := by
          rw [show 77 * (ux * uy) * 2 = 2 * (ux * uy) * 77 by ring]
          exact Nat.mul_le_mul_left _ hxy77
        rw [Nat.mul_sub_left_distrib,
          show 77 * (ux * uy) * (6 * x * y) =
            (460 * ux * uy) * (x * y) + 2 * (ux * uy) * (x * y) by ring]
        omega
      exact hle460.trans (by simpa [mul_assoc] using hmul77)
    have hxy_pos : 0 < x * y := Nat.mul_pos (by omega) (by omega)
    have hdiv_xy : 460 * ux * uy ≤ 96 * M :=
      Nat.le_of_mul_le_mul_right h460_le hxy_pos
    have h4 : 4 * (115 * ux * uy) ≤ 4 * (24 * M) := by
      rw [show 4 * (115 * ux * uy) = 460 * ux * uy by ring,
        show 4 * (24 * M) = 96 * M by ring]
      exact hdiv_xy
    exact Nat.le_of_mul_le_mul_left h4 (by norm_num)

/- Section 4: Hypotheses H1 (x ≡ 1 mod 4) and H2 (x ≡ 3 mod 4), Main, and Lossless Equivalence -/

def H1 : Prop :=
  ∀ c : ℕ, 9 ≤ c → Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) →
  let Uc := ∏ l ∈ c.primeFactors, (1 + l ^ c.factorization l)
  3 * Uc < 4 * c →
  ∃ K : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
    let b := 2 ^ a * c
    let u := ∏ l ∈ b.primeFactors, (1 + l ^ b.factorization l)
    let m := ∏ l ∈ T, l
    let A := u * (∏ l ∈ T, (1 + l))
    let B := (2 * b) * m
    let n := A / (A.gcd B)
    let v := B / (A.gcd B)
    let k := (n + 1).gcd v
    let P := (n + 1) / k
    let x := P.minFac
    let y := P / x
    let W := insert n (insert x (insert y T))
    5 ≤ a → 5 ≤ x → x % 4 = 1 → x < y → 7 ≤ y → 209 ≤ n →
    n.Prime → ¬ n ∣ 2 ^ a + 1 → k.Coprime m → 2 ∣ k → k ∣ 2 * b →
    x ≠ n → y ≠ n → x ∉ T → y ∉ T → n ∉ T →
    P = x * y → v = k * ((1 + x) * (1 + y)) →
    4 ≤ W.card → W ⊆ Finset.Icc 3 u → (∀ l ∈ W, l.Prime ∧ ¬ l ∣ b) →
    (1 + 2 ^ a) * Uc * (∏ l ∈ W, (1 + l)) = 2 * b * (∏ l ∈ W, l) →
    Uc.factorization 2 + ∑ l ∈ W, (1 + l).factorization 2 = a + 1 →
    (∃ p ∈ c.primeFactors, p ∣ k ∧
      (1 + 2 ^ a).factorization p + Uc.factorization p +
        (∑ l ∈ T, (1 + l).factorization p) + k.factorization p +
        (1 + x).factorization p + (1 + y).factorization p = c.factorization p ∧
      ∃ C ⊆ T, ∃ q ∈ C,
        1 ≤ C.card ∧ (∃ l ∈ C, n ∣ 1 + l) ∧ (∀ l ∈ C, n < l ∧ l ≤ q) ∧
        q ∣ 2 ^ a + 1 ∧ ¬ q ∣ Uc ∧ (T \ C).Nonempty ∧
        2 ^ (∑ l ∈ C, (1 + l).factorization 2) * (n - 1) ≤ q - 1 ∧
        (C.card + 3 ≤ p ∨ (∃ l ∈ C, 4 ∣ 1 + l) ∨
          3 * 2 ^ (∑ l ∈ C, (1 + l).factorization 2) * (n - 1) ≤ q - 1) ∧
        3432 * (∏ l ∈ T \ C, (1 + l)) > 3605 * (∏ l ∈ T \ C, l) ∧
        6 * x * y - 2 ≤ 2 ^ (Uc.factorization 2 + 1 + (1 + y).factorization 2 +
          ∑ l ∈ T \ C, (1 + l).factorization 2) ∧
        41 * x < 16 * 2 ^ (Uc.factorization 2 + ∑ l ∈ T \ C, (1 + l).factorization 2)) →
    x ≤ K

def H2 : Prop :=
  ∀ c : ℕ, 9 ≤ c → Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) →
  let Uc := ∏ l ∈ c.primeFactors, (1 + l ^ c.factorization l)
  3 * Uc < 4 * c →
  ∃ K : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
    let b := 2 ^ a * c
    let u := ∏ l ∈ b.primeFactors, (1 + l ^ b.factorization l)
    let m := ∏ l ∈ T, l
    let A := u * (∏ l ∈ T, (1 + l))
    let B := (2 * b) * m
    let n := A / (A.gcd B)
    let v := B / (A.gcd B)
    let k := (n + 1).gcd v
    let P := (n + 1) / k
    let x := P.minFac
    let y := P / x
    let W := insert n (insert x (insert y T))
    5 ≤ a → 7 ≤ x → x % 4 = 3 → x < y → 11 ≤ y → 461 ≤ n →
    n.Prime → ¬ n ∣ 2 ^ a + 1 → k.Coprime m → 2 ∣ k → k ∣ 2 * b →
    x ≠ n → y ≠ n → x ∉ T → y ∉ T → n ∉ T →
    P = x * y → v = k * ((1 + x) * (1 + y)) →
    4 ≤ W.card → W ⊆ Finset.Icc 3 u → (∀ l ∈ W, l.Prime ∧ ¬ l ∣ b) →
    (1 + 2 ^ a) * Uc * (∏ l ∈ W, (1 + l)) = 2 * b * (∏ l ∈ W, l) →
    Uc.factorization 2 + ∑ l ∈ W, (1 + l).factorization 2 = a + 1 →
    (∃ p ∈ c.primeFactors, p ∣ k ∧
      (1 + 2 ^ a).factorization p + Uc.factorization p +
        (∑ l ∈ T, (1 + l).factorization p) + k.factorization p +
        (1 + x).factorization p + (1 + y).factorization p = c.factorization p ∧
      ∃ C ⊆ T, ∃ q ∈ C,
        1 ≤ C.card ∧ (∃ l ∈ C, n ∣ 1 + l) ∧ (∀ l ∈ C, n < l ∧ l ≤ q) ∧
        q ∣ 2 ^ a + 1 ∧ ¬ q ∣ Uc ∧ (T \ C).Nonempty ∧
        2 ^ (∑ l ∈ C, (1 + l).factorization 2) * (n - 1) ≤ q - 1 ∧
        (C.card + 3 ≤ p ∨ (∃ l ∈ C, 4 ∣ 1 + l) ∨
          3 * 2 ^ (∑ l ∈ C, (1 + l).factorization 2) * (n - 1) ≤ q - 1) ∧
        624 * (∏ l ∈ T \ C, (1 + l)) > 721 * (∏ l ∈ T \ C, l) ∧
        6 * x * y - 2 ≤ 2 ^ (Uc.factorization 2 + (1 + x).factorization 2 +
          (1 + y).factorization 2 + ∑ l ∈ T \ C, (1 + l).factorization 2) ∧
        115 * ((1 + x) / 2 ^ (1 + x).factorization 2) *
          ((1 + y) / 2 ^ (1 + y).factorization 2) ≤
          24 * 2 ^ (Uc.factorization 2 + ∑ l ∈ T \ C, (1 + l).factorization 2)) →
    x ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H1_R1.H3 := by
  intro h1 h2 c hc hpow
  set Uc := ∏ l ∈ c.primeFactors, (1 + l ^ c.factorization l)
  have hUc_euler : 3 * Uc < 4 * c := three_mul_Uc_lt_four_mul_c hc hpow
  by_cases hc9 : 9 ≤ c
  · obtain ⟨K1, hK1⟩ := h1 c hc9 hc hpow hUc_euler
    obtain ⟨K2, hK2⟩ := h2 c hc9 hc hpow hUc_euler
    refine ⟨max (max 3 Uc) (max K1 K2), ?_⟩
    intro a T
    dsimp only
    intro ha hnp hnd hkcop hmeta hT_src h2k hk_2b hpk
    rcases hmeta with ⟨hxy, hxn, hyn, hxT, hyT, hnT, hPxy, hvden, hW4, hWI, hWp⟩
    rcases hpk with ⟨p, hpc, hpk⟩
    set b := 2 ^ a * c
    set u := ∏ l ∈ b.primeFactors, (1 + l ^ b.factorization l)
    set m := ∏ l ∈ T, l
    set A := u * ∏ l ∈ T, (1 + l)
    set B := 2 * b * m
    set g := A.gcd B
    set n := A / g
    set v := B / g
    set k := (n + 1).gcd v
    set P := (n + 1) / k
    set x := P.minFac
    set y := P / x
    set W := insert n (insert x (insert y T))
    set Kmax := max (max 3 Uc) (max K1 K2)
    have hnW : n ∈ W := Finset.mem_insert_self _ _
    have hxW : x ∈ W := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hyW : y ∈ W := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have h2b : 2 ∣ b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
    have hW_odd : ∀ l ∈ W, l.Prime ∧ Odd l ∧ 3 ≤ l ∧ l ≤ u := by
      intro l hl
      have hlp := (hWp l hl).1
      have hl2 : l ≠ 2 := fun h => (hWp l hl).2 (h ▸ h2b)
      have hlo := hlp.odd_of_ne_two hl2
      obtain ⟨hl3, hlu⟩ := Finset.mem_Icc.mp (hWI hl)
      exact ⟨hlp, hlo, hl3, hlu⟩
    have hxp : x.Prime := (hW_odd x hxW).1
    have hyp : y.Prime := (hW_odd y hyW).1
    have hx3 : 3 ≤ x := (hW_odd x hxW).2.2.1
    have hy3 : 3 ≤ y := (hW_odd y hyW).2.2.1
    have hx_le_y : x ≤ y := Nat.minFac_le_of_dvd hyp.two_le ⟨x, by rw [hPxy, mul_comm]⟩
    have hx_lt_y : x < y := lt_of_le_of_ne hx_le_y hxy
    have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left v (Nat.succ_pos n)
    have hvk_sub : v / k - P = 1 + x + y := by
      rw [hvden, Nat.mul_div_cancel_left _ hk_pos, hPxy,
        show (1 + x) * (1 + y) = 1 + x + y + x * y by ring]
      omega
    have hbound_of_x : ∀ M : ℕ, M ≤ Kmax → x ≤ M → P ≤ Kmax * (v / k - P) := by
      intro M hMK hxM
      rw [hvk_sub, hPxy]
      calc x * y ≤ M * y := Nat.mul_le_mul_right y hxM
        _ ≤ Kmax * y := Nat.mul_le_mul_right y hMK
        _ ≤ Kmax * (1 + x + y) := Nat.mul_le_mul_left Kmax (by omega)
    by_cases hx_eq3 : x = 3
    · exact hbound_of_x 3 ((le_max_left 3 Uc).trans (le_max_left _ _)) hx_eq3.le
    have hx5 : 5 ≤ x := by obtain ⟨rx, hrx⟩ := (hW_odd x hxW).2.1; omega
    have hy7 : 7 ≤ y := by
      obtain ⟨rx, hrx⟩ := (hW_odd x hxW).2.1
      obtain ⟨ry, hry⟩ := (hW_odd y hyW).2.1
      omega
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpc
    have hp_dvd_c : p ∣ c := Nat.dvd_of_mem_primeFactors hpc
    have hp_dvd_b : p ∣ b := dvd_mul_of_dvd_right hp_dvd_c (2 ^ a)
    have hp_odd : Odd p := by
      refine hpp.odd_of_ne_two ?_
      rintro rfl
      obtain ⟨d, hd⟩ := hp_dvd_c
      obtain ⟨r, hr⟩ := hc
      omega
    have hp3 : 3 ≤ p := by have := hpp.two_le; obtain ⟨r, hr⟩ := hp_odd; omega
    have hk_n1 : k ∣ n + 1 := Nat.gcd_dvd_left (n + 1) v
    have hkP : k * (x * y) = n + 1 := by
      rw [← hPxy, mul_comm]; exact Nat.div_mul_cancel hk_n1
    have hu_eq : u = (1 + 2 ^ a) * Uc :=
      OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H1_R1.u_split (by omega) hc
    have hcompl : A * ((1 + n) * ((1 + x) * (1 + y))) = B * (n * (x * y)) :=
      OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2.complete hPxy hvden
    have hn_not_xyT : n ∉ insert x (insert y T) := by simp [hxn.symm, hyn.symm, hnT]
    have hx_not_yT : x ∉ insert y T := by simp [hxy, hxT]
    have hprodW_1 : ∏ l ∈ W, (1 + l) = (1 + n) * ((1 + x) * ((1 + y) * ∏ l ∈ T, (1 + l))) := by
      simp only [W, Finset.prod_insert hn_not_xyT, Finset.prod_insert hx_not_yT,
        Finset.prod_insert hyT]
    have hprodW_id : ∏ l ∈ W, l = n * (x * (y * m)) := by
      simp only [W, m, Finset.prod_insert hn_not_xyT, Finset.prod_insert hx_not_yT,
        Finset.prod_insert hyT]
    have hmaster : (1 + 2 ^ a) * Uc * (∏ l ∈ W, (1 + l)) = 2 * b * (∏ l ∈ W, l) := by
      rw [hprodW_1, hprodW_id]
      calc (1 + 2 ^ a) * Uc * ((1 + n) * ((1 + x) * ((1 + y) * ∏ l ∈ T, (1 + l))))
          = (u * ∏ l ∈ T, (1 + l)) * ((1 + n) * ((1 + x) * (1 + y))) := by
              rw [hu_eq]; ring
        _ = B * (n * (x * y)) := hcompl
        _ = 2 * b * (n * (x * (y * m))) := by dsimp only [B]; ring
    have hUc0 : Uc ≠ 0 := (Finset.prod_pos fun l _ => by positivity).ne'
    have hp_not_W : ∀ l ∈ W, ¬ p ∣ l := fun l hl hpl => by
      have heq := (Nat.prime_dvd_prime_iff_eq hpp (hW_odd l hl).1).mp hpl
      exact (hWp l hl).2 (heq ▸ hp_dvd_b)
    obtain ⟨hn1_fac2, h2adic, hpadic⟩ :=
      valuation_conservation (by omega : 1 ≤ a) hc hUc0 hk_pos.ne'
        (hW_odd x hxW).2.1 (hW_odd y hyW).2.1
        (fun l hl => ⟨(hW_odd l hl).1, (hW_odd l hl).2.1⟩)
        hpp hp_odd hp_not_W hxW hyW hkP hprodW_1 hmaster
    have hk_fac2_pos : 1 ≤ (1 + n).factorization 2 := by
      rw [hn1_fac2]
      exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hk_pos.ne').mp h2k
    have hp_pow2_dvd_k : p * 2 ^ (1 + n).factorization 2 ∣ k := by
      have hcop_p2 : Nat.Coprime p (2 ^ (1 + n).factorization 2) :=
        (Nat.coprime_two_right.mpr hp_odd).pow_right _
      refine hcop_p2.mul_dvd_of_dvd_of_dvd hpk ?_
      rw [hn1_fac2]; exact Nat.ordProj_dvd k 2
    have hk_ge_pow : 3 * 2 ^ (1 + n).factorization 2 ≤ k := by
      calc 3 * 2 ^ (1 + n).factorization 2
          ≤ p * 2 ^ (1 + n).factorization 2 := Nat.mul_le_mul_right _ hp3
        _ ≤ k := Nat.le_of_dvd hk_pos hp_pow2_dvd_k
    have hk6 : 6 ≤ k := by
      have : 2 ≤ 2 ^ (1 + n).factorization 2 := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (1 + n).factorization 2 := Nat.pow_le_pow_right (by norm_num) hk_fac2_pos
      omega
    have hn209 : 209 ≤ n := by
      have h35 : 35 ≤ x * y := Nat.mul_le_mul hx5 hy7
      have h210 : 210 ≤ k * (x * y) := Nat.mul_le_mul hk6 h35
      omega
    have hT_W : ∀ q ∈ T, q ∈ W := fun q hq =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq))
    have hstep_T : ∀ q ∈ T, n < q → q ∣ (1 + 2 ^ a) * Uc ∨ ∃ q' ∈ T, q ∣ 1 + q' :=
      supplier_step_W (hW_odd n hnW).2.1 hk6 hx3 hy3 hkP hT_W
        (fun l hl => ⟨(hW_odd l hl).1, (hW_odd l hl).2.1⟩) hprodW_1 hmaster
    obtain ⟨l₁, hl₁T, hnl₁⟩ := hT_src
    have hT_le_u : ∀ q ∈ T, q ≤ u := fun q hq => (hW_odd q (hT_W q hq)).2.2.2
    have hT_odd3 : ∀ q ∈ T, Odd q ∧ 3 ≤ q := fun q hq =>
      ⟨(hW_odd q (hT_W q hq)).2.1, (hW_odd q (hT_W q hq)).2.2.1⟩
    obtain ⟨hn_lt_l₁, -, -, -⟩ :=
      step_even_mult (hW_odd n hnW).2.1 (hW_odd n hnW).2.2.1 (hT_odd3 l₁ hl₁T).1 hnl₁
    obtain ⟨L, hne, hhead, hL_sub_T, hL_ch, hlast_exit⟩ :=
      build_supplier_list hT_le_u hT_odd3 hstep_T (u - l₁) l₁ hl₁T hn_lt_l₁ le_rfl
    have hnL_ch : List.IsChain (fun q₁ q₂ => q₁ ∣ 1 + q₂) (n :: L) := by
      cases L with
      | nil => exact absurd rfl hne
      | cons r₀ tl =>
        simp only [List.head_cons] at hhead
        subst hhead
        exact List.isChain_cons_cons.mpr ⟨hnl₁, hL_ch⟩
    obtain ⟨hL_bounds, hL_pair, hL_2ch, hL_2adic, hL_tri⟩ :=
      isChain_dvd_props L hne n (hW_odd n hnW).2.1 (hW_odd n hnW).2.2.1
        (fun q hq => hT_odd3 q (hL_sub_T q hq)) hnL_ch
    have hL_nodup : L.Nodup := hL_pair.imp ne_of_lt
    set C := L.toFinset
    set qtop := L.getLast hne
    have hC_sub_T : C ⊆ T := fun q hq => hL_sub_T q (List.mem_toFinset.mp hq)
    have hqtop_mem_L : qtop ∈ L := List.getLast_mem hne
    have hqtop_mem_C : qtop ∈ C := List.mem_toFinset.mpr hqtop_mem_L
    have hqtop_p : qtop.Prime := (hW_odd qtop (hT_W qtop (hC_sub_T hqtop_mem_C))).1
    by_cases hqtop_Uc : qtop ∣ Uc
    · have hqtop_le_Uc : qtop ≤ Uc := Nat.le_of_dvd (Nat.pos_of_ne_zero hUc0) hqtop_Uc
      have hn_lt_qtop : n < qtop := (hL_bounds qtop hqtop_mem_L).1
      have hP_le_Uc : P ≤ Uc := by
        have : P ≤ n + 1 := Nat.div_le_self (n + 1) k
        omega
      rw [hvk_sub]
      calc P ≤ Uc := hP_le_Uc
        _ ≤ Kmax := (le_max_right 3 Uc).trans (le_max_left _ _)
        _ ≤ Kmax * (1 + x + y) := Nat.le_mul_of_pos_right _ (by omega)
    have hqtop_2a1 : qtop ∣ 2 ^ a + 1 := by
      rcases hqtop_p.dvd_mul.mp hlast_exit with h12a | hUc
      · rwa [add_comm] at h12a
      · exact absurd hUc hqtop_Uc
    have hC_card_eq : C.card = L.length := List.toFinset_card_of_nodup hL_nodup
    have hC_card_pos : 1 ≤ C.card := by
      rw [hC_card_eq]; exact List.length_pos_iff_ne_nil.mpr hne
    have hl₁_mem_C : l₁ ∈ C := by
      apply List.mem_toFinset.mpr; rw [← hhead]; exact List.head_mem hne
    have hC_sum_f2 : ∑ l ∈ C, (1 + l).factorization 2 =
        (L.map (fun q => (1 + q).factorization 2)).sum :=
      sum_toFinset_of_nodup hL_nodup (fun q => (1 + q).factorization 2)
    have hC_2adic : 2 ^ (∑ l ∈ C, (1 + l).factorization 2) * (n - 1) ≤ qtop - 1 := by
      rwa [hC_sum_f2]
    have hC_tri : C.card + 3 ≤ p ∨ (∃ l ∈ C, 4 ∣ 1 + l) ∨
        3 * 2 ^ (∑ l ∈ C, (1 + l).factorization 2) * (n - 1) ≤ qtop - 1 := by
      rcases hL_tri with heq2 | ⟨q, hqL, h4⟩ | h3x
      · left; rw [hC_card_eq]
        exact isChain_eq2_cunningham_trap (by omega) hpp hp_odd (hpk.trans hk_n1) hp_dvd_b
          (fun q hq => hWp q (hT_W q (hL_sub_T q hq))) heq2
      · exact Or.inr (Or.inl ⟨q, List.mem_toFinset.mpr hqL, h4⟩)
      · right; right; rwa [hC_sum_f2]
    have hchain_abund : ((1 + n : ℕ) : ℝ) * (∏ l ∈ C, ((1 + l : ℕ) : ℝ)) ≤
        (104 / 103 : ℝ) * ((n : ℝ) * (∏ l ∈ C, (l : ℝ))) := by
      have htel := chain_abundancy_telescope L n 208 (by norm_num) (by omega) hL_2ch
      have hexp104 : Real.exp (2 / (208 : ℝ) - 1 / ((208 : ℝ) * (2 : ℝ) ^ L.length)) ≤ 104 / 103 := by
        have hle1 : 2 / (208 : ℝ) - 1 / ((208 : ℝ) * (2 : ℝ) ^ L.length) ≤ 1 / 104 := by
          have : (0 : ℝ) ≤ 1 / ((208 : ℝ) * (2 : ℝ) ^ L.length) := by positivity
          linarith
        calc Real.exp (2 / (208 : ℝ) - 1 / ((208 : ℝ) * (2 : ℝ) ^ L.length))
            ≤ Real.exp (1 / 104 : ℝ) := Real.exp_le_exp.mpr hle1
          _ ≤ 1 / (1 - 1 / 104 : ℝ) := exp_le_inv_one_sub (by norm_num)
          _ = 104 / 103 := by norm_num
      have hprod_eq : ∏ l ∈ C, (1 + 1 / (l : ℝ)) =
          (L.map (fun q : ℕ => 1 + 1 / (q : ℝ))).prod :=
        prod_toFinset_of_nodup_real hL_nodup (fun q : ℕ => 1 + 1 / (q : ℝ))
      have htot : (1 + 1 / (n : ℝ)) * ∏ l ∈ C, (1 + 1 / (l : ℝ)) ≤ 104 / 103 := by
        rw [hprod_eq]; exact htel.trans hexp104
      have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnp.pos
      have hC_pos_r : (0 : ℝ) < ∏ l ∈ C, (l : ℝ) :=
        Finset.prod_pos fun l hl => by
          have := (hT_odd3 l (hC_sub_T hl)).2
          exact_mod_cast (by omega : 0 < l)
      have hlhs_eq : ((1 + n : ℕ) : ℝ) * (∏ l ∈ C, ((1 + l : ℕ) : ℝ)) =
          ((1 + 1 / (n : ℝ)) * ∏ l ∈ C, (1 + 1 / (l : ℝ))) *
            ((n : ℝ) * ∏ l ∈ C, (l : ℝ)) := by
        have h1n : ((1 + n : ℕ) : ℝ) = (1 + 1 / (n : ℝ)) * (n : ℝ) := by
          push_cast; field_simp; ring
        have h1C : (∏ l ∈ C, ((1 + l : ℕ) : ℝ)) =
            (∏ l ∈ C, (1 + 1 / (l : ℝ))) * (∏ l ∈ C, (l : ℝ)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun l hl => ?_
          have hl0 : (0 : ℝ) < (l : ℝ) := by
            have := (hT_odd3 l (hC_sub_T hl)).2
            exact_mod_cast (by omega : 0 < l)
          push_cast; field_simp; ring
        rw [h1n, h1C]; ring
      rw [hlhs_eq]
      exact (mul_le_mul_of_nonneg_right htot (mul_pos hn_pos_r hC_pos_r).le).trans_eq (by ring)
    have hC_pos1 : ∀ l ∈ C, 1 ≤ l := fun l hl => by
      have := (hT_odd3 l (hC_sub_T hl)).2; omega
    have hexcess_5_7 : 3605 * (∏ l ∈ T \ C, l) < 3432 * (∏ l ∈ T \ C, (1 + l)) :=
      off_chain_abundancy_excess ha hc.pos hUc_euler hnp.pos hxp.pos hyp.pos
        hC_sub_T hC_pos1 hchain_abund hprodW_1 hprodW_id hmaster
        (by omega) (by omega) hx5 hy7 (by omega) (by norm_num)
    have hTC_nonempty : (T \ C).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; rw [hemp] at hexcess_5_7; simp at hexcess_5_7
    have hW_sum_split : ∑ l ∈ W, (1 + l).factorization 2 =
        (1 + n).factorization 2 + (1 + x).factorization 2 + (1 + y).factorization 2 +
          (∑ l ∈ T \ C, (1 + l).factorization 2) + (∑ l ∈ C, (1 + l).factorization 2) := by
      simp only [W, Finset.sum_insert hn_not_xyT, Finset.sum_insert hx_not_yT,
        Finset.sum_insert hyT, ← Finset.sum_sdiff hC_sub_T]
      ring
    obtain ⟨h6xy_bound, hcomp_H1, hcomp_H2⟩ :=
      chain_2adic_compression hnp.pos hx5 hy7 hk_fac2_pos hk_ge_pow hkP
        hqtop_2a1 hC_2adic hW_sum_split h2adic
    have hx_mod4 : x % 4 = 1 ∨ x % 4 = 3 := by
      obtain ⟨rx, hrx⟩ := (hW_odd x hxW).2.1; omega
    rcases hx_mod4 with hx4_1 | hx4_3
    · obtain ⟨h6xy_H1, h41x_lt⟩ := hcomp_H1 hx4_1
      have hx_le_K1 : x ≤ K1 :=
        hK1 a T ha hx5 hx4_1 hx_lt_y hy7 hn209 hnp hnd hkcop h2k hk_2b
          hxn hyn hxT hyT hnT hPxy hvden hW4 hWI hWp hmaster h2adic
          ⟨p, hpc, hpk, hpadic, C, hC_sub_T, qtop, hqtop_mem_C, hC_card_pos,
            ⟨l₁, hl₁_mem_C, hnl₁⟩,
            fun l hl => hL_bounds l (List.mem_toFinset.mp hl),
            hqtop_2a1, hqtop_Uc, hTC_nonempty, hC_2adic, hC_tri,
            hexcess_5_7, h6xy_H1, h41x_lt⟩
      exact hbound_of_x K1 ((le_max_left K1 K2).trans (le_max_right _ _)) hx_le_K1
    · have hx7 : 7 ≤ x := by omega
      have hy11 : 11 ≤ y := by
        by_contra hlt11
        have : y = 8 ∨ y = 9 ∨ y = 10 := by omega
        rcases this with hy | hy | hy <;> · rw [hy] at hyp; norm_num at hyp
      have hn461 : 461 ≤ n := by
        have h77 : 77 ≤ x * y := Nat.mul_le_mul hx7 hy11
        have h462 : 462 ≤ k * (x * y) := Nat.mul_le_mul hk6 h77
        omega
      have hexcess_7_11 : 721 * (∏ l ∈ T \ C, l) < 624 * (∏ l ∈ T \ C, (1 + l)) :=
        off_chain_abundancy_excess ha hc.pos hUc_euler hnp.pos hxp.pos hyp.pos
          hC_sub_T hC_pos1 hchain_abund hprodW_1 hprodW_id hmaster
          (by omega) (by omega) hx7 hy11 (by omega) (by norm_num)
      have h115_bound := hcomp_H2 hx7 hy11
      have hx_le_K2 : x ≤ K2 :=
        hK2 a T ha hx7 hx4_3 hx_lt_y hy11 hn461 hnp hnd hkcop h2k hk_2b
          hxn hyn hxT hyT hnT hPxy hvden hW4 hWI hWp hmaster h2adic
          ⟨p, hpc, hpk, hpadic, C, hC_sub_T, qtop, hqtop_mem_C, hC_card_pos,
            ⟨l₁, hl₁_mem_C, hnl₁⟩,
            fun l hl => hL_bounds l (List.mem_toFinset.mp hl),
            hqtop_2a1, hqtop_Uc, hTC_nonempty, hC_2adic, hC_tri,
            hexcess_7_11, h6xy_bound, h115_bound⟩
      exact hbound_of_x K2 ((le_max_right K1 K2).trans (le_max_right _ _)) hx_le_K2
  · refine ⟨0, ?_⟩
    intro a T
    dsimp only
    intro _ _ _ _ _ _ _ _ ⟨p, hpc, _⟩
    exfalso
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpc
    have hp_odd : Odd p := by
      refine hpp.odd_of_ne_two ?_
      rintro rfl
      obtain ⟨d, hd⟩ := Nat.dvd_of_mem_primeFactors hpc
      obtain ⟨r, hr⟩ := hc
      omega
    have hp3 : 3 ≤ p := by have := hpp.two_le; obtain ⟨r, hr⟩ := hp_odd; omega
    have he2 : 2 ≤ c.factorization p := hpow p hpc
    have hp2_dvd : p ^ 2 ∣ c :=
      (Nat.pow_dvd_pow p he2).trans (Nat.ordProj_dvd c p)
    have h9_le : 9 ≤ c := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
        _ ≤ c := Nat.le_of_dvd hc.pos hp2_dvd
    exact hc9 h9_le

theorem lossless_equivalence :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H1_R1.H3 ↔ (H1 ∧ H2) := by
  refine ⟨fun h3 => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => main h1 h2⟩
  · intro c _ hc hpow _ _
    obtain ⟨K₀, hK₀⟩ := h3 c hc hpow
    refine ⟨2 * K₀, ?_⟩
    intro a T
    dsimp only
    intro ha hx5 _ hx_lt_y hy7 _ hnp hnd hkcop h2k hk_2b
      hxn hyn hxT hyT hnT hPxy hvden hW4 hWI hWp _ _
      ⟨p, hpc, hpk, _, C, hC_sub_T, _, _, _, ⟨l₁, hl₁C, hnl₁⟩, _, _, _, _, _, _, _, _, _⟩
    have hP_le := hK₀ a T ha hnp hnd hkcop
      ⟨hx_lt_y.ne, hxn, hyn, hxT, hyT, hnT, hPxy, hvden, hW4, hWI, hWp⟩
      ⟨l₁, hC_sub_T hl₁C, hnl₁⟩ h2k hk_2b ⟨p, hpc, hpk⟩
    set b := 2 ^ a * c
    set u := ∏ l ∈ b.primeFactors, (1 + l ^ b.factorization l)
    set m := ∏ l ∈ T, l
    set A := u * ∏ l ∈ T, (1 + l)
    set B := 2 * b * m
    set n := A / A.gcd B
    set v := B / A.gcd B
    set k := (n + 1).gcd v
    set P := (n + 1) / k
    set x := P.minFac
    set y := P / x
    have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left v (Nat.succ_pos n)
    have hvk_sub : v / k - P = 1 + x + y := by
      rw [hvden, Nat.mul_div_cancel_left _ hk_pos, hPxy,
        show (1 + x) * (1 + y) = 1 + x + y + x * y by ring]
      omega
    rw [hvk_sub, hPxy] at hP_le
    have h1xy : 1 + x + y ≤ 2 * y := by omega
    have hmul : x * y ≤ (2 * K₀) * y := by
      calc x * y ≤ K₀ * (1 + x + y) := hP_le
        _ ≤ K₀ * (2 * y) := Nat.mul_le_mul_left K₀ h1xy
        _ = (2 * K₀) * y := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  · intro c _ hc hpow _ _
    obtain ⟨K₀, hK₀⟩ := h3 c hc hpow
    refine ⟨2 * K₀, ?_⟩
    intro a T
    dsimp only
    intro ha hx7 _ hx_lt_y hy11 _ hnp hnd hkcop h2k hk_2b
      hxn hyn hxT hyT hnT hPxy hvden hW4 hWI hWp _ _
      ⟨p, hpc, hpk, _, C, hC_sub_T, _, _, _, ⟨l₁, hl₁C, hnl₁⟩, _, _, _, _, _, _, _, _, _⟩
    have hP_le := hK₀ a T ha hnp hnd hkcop
      ⟨hx_lt_y.ne, hxn, hyn, hxT, hyT, hnT, hPxy, hvden, hW4, hWI, hWp⟩
      ⟨l₁, hC_sub_T hl₁C, hnl₁⟩ h2k hk_2b ⟨p, hpc, hpk⟩
    set b := 2 ^ a * c
    set u := ∏ l ∈ b.primeFactors, (1 + l ^ b.factorization l)
    set m := ∏ l ∈ T, l
    set A := u * ∏ l ∈ T, (1 + l)
    set B := 2 * b * m
    set n := A / A.gcd B
    set v := B / A.gcd B
    set k := (n + 1).gcd v
    set P := (n + 1) / k
    set x := P.minFac
    set y := P / x
    have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left v (Nat.succ_pos n)
    have hvk_sub : v / k - P = 1 + x + y := by
      rw [hvden, Nat.mul_div_cancel_left _ hk_pos, hPxy,
        show (1 + x) * (1 + y) = 1 + x + y + x * y by ring]
      omega
    rw [hvk_sub, hPxy] at hP_le
    have h1xy : 1 + x + y ≤ 2 * y := by omega
    have hmul : x * y ≤ (2 * K₀) * y := by
      calc x * y ≤ K₀ * (1 + x + y) := hP_le
        _ ≤ K₀ * (2 * y) := Nat.mul_le_mul_left K₀ h1xy
        _ = (2 * K₀) * y := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H1_R1_H3_R2
