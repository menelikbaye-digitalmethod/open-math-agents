import OMAReductions.R_Erdos312_erdos_312_R1
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Count
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
Credit: @JoakimMunkhammar.

This contribution was prepared with AI assistance (Codex / GPT-6 Astra Pro).
The parent reduction is by @LDJAI, accepted in open-math-agents PR #17140.
The adapted greedy-packing argument is credited at its lemma below.

This reduction splits the stable-prime target at square multiplicity. The
singleton-multiplicity case is proved here; the sparse and dense repeated-prime
cases remain hypotheses. This file does not prove the full parent hypothesis.
-/

namespace OMA.R_Erdos312_erdos_312_R1_H1_R1

/-- Stable prime multisets with at least two copies of each supported prime,
and with square multiplicity bounded by that prime. -/
def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ (K : ℝ), 1 < K → ∀ A : Multiset ℕ,
    (∀ p ∈ A, Nat.Prime p) →
    (∀ n ∈ A, ∀ p : ℕ, Nat.Prime p → p ∣ n → A.count n < p) →
    (∀ p ∈ A, 2 ≤ A.count p ∧ (A.count p)^2 ≤ p) →
    K < (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum →
    ∃ S ≤ A, 1 - Real.exp (-(c * K)) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1

/-- Stable prime multisets whose square multiplicities exceed their primes. -/
def H2 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ (K : ℝ), 1 < K → ∀ A : Multiset ℕ,
    (∀ p ∈ A, Nat.Prime p) →
    (∀ n ∈ A, ∀ p : ℕ, Nat.Prime p → p ∣ n → A.count n < p) →
    (∀ p ∈ A, p < (A.count p)^2) →
    K < (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum →
    ∃ S ≤ A, 1 - Real.exp (-(c * K)) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1

open scoped BigOperators

@[simp] theorem mass_zero : ((0 : Multiset ℕ).map (fun n : ℕ => (n : ℝ)⁻¹)).sum = 0 := by simp

@[simp] theorem mass_cons (n : ℕ) (A : Multiset ℕ) :
    ((n ::ₘ A).map (fun n : ℕ => (n : ℝ)⁻¹)).sum = (n : ℝ)⁻¹ + ((A).map (fun n : ℕ => (n : ℝ)⁻¹)).sum := by simp

@[simp] theorem mass_add (A B : Multiset ℕ) :
    ((A + B).map (fun n : ℕ => (n : ℝ)⁻¹)).sum = ((A).map (fun n : ℕ => (n : ℝ)⁻¹)).sum + ((B).map (fun n : ℕ => (n : ℝ)⁻¹)).sum := by simp

theorem mass_nonneg (A : Multiset ℕ) : 0 ≤ ((A).map (fun n : ℕ => (n : ℝ)⁻¹)).sum := by
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨n, _, rfl⟩ := Multiset.mem_map.mp hx
  positivity

theorem mass_mono {A B : Multiset ℕ} (h : A ≤ B) : ((A).map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ ((B).map (fun n : ℕ => (n : ℝ)⁻¹)).sum := by
  obtain ⟨C, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [mass_add]
  exact le_add_of_nonneg_right (mass_nonneg C)

/-- Multiset form of the greedy packing argument from the parent reduction,
by @LDJAI, accepted in open-math-agents PR #17140. -/
theorem greedy (A : Multiset ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hA : ∀ n ∈ A, (n : ℝ)⁻¹ ≤ δ) (z : ℝ)
    (hz : 0 ≤ z) (hs : z ≤ ((A).map (fun n : ℕ => (n : ℝ)⁻¹)).sum) :
    ∃ S ≤ A, z - δ < ((S).map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧ ((S).map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ z := by
  induction A using Multiset.induction_on generalizing z with
  | empty =>
    refine ⟨0, le_rfl, ?_, ?_⟩
    · simp only [mass_zero] at hs ⊢
      linarith
    · simpa using hz
  | cons n A ih =>
    by_cases h : z < (n : ℝ)⁻¹
    · refine ⟨0, Multiset.zero_le _, ?_, ?_⟩
      · simp only [mass_zero]
        have hn := hA n (Multiset.mem_cons_self n A)
        linarith
      · simpa using hz
    · have hA' : ∀ k ∈ A, (k : ℝ)⁻¹ ≤ δ :=
        fun k hk => hA k (Multiset.mem_cons_of_mem hk)
      have hs' : z - (n : ℝ)⁻¹ ≤ ((A).map (fun n : ℕ => (n : ℝ)⁻¹)).sum := by
        rw [mass_cons] at hs
        linarith
      obtain ⟨S, hS, hlo, hup⟩ := ih hA' (z - (n : ℝ)⁻¹) (by linarith) hs'
      refine ⟨n ::ₘ S, Multiset.cons_le_cons n hS, ?_, ?_⟩ <;>
        rw [mass_cons] <;> linarith

theorem mass_le_harmonic (A : Multiset ℕ) (M N : ℕ)
    (hA : ∀ n ∈ A, 1 ≤ n ∧ n ≤ N)
    (hm : ∀ n : ℕ, A.count n ≤ M) :
    ((A).map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ (M : ℝ) * (harmonic N : ℝ) := by
  classical
  have hsub : A ≤ M • (Finset.Icc 1 N).val := by
    apply Multiset.le_iff_count.mpr
    intro n
    by_cases hn : n ∈ A
    · have hN : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr (hA n hn)
      rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem
        (Finset.nodup _) (Finset.mem_val.mpr hN), mul_one]
      exact hm n
    · simp [Multiset.count_eq_zero.mpr hn]
  calc
    ((A).map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ ((M • (Finset.Icc 1 N).val).map (fun n : ℕ => (n : ℝ)⁻¹)).sum := mass_mono hsub
    _ = (M : ℝ) * (harmonic N : ℝ) := by
      simp [Multiset.map_nsmul, Multiset.sum_nsmul,
        harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

theorem bounded_multiplicity (M : ℕ) (hM : 1 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : ℝ), 1 < K → ∀ A : Multiset ℕ,
      (∀ n ∈ A, 2 ≤ n) → (∀ n : ℕ, A.count n ≤ M) →
      K < ((A).map (fun n : ℕ => (n : ℝ)⁻¹)).sum →
      ∃ S ≤ A, 1 - Real.exp (-(c * K)) < ((S).map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧ ((S).map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 := by
  classical
  let c : ℝ := 1 / (8 * (M : ℝ))
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hMr
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  intro K hK A hA hm hmass
  have hKp : 0 < K := zero_lt_one.trans hK
  by_cases hsmall : K ≤ 4 * (M : ℝ)
  · have hcoin : ∀ n ∈ A, (n : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
      intro n hn
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2)
        (Nat.cast_le.mpr (hA n hn))
    obtain ⟨S, hS, hlo, hup⟩ := greedy A (1 / 2) (by norm_num) hcoin 1
      zero_le_one (hK.trans hmass).le
    have hcK : c * K ≤ (1 / 2 : ℝ) := by
      dsimp [c]
      rw [one_div_mul_eq_div]
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (M : ℝ))).mpr
      nlinarith
    have he := Real.add_one_le_exp (-(c * K))
    refine ⟨S, hS, ?_, hup⟩
    linarith
  · let X := Real.exp (c * K)
    let B := A.filter (fun n : ℕ => (n : ℝ) ≤ X)
    let C := A.filter (fun n : ℕ => ¬ (n : ℝ) ≤ X)
    have hXp : 0 < X := Real.exp_pos _
    have hX1 : 1 ≤ X := (Real.one_le_exp_iff.mpr (mul_pos hc hKp).le)
    have hBsub : B ≤ A := Multiset.filter_le _ _
    have hCsub : C ≤ A := Multiset.filter_le _ _
    have hBC : B + C = A := Multiset.filter_add_not _ _
    have hB : ((B).map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ (M : ℝ) * (1 + c * K) := by
      have hb := mass_le_harmonic B M ⌊X⌋₊ (by
        intro n hn
        have hnA := Multiset.mem_of_le hBsub hn
        refine ⟨by have := hA n hnA; omega, ?_⟩
        exact (Nat.le_floor_iff hXp.le).mpr (Multiset.mem_filter.mp hn).2)
        (fun n => (Multiset.count_le_of_le n hBsub).trans (hm n))
      have hh := harmonic_floor_le_one_add_log X hX1
      have hl : Real.log X = c * K := Real.log_exp _
      rw [hl] at hh
      exact hb.trans (mul_le_mul_of_nonneg_left hh hMp.le)
    have hMc : (M : ℝ) * c = 1 / 8 := by
      dsimp [c]
      field_simp
    have hCmass : 1 ≤ ((C).map (fun n : ℕ => (n : ℝ)⁻¹)).sum := by
      have ht : ((B).map (fun n : ℕ => (n : ℝ)⁻¹)).sum + ((C).map (fun n : ℕ => (n : ℝ)⁻¹)).sum = ((A).map (fun n : ℕ => (n : ℝ)⁻¹)).sum := by rw [← mass_add, hBC]
      have hlarge : 4 * (M : ℝ) < K := lt_of_not_ge hsmall
      rw [mul_add, mul_one, ← mul_assoc, hMc] at hB
      nlinarith
    have hcoin : ∀ n ∈ C, (n : ℝ)⁻¹ ≤ Real.exp (-(c * K)) := by
      intro n hn
      have hnX : X < (n : ℝ) := lt_of_not_ge (Multiset.mem_filter.mp hn).2
      calc
        (n : ℝ)⁻¹ ≤ X⁻¹ := inv_anti₀ hXp hnX.le
        _ = Real.exp (-(c * K)) := (Real.exp_neg _).symm
    obtain ⟨S, hS, hlo, hup⟩ := greedy C (Real.exp (-(c * K))) (Real.exp_pos _)
      hcoin 1 zero_le_one hCmass
    exact ⟨S, hS.trans hCsub, hlo, hup⟩

theorem stable_submultiset {A B : Multiset ℕ} (hBA : B ≤ A)
    (hA : ∀ n ∈ A, ∀ p : ℕ, Nat.Prime p → p ∣ n → A.count n < p) :
    ∀ n ∈ B, ∀ p : ℕ, Nat.Prime p → p ∣ n → B.count n < p := by
  intro n hn p hp hpn
  exact lt_of_le_of_lt (Multiset.count_le_of_le n hBA)
    (hA n (Multiset.mem_of_le hBA hn) p hp hpn)

theorem exponential_transfer {c d K : ℝ} (hK : 0 ≤ K) (hcd : c ≤ d / 3)
    {A B S : Multiset ℕ} (hSB : S ≤ B) (hBA : B ≤ A)
    (hlo : 1 - Real.exp (-(d * (K / 3))) <
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum)
    (hup : (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1) :
    ∃ T ≤ A, 1 - Real.exp (-(c * K)) <
        (T.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (T.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 := by
  have hprod : c * K ≤ d * (K / 3) := by
    have h := mul_le_mul_of_nonneg_right hcd hK
    nlinarith
  have he : Real.exp (-(d * (K / 3))) ≤ Real.exp (-(c * K)) :=
    Real.exp_le_exp.mpr (neg_le_neg hprod)
  exact ⟨S, hSB.trans hBA, by linarith, hup⟩

/-- Singleton multiplicities are handled unconditionally; the two hypotheses
cover the remaining sparse and dense repetition regimes. -/
theorem main : H1 → H2 → OMA.R_Erdos312_erdos_312_R1.H1 := by
  intro h1 h2
  classical
  obtain ⟨c1, hc1, sparse⟩ := h1
  obtain ⟨c2, hc2, dense⟩ := h2
  obtain ⟨c0, hc0, single⟩ := bounded_multiplicity 1 (by decide)
  let d : ℝ := min (min c0 c1) c2
  let c : ℝ := min (d / 3) (1 / 8)
  have hd : 0 < d := by dsimp [d]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hcd : c ≤ d / 3 := min_le_left _ _
  have hc8 : c ≤ 1 / 8 := min_le_right _ _
  have hdc0 : d ≤ c0 := (min_le_left _ _).trans (min_le_left _ _)
  have hdc1 : d ≤ c1 := (min_le_left _ _).trans (min_le_right _ _)
  have hdc2 : d ≤ c2 := min_le_right _ _
  have hcc0 : c ≤ c0 / 3 := hcd.trans (div_le_div_of_nonneg_right hdc0 (by norm_num))
  have hcc1 : c ≤ c1 / 3 := hcd.trans (div_le_div_of_nonneg_right hdc1 (by norm_num))
  have hcc2 : c ≤ c2 / 3 := hcd.trans (div_le_div_of_nonneg_right hdc2 (by norm_num))
  refine ⟨c, hc, ?_⟩
  intro K hK A hprime hstable hmass
  have hKp : 0 < K := zero_lt_one.trans hK
  by_cases hsmall : K ≤ 3
  · have hcoin : ∀ n ∈ A, (n : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
      intro n hn
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2)
        (Nat.cast_le.mpr (hprime n hn).two_le)
    obtain ⟨S, hS, hlo, hup⟩ := greedy A (1 / 2) (by norm_num) hcoin 1
      zero_le_one (hK.trans hmass).le
    have hcK : c * K ≤ (1 / 2 : ℝ) := by nlinarith
    have he := Real.add_one_le_exp (-(c * K))
    exact ⟨S, hS, by linarith, hup⟩
  · have hthird : 1 < K / 3 := by linarith
    let P := A.filter (fun p : ℕ => A.count p ≤ 1)
    let B := A.filter (fun p : ℕ => ¬ A.count p ≤ 1)
    let Q := B.filter (fun p : ℕ => (B.count p)^2 ≤ p)
    let R := B.filter (fun p : ℕ => ¬ (B.count p)^2 ≤ p)
    have hPA : P ≤ A := Multiset.filter_le _ _
    have hBA : B ≤ A := Multiset.filter_le _ _
    have hQB : Q ≤ B := Multiset.filter_le _ _
    have hRB : R ≤ B := Multiset.filter_le _ _
    have hQA : Q ≤ A := hQB.trans hBA
    have hRA : R ≤ A := hRB.trans hBA
    have hPB : P + B = A := Multiset.filter_add_not _ _
    have hQR : Q + R = B := Multiset.filter_add_not _ _
    have hsum : (P.map (fun n : ℕ => (n : ℝ)⁻¹)).sum +
        (Q.map (fun n : ℕ => (n : ℝ)⁻¹)).sum +
        (R.map (fun n : ℕ => (n : ℝ)⁻¹)).sum =
        (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum := by
      rw [add_assoc, ← mass_add, hQR, ← mass_add, hPB]
    have hPcount : ∀ p : ℕ, P.count p ≤ 1 := by
      intro p
      by_cases hp : p ∈ P
      · exact (Multiset.count_le_of_le p hPA).trans (Multiset.mem_filter.mp hp).2
      · simp [Multiset.count_eq_zero.mpr hp]
    have hBcount : ∀ p ∈ B, B.count p = A.count p := by
      intro p hp
      exact Multiset.count_filter_of_pos (Multiset.mem_filter.mp hp).2
    have hBtwo : ∀ p ∈ B, 2 ≤ B.count p := by
      intro p hp
      rw [hBcount p hp]
      have h := (Multiset.mem_filter.mp hp).2
      omega
    have hQcase : ∀ p ∈ Q, 2 ≤ Q.count p ∧ (Q.count p)^2 ≤ p := by
      intro p hp
      have hmem := Multiset.mem_filter.mp hp
      have hcount : Q.count p = B.count p := Multiset.count_filter_of_pos hmem.2
      rw [hcount]
      exact ⟨hBtwo p hmem.1, hmem.2⟩
    have hRcase : ∀ p ∈ R, p < (R.count p)^2 := by
      intro p hp
      have hmem := Multiset.mem_filter.mp hp
      have hcount : R.count p = B.count p := Multiset.count_filter_of_pos hmem.2
      rw [hcount]
      exact lt_of_not_ge hmem.2
    by_cases hPmass : K / 3 < (P.map (fun n : ℕ => (n : ℝ)⁻¹)).sum
    · obtain ⟨S, hS, hlo, hup⟩ := single (K / 3) hthird P
        (fun n hn => (hprime n (Multiset.mem_of_le hPA hn)).two_le) hPcount hPmass
      exact exponential_transfer hKp.le hcc0 hS hPA hlo hup
    · by_cases hQmass : K / 3 < (Q.map (fun n : ℕ => (n : ℝ)⁻¹)).sum
      · obtain ⟨S, hS, hlo, hup⟩ := sparse (K / 3) hthird Q
          (fun n hn => hprime n (Multiset.mem_of_le hQA hn))
          (stable_submultiset hQA hstable) hQcase hQmass
        exact exponential_transfer hKp.le hcc1 hS hQA hlo hup
      · have hRmass : K / 3 < (R.map (fun n : ℕ => (n : ℝ)⁻¹)).sum := by linarith
        obtain ⟨S, hS, hlo, hup⟩ := dense (K / 3) hthird R
          (fun n hn => hprime n (Multiset.mem_of_le hRA hn))
          (stable_submultiset hRA hstable) hRcase hRmass
        exact exponential_transfer hKp.le hcc2 hS hRA hlo hup

end OMA.R_Erdos312_erdos_312_R1_H1_R1
