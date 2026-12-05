import OMAReductions.R_Erdos18_erdos_18a_R1
import Mathlib

-- BEGIN external module Arithmetic

/-!
# Arithmetic infrastructure for Erdős 18(c)

Arithmetic lemmas used by the complete proof in FinalBound.lean.

The definitions of subset sums and practicalH follow the Formal Conjectures
statement (Apache-2.0); the radix and carrying arguments are adapted from
Kohlmeyer--Kruer, "Short sums of factorial divisors and Erdős Problem 18(b)"
(16 September 2026), Sections 5--6, with explicit credit.
-/

open Finset

namespace Erdos18c

def subsetSums (D : Set ℕ) : Set ℕ :=
  {R | ∃ E : Finset ℕ, (↑E : Set ℕ) ⊆ D ∧ E.sum id = R}

noncomputable def practicalH (N : ℕ) : ℕ :=
  (Finset.Icc 1 N).sup fun R =>
    sInf {k | ∃ D : Finset ℕ, D ⊆ N.divisors ∧ D.card = k ∧
      R ∈ subsetSums (↑D : Set ℕ)}

theorem _power_dvd (m r : ℕ) :
    m.factorial ^ r ∣ (r * m).factorial := by
  simpa using Nat.prod_factorial_dvd_factorial_sum (Finset.range r) (fun _ => m)

theorem _binary_reserve (m k : ℕ) :
    2 ^ k * m.factorial ∣ (m + 2 * k).factorial := by
  have hpow : 2 ^ k ∣ (2 * k).factorial := by
    simpa [Nat.factorial, Nat.mul_comm] using _power_dvd 2 k
  exact (mul_dvd_mul hpow (dvd_refl m.factorial)).trans
    (by simpa [Nat.add_comm] using
      Nat.factorial_mul_factorial_dvd_factorial_add (2 * k) m)

theorem shifted_divisor_dvd_factorial {m k b d : ℕ}
    (hd : d ∣ m.factorial) (hb : b ≤ k) :
    2 ^ b * d ∣ (m + 2 * k).factorial :=
  (mul_dvd_mul (pow_dvd_pow 2 hb) hd).trans (_binary_reserve m k)

end Erdos18c
-- END external module Arithmetic

-- BEGIN external module FiniteLaw

/-!
Finite entropy and pushforward infrastructure adapted from Kohlmeyer--Kruer,
Erdos18b.lean, source SHA-256
4d6ee89617415288e9f127beb3c0e0211c011f891889fcb43d0e16373bd14088.
Only the selected elementary infrastructure is ported here; no result about
Erdos 18(b) is being used to assert the new 18(c) conclusion.
-/

open Finset
namespace Erdos18c

noncomputable def finiteEntropy {ι : Type*} (S : Finset ι) (p : ι → ℝ) : ℝ :=
  ∑ x ∈ S, Real.negMulLog (p x)

theorem sum_mul_log_le_log_bound {ι : Type*} (S : Finset ι) (p : ι → ℝ) {M : ℝ}
    (hp : ∀ x ∈ S, 0 ≤ p x) (hbound : ∀ x ∈ S, p x ≤ M) :
    (∑ x ∈ S, p x * Real.log (p x)) ≤ (∑ x ∈ S, p x) * Real.log M := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x hx
  by_cases hpx : p x = 0
  · simp [hpx]
  · exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (lt_of_le_of_ne (hp x hx) (Ne.symm hpx)) (hbound x hx)) (hp x hx)

theorem finite_entropy_le_log_card {ι : Type*} (S : Finset ι) (p : ι → ℝ)
    (hp : ∀ x ∈ S, 0 ≤ p x) (hsum : ∑ x ∈ S, p x = 1) :
    finiteEntropy S p ≤ Real.log (S.card : ℝ) := by
  have hSne : S.Nonempty := by
    by_contra hS
    have he := Finset.not_nonempty_iff_eq_empty.mp hS
    norm_num [he] at hsum
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hSne
  have hpoint : ∀ x ∈ S,
      (S.card : ℝ) * Real.negMulLog (p x) ≤
        1 - (S.card : ℝ) * p x + p x * (S.card : ℝ) * Real.log (S.card : ℝ) := by
    intro x hx
    have hh := Real.negMulLog_le_one_sub_self (mul_nonneg hcard.le (hp x hx))
    rw [Real.negMulLog_mul] at hh
    change p x * (-(S.card : ℝ) * Real.log (S.card : ℝ)) +
      (S.card : ℝ) * Real.negMulLog (p x) ≤ 1 - (S.card : ℝ) * p x at hh
    nlinarith
  have htotal := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_one, hsum, one_mul] at htotal
  apply (mul_le_mul_iff_of_pos_left hcard).mp
  simpa only [finiteEntropy, sub_self, zero_add] using htotal

noncomputable def fp {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (p : ι → ℝ) (π : ι → κ) (b : κ) : ℝ := ∑ a : ι with π a = b, p a

theorem finite_pushforward_sum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ι → ℝ) (π : ι → κ) : ∑ b : κ, fp p π b = ∑ a : ι, p a := by
  exact Finset.sum_fiberwise Finset.univ π p

theorem finite_pushforward_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (p : ι → ℝ) (π : ι → κ) (hp : ∀ a, 0 ≤ p a) (b : κ) :
    0 ≤ fp p π b := Finset.sum_nonneg (fun a _ => hp a)

theorem finite_entropy_le_log_support {ι : Type*} [Fintype ι] (p : ι → ℝ) (S : Finset ι)
    (hp : ∀ a, 0 ≤ p a) (hmass : ∑ a : ι, p a = 1) (hzero : ∀ a, a ∉ S → p a = 0) :
    finiteEntropy Finset.univ p ≤ Real.log (S.card : ℝ) := by
  classical
  have hsum : ∑ a ∈ S, p a = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ S) (fun a _ ha => hzero a ha)]
    exact hmass
  have hentropy : finiteEntropy S p = finiteEntropy Finset.univ p := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro a _ ha
    simp [hzero a ha, Real.negMulLog_def]
  rw [← hentropy]
  exact finite_entropy_le_log_card S p (fun a _ => hp a) hsum

theorem finite_pushforward_comp {ι κ ν : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [DecidableEq ν] (p : ι → ℝ) (π : ι → κ) (σ : κ → ν) :
    fp (fp p π) σ = fp p (σ ∘ π) := by
  funext b
  unfold fp
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] using
    Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset ι)
      (Finset.univ.filter (fun a => σ a = b)) π p

def Index (k n : ℕ) : Fin (2 ^ k) := ⟨n % 2 ^ k, Nat.mod_lt n (by positivity)⟩

noncomputable def Distribution {ι : Type*} [Fintype ι] (p : ι → ℝ) (f : ι → ℕ) (k : ℕ) :
    Fin (2 ^ k) → ℝ := fp p (fun a => Index k (f a))

noncomputable def Entropy {ι : Type*} [Fintype ι] (p : ι → ℝ) (f : ι → ℕ) (k : ℕ) : ℝ :=
  finiteEntropy Finset.univ (Distribution p f k)

theorem _distribution_project {ι : Type*} [Fintype ι] (p : ι → ℝ) (f : ι → ℕ)
    {u v : ℕ} (huv : u ≤ v) :
    fp (Distribution p f v) (fun a => Index u a.val) = Distribution p f u := by
  rw [Distribution, finite_pushforward_comp]
  unfold Distribution
  congr 1
  funext a
  apply Fin.ext
  exact Nat.mod_mod_of_dvd (f a) (pow_dvd_pow 2 huv)

theorem _sum_sq_le {ι : Type*} (S : Finset ι) (w t : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hmass : ∑ i ∈ S, w i = 1) :
    (∑ i ∈ S, w i * t i) ^ 2 ≤ ∑ i ∈ S, w i * (t i) ^ 2 := by
  have hleft : (∑ i ∈ S, Real.sqrt (w i) * (Real.sqrt (w i) * t i)) = ∑ i ∈ S, w i * t i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have hfirst : (∑ i ∈ S, (Real.sqrt (w i)) ^ 2) = 1 := by
    calc
      _ = ∑ i ∈ S, w i := Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hw i hi))
      _ = _ := hmass
  have hsecond : (∑ i ∈ S, (Real.sqrt (w i) * t i) ^ 2) = ∑ i ∈ S, w i * (t i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have hh := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * t i)
  rwa [hleft, hfirst, hsecond, one_mul] at hh

end Erdos18c
-- END external module FiniteLaw

-- BEGIN external module BinaryEntropy

/-!
Binary entropy estimates used in the harmonic-shift proof.  Finite-law
infrastructure is credited in FiniteLaw.lean; these analytic inequalities
are the scalar steps of the new manuscript.
-/

open Finset
namespace Erdos18c

theorem negMulLog_le_sqrt {p : ℝ} (hp : 0 ≤ p) :
    Real.negMulLog p ≤ (2 / Real.exp 1) * Real.sqrt p := by
  by_cases hp0 : p = 0
  · simp [hp0, Real.negMulLog_def]
  have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  let t := -(Real.log p) / 2
  have he : Real.exp (-t) = Real.sqrt p := by
    apply (Real.log_injOn_pos (Real.exp_pos _) (Real.sqrt_pos.2 hp'))
    rw [Real.log_exp, Real.log_sqrt hp]
    dsimp [t]
    ring
  have hh := Real.mul_exp_neg_le_exp_neg_one t
  have ht : Real.negMulLog p = 2 * Real.sqrt p * (t * Real.exp (-t)) := by
    rw [he]
    dsimp [t]
    rw [Real.negMulLog_def]
    change -p * Real.log p = _
    calc
      -p * Real.log p = -(Real.sqrt p ^ 2) * Real.log p := by rw [Real.sq_sqrt hp]
      _ = _ := by ring
  rw [ht]
  have hscaled := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * Real.sqrt p)
  simpa only [Real.exp_neg, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hscaled

theorem binEntropy_le_two_sqrt_min {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.binEntropy p ≤ 2 * Real.sqrt (min p (1-p)) := by
  wlog hhalf : p ≤ 1 / 2 generalizing p
  · have h := this (sub_nonneg.mpr hp1) (by linarith : 1-p ≤ 1) (by linarith : 1-p ≤ 1/2)
    simpa [Real.binEntropy_one_sub, min_comm] using h
  have hmin : min p (1-p) = p := min_eq_left (by linarith)
  rw [hmin, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hfirst := negMulLog_le_sqrt hp
  have hsecond : Real.negMulLog (1-p) ≤ p := by
    have := Real.negMulLog_le_one_sub_self (sub_nonneg.mpr hp1)
    linarith
  have hroot : p ≤ Real.sqrt p := by
    have hs := Real.sq_sqrt hp
    have hsn := Real.sqrt_nonneg p
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hp1)]
  have hexp : 2 / Real.exp 1 ≤ 1 := (div_le_one (Real.exp_pos _)).mpr (le_of_lt Real.exp_one_gt_two)
  have hh := mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg p)
  linarith

theorem two_min_le_binEntropy {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    2 * min p (1-p) * Real.log 2 ≤ Real.binEntropy p := by
  wlog hhalf : p ≤ 1 / 2 generalizing p
  · have h := this (sub_nonneg.mpr hp1) (by linarith : 1-p ≤ 1) (by linarith : 1-p ≤ 1/2)
    simpa [Real.binEntropy_one_sub, min_comm] using h
  have hconc := Real.strictConcave_binEntropy.concaveOn.2
    (show (0:ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (2:ℝ)⁻¹ ∈ Set.Icc 0 1 by norm_num)
    (show 0 ≤ 1 - 2*p by linarith)
    (show 0 ≤ 2*p by linarith)
    (show (1-2*p) + 2*p = 1 by ring)
  norm_num only [smul_eq_mul, mul_zero, zero_add, Real.binEntropy_zero, mul_zero,
    zero_add, Real.binEntropy_two_inv] at hconc
  have hhalfentropy : Real.binEntropy (1/2) = Real.log 2 := by
    convert Real.binEntropy_two_inv using 1
    norm_num
  rw [hhalfentropy] at hconc
  have harg : (2*p)*(1/2) = p := by ring
  rw [harg] at hconc
  rw [min_eq_left (by linarith : p ≤ 1-p)]
  exact hconc

noncomputable def pairEntropy (x y : ℝ) : ℝ :=
  Real.negMulLog x + Real.negMulLog y - Real.negMulLog (x+y)

theorem pairEntropy_eq (x y : ℝ) :
    pairEntropy x y = (x+y) * Real.binEntropy (x/(x+y)) := by
  by_cases hs : x+y = 0
  · have hy : y = -x := by linarith
    simp [pairEntropy, hy, Real.negMulLog_def, Real.log_neg_eq_log]
  have hxid := Real.negMulLog_mul (x+y) (x/(x+y))
  have hyid := Real.negMulLog_mul (x+y) (y/(x+y))
  rw [mul_div_cancel₀ _ hs] at hxid hyid
  have hratio : 1-x/(x+y) = y/(x+y) := by field_simp; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hratio, mul_add]
  unfold pairEntropy
  have hsum : x/(x+y) + y/(x+y) = 1 := by field_simp
  have hsum' := congrArg (fun t : ℝ => t * Real.negMulLog (x+y)) hsum
  nlinarith

theorem _probability_bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x/(x+y) ∧ x/(x+y) ≤ 1 := by
  constructor
  · positivity
  · by_cases hs : x+y=0
    · simp [hs]
    · exact (div_le_one (lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hs))).mpr (by linarith)

theorem mass_mul_min_probability {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y) * min (x/(x+y)) (1-x/(x+y)) = min x y := by
  by_cases hs : x+y=0
  · have hx0 : x=0 := by linarith
    have hy0 : y=0 := by linarith
    simp [hx0,hy0]
  have hsp : 0 < x+y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hs)
  have hratio : 1-x/(x+y)=y/(x+y) := by field_simp; ring
  rw [hratio]
  by_cases hxy : x ≤ y
  · rw [min_eq_left hxy, min_eq_left ((div_le_div_iff_of_pos_right hsp).mpr hxy)]
    exact mul_div_cancel₀ _ hs
  · have hyx := le_of_not_ge hxy
    rw [min_eq_right hyx, min_eq_right ((div_le_div_iff_of_pos_right hsp).mpr hyx)]
    exact mul_div_cancel₀ _ hs

theorem pairEntropy_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * min x y * Real.log 2 ≤ pairEntropy x y := by
  rw [pairEntropy_eq]
  have hp := _probability_bounds hx hy
  have hh := mul_le_mul_of_nonneg_left (two_min_le_binEntropy hp.1 hp.2) (add_nonneg hx hy)
  calc
    2 * min x y * Real.log 2 = (x+y) * (2 * min (x/(x+y)) (1-x/(x+y)) * Real.log 2) := by
      rw [← mass_mul_min_probability hx hy]
      ring
    _ ≤ _ := hh

theorem _entropy_sq_bound {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.binEntropy p ^ 2 ≤ 4 * min p (1-p) := by
  have hh := pow_le_pow_left₀ (Real.binEntropy_nonneg hp hp1)
    (binEntropy_le_two_sqrt_min hp hp1) 2
  have hm : 0 ≤ min p (1-p) := le_min hp (sub_nonneg.mpr hp1)
  nlinarith [Real.sq_sqrt hm]

theorem sum_pairEntropy_sq_le {ι : Type*} [Fintype ι]
    (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hmass : ∑ i, (x i+y i) = 1) :
    (∑ i, pairEntropy (x i) (y i)) ^ 2 ≤ 4 * ∑ i, min (x i) (y i) := by
  have hcs := _sum_sq_le univ (fun i => x i+y i)
    (fun i => Real.binEntropy (x i/(x i+y i))) (fun i _ => add_nonneg (hx i) (hy i)) hmass
  simp_rw [← pairEntropy_eq] at hcs
  apply hcs.trans
  calc
    (∑ i, (x i+y i) * Real.binEntropy (x i/(x i+y i)) ^ 2) ≤
        ∑ i, (x i+y i) * (4 * min (x i/(x i+y i)) (1-x i/(x i+y i))) := by
      apply sum_le_sum
      intro i _
      have hp := _probability_bounds (hx i) (hy i)
      exact mul_le_mul_of_nonneg_left (_entropy_sq_bound hp.1 hp.2) (add_nonneg (hx i) (hy i))
    _ = 4 * ∑ i, min (x i) (y i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← mass_mul_min_probability (hx i) (hy i)]
      ring

theorem sum_pairEntropy_lower {ι : Type*} [Fintype ι]
    (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (2 * ∑ i, min (x i) (y i)) * Real.log 2 ≤ ∑ i, pairEntropy (x i) (y i) := by
  have hh := sum_le_sum (fun i (_ : i ∈ univ) => pairEntropy_lower (hx i) (hy i))
  simpa only [← sum_mul, ← mul_sum] using hh

end Erdos18c
-- END external module BinaryEntropy

-- BEGIN external module DivisorRepresentations

/-!
Adapted from Kohlmeyer--Kruer Erdos18b.lean (unchanged source SHA-256
4d6ee89617415288e9f127beb3c0e0211c011f891889fcb43d0e16373bd14088).
The definitions and elementary representation operations retain their source
names inside Erdos18c. The new logarithmic estimates are developed separately.
-/

open Finset Filter
namespace Erdos18c
def HFDM (F R u : ℕ) : Prop :=
  ∃ s : Multiset ℕ, (∀ d ∈ s, d ∣ F.factorial) ∧ s.sum = R ∧ s.card ≤ u

theorem _multiset_zero (F u : ℕ) : HFDM F 0 u := by
  exact ⟨0, by simp, by simp, by simp⟩

theorem _multiset_singleton {F R : ℕ} (hR : R ∣ F.factorial) :
    HFDM F R 1 := by
  exact ⟨{R}, by simpa using hR, by simp, by simp⟩

theorem _multiset_mono {F G R u v : ℕ}
    (h : HFDM F R u) (hFG : F ≤ G) (huv : u ≤ v) :
    HFDM G R v := by
  obtain ⟨s, hs, hsum, hcard⟩ := h
  exact ⟨s, fun d hd => (hs d hd).trans (Nat.factorial_dvd_factorial hFG),
    hsum, hcard.trans huv⟩

theorem _multiset_add {F R S u v : ℕ}
    (hR : HFDM F R u)
    (hS : HFDM F S v) :
    HFDM F (R + S) (u + v) := by
  obtain ⟨s, hs, hsum, hcard⟩ := hR
  obtain ⟨t, ht, htsum, htcard⟩ := hS
  refine ⟨s + t, ?_, ?_, ?_⟩
  · intro d hd
    rcases Multiset.mem_add.mp hd with hd | hd
    · exact hs d hd
    · exact ht d hd
  · simp only [Multiset.sum_add, hsum, htsum]
  · simpa only [Multiset.card_add] using Nat.add_le_add hcard htcard

def Length (R : ℕ) : ℕ := Nat.log 2 R + 1

theorem Length_pos (R : ℕ) : 0 < Length R := by simp [Length]

end Erdos18c
-- END external module DivisorRepresentations

-- BEGIN external module DivisorDigits

/-!
Factorial digits and disjoint binary blocks adapted from Kohlmeyer--Kruer,
Erdos18b.lean, SHA-256
4d6ee89617415288e9f127beb3c0e0211c011f891889fcb43d0e16373bd14088.
The original source proves (b). The linear-host quantitative count needed
for (c) is supplied separately in this development.
-/
open Finset Filter
namespace Erdos18c
def FactorialDigits (F l : ℕ) : Finset ℕ :=
  insert 0 (F.factorial.divisors.filter (fun d => d < 2 ^ l))

theorem mem_shortFactorialDigits {F l d : ℕ} :
    d ∈ FactorialDigits F l ↔ d < 2 ^ l ∧ (d = 0 ∨ d ∣ F.factorial) := by
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with hz | hd
    · exact ⟨by rw [hz]; positivity, Or.inl hz⟩
    · obtain ⟨hdiv, hlt⟩ := Finset.mem_filter.mp hd
      exact ⟨hlt, Or.inr (Nat.dvd_of_mem_divisors hdiv)⟩
  · rintro ⟨hlt, hz | hdvd⟩
    · exact Finset.mem_insert.mpr (Or.inl hz)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hdvd, Nat.factorial_ne_zero F⟩, hlt⟩))

theorem FactorialDigits_small_integers {F l : ℕ} :
    min (F + 1) (2 ^ l) ≤ (FactorialDigits F l).card := by
  have hsub : Finset.range (min (F + 1) (2 ^ l)) ⊆ FactorialDigits F l := by
    intro d hd
    have hdlt := Finset.mem_range.mp hd
    apply mem_shortFactorialDigits.mpr
    refine ⟨lt_of_lt_of_le hdlt (min_le_right _ _), ?_⟩
    by_cases hz : d = 0
    · exact Or.inl hz
    · exact Or.inr (Nat.dvd_factorial (by omega)
        (by have := min_le_left (F + 1) (2 ^ l); omega))
  simpa only [Finset.card_range] using Finset.card_le_card hsub

theorem _dvd_prime_product_iff {p : ℕ} (hp : Nat.Prime p)
    (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q) :
    p ∣ s.prod id ↔ p ∈ s := by
  constructor
  · intro h
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
    have heq : q = p := (hs q hq).dvd_iff_eq hp.ne_one |>.mp hpq
    exact heq ▸ hq
  · exact Finset.dvd_prod_of_mem id

theorem _products_injective {s t : Finset ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) (ht : ∀ p ∈ t, Nat.Prime p)
    (heq : s.prod id = t.prod id) : s = t := by
  apply Finset.Subset.antisymm
  · intro p hp
    apply (_dvd_prime_product_iff (hs p hp) t ht).mp
    rw [← heq]
    exact Finset.dvd_prod_of_mem id hp
  · intro p hp
    apply (_dvd_prime_product_iff (ht p hp) s hs).mp
    rw [heq]
    exact Finset.dvd_prod_of_mem id hp

theorem _subset_product_dvd_factorial {F : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Nat.primesLE F) : s.prod id ∣ F.factorial := by
  rw [← Finset.prod_Ico_id_eq_factorial F]
  apply Finset.prod_dvd_prod_of_subset s (Finset.Ico 1 (F + 1)) id
  intro p hp
  obtain ⟨hpF, hprime⟩ := Nat.mem_primesLE.mp (hs hp)
  exact Finset.mem_Ico.mpr ⟨by have := hprime.two_le; omega, by omega⟩

theorem FactorialDigits_choose_lower {F l v : ℕ} (hheight : F ^ v < 2 ^ l) :
    (Nat.primeCounting F).choose v ≤ (FactorialDigits F l).card := by
  have hmap : Set.MapsTo (fun s : Finset ℕ => s.prod id)
      ((Nat.primesLE F).powersetCard v) (FactorialDigits F l) := by
    intro s hs
    obtain ⟨hs, hcard⟩ := Finset.mem_powersetCard.mp hs
    apply mem_shortFactorialDigits.mpr
    refine ⟨?_, Or.inr (_subset_product_dvd_factorial hs)⟩
    have hprod : s.prod id ≤ F ^ v := by
      calc
        s.prod id ≤ ∏ _ ∈ s, F := Finset.prod_le_prod (fun p hp => Nat.zero_le p) (fun p hp => Nat.le_of_mem_primesLE (hs hp))
        _ = F ^ v := by rw [Finset.prod_const, hcard]
    exact hprod.trans_lt hheight
  have hinj : Set.InjOn (fun s : Finset ℕ => s.prod id) ((Nat.primesLE F).powersetCard v) := by
    intro s hs t ht heq
    apply _products_injective _ _ heq
    · intro p hp
      exact Nat.prime_of_mem_primesLE ((Finset.mem_powersetCard.mp hs).1 hp)
    · intro p hp
      exact Nat.prime_of_mem_primesLE ((Finset.mem_powersetCard.mp ht).1 hp)
  simpa only [Finset.card_powersetCard, Nat.primesLE_card_eq_primeCounting] using
    Finset.card_le_card_of_injOn _ hmap hinj

def Append (A D : Finset ℕ) (b : ℕ) : Finset ℕ :=
  (A ×ˢ D).image (fun p => p.1 + 2 ^ b * p.2)

def natResidueFiber (A : Finset ℕ) (q r : ℕ) : Finset ℕ :=
  A.filter (fun x => Nat.ModEq q x r)

noncomputable def natResidueMass (A : Finset ℕ) (q r : ℕ) : ℝ :=
  ((natResidueFiber A q r).card : ℝ) / (A.card : ℝ)

theorem _append_injective {A D : Finset ℕ} {b : ℕ}
    (hA : ∀ x ∈ A, x < 2 ^ b) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 + 2 ^ b * p.2) (A ×ˢ D : Finset (ℕ × ℕ)) := by
  intro p hp s hs heq
  change p.1 + 2 ^ b * p.2 = s.1 + 2 ^ b * s.2 at heq
  have hpA := hA p.1 (Finset.mem_product.mp hp).1
  have hsA := hA s.1 (Finset.mem_product.mp hs).1
  have hmod := congrArg (fun n => n % (2 ^ b)) heq
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpA, Nat.mod_eq_of_lt hsA] at hmod
  have hmul : 2 ^ b * p.2 = 2 ^ b * s.2 := by omega
  have hright := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ b) hmul
  exact Prod.ext hmod hright

theorem _append_card {A D : Finset ℕ} {b : ℕ}
    (hA : ∀ x ∈ A, x < 2 ^ b) : (Append A D b).card = A.card * D.card := by
  rw [Append, Finset.card_image_of_injOn (_append_injective hA), Finset.card_product]

theorem _append_nonempty {A D : Finset ℕ} {b : ℕ}
    (hA : A.Nonempty) (hD : D.Nonempty) : (Append A D b).Nonempty := by
  exact (hA.product hD).image _

theorem _append_lt {A D : Finset ℕ} {b l : ℕ}
    (hA : ∀ x ∈ A, x < 2 ^ b) (hD : ∀ d ∈ D, d < 2 ^ l) :
    ∀ x ∈ Append A D b, x < 2 ^ (b + l) := by
  intro x hx
  obtain ⟨⟨a, d⟩, had, rfl⟩ := Finset.mem_image.mp hx
  have ha := hA a (Finset.mem_product.mp had).1
  have hd := hD d (Finset.mem_product.mp had).2
  rw [pow_add]
  nlinarith [mul_le_mul_of_nonneg_left (show d + 1 ≤ 2 ^ l by omega) (Nat.zero_le (2 ^ b))]

theorem nat_residue_fiber_mono_modulus {A : Finset ℕ} {q Q r : ℕ} (hq : q ∣ Q) :
    natResidueFiber A Q r ⊆ natResidueFiber A q r := by
  intro x hx
  obtain ⟨hx, hmod⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx, hmod.of_dvd hq⟩

theorem nat_residue_fiber_card_le_one {A : Finset ℕ} {q r : ℕ}
    (hA : ∀ x ∈ A, x < q) : (natResidueFiber A q r).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxA, hxmod⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyA, hymod⟩ := Finset.mem_filter.mp hy
  have hxy := hxmod.trans hymod.symm
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt (hA x hxA), Nat.mod_eq_of_lt (hA y hyA)] using hxy

theorem _append_residue_fiber {A D : Finset ℕ} {b q r : ℕ} (hq : q ∣ 2 ^ b) :
    natResidueFiber (Append A D b) q r = Append (natResidueFiber A q r) D b := by
  have hequiv (a d : ℕ) : Nat.ModEq q (a + 2 ^ b * d) r ↔ Nat.ModEq q a r := by
    have hh : Nat.ModEq q (a + 2 ^ b * d) a := by
      simpa only [add_zero] using (Nat.ModEq.refl a).add ((hq.trans (dvd_mul_right _ _)).modEq_zero_nat)
    exact ⟨fun h => hh.symm.trans h, fun h => hh.trans h⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hx, hm⟩ := Finset.mem_filter.mp hx
    obtain ⟨⟨a, d⟩, had, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨(a, d), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp had).1, (hequiv a d).mp hm⟩,
        (Finset.mem_product.mp had).2⟩, rfl⟩
  · intro hx
    obtain ⟨⟨a, d⟩, had, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha, hd⟩ := Finset.mem_product.mp had
    obtain ⟨ha, hm⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a, d), Finset.mem_product.mpr ⟨ha, hd⟩, rfl⟩,
      (hequiv a d).mpr hm⟩

theorem _append_residue_fiber_card {A D : Finset ℕ} {b q r : ℕ}
    (hA : ∀ x ∈ A, x < 2 ^ b) (hq : q ∣ 2 ^ b) :
    (natResidueFiber (Append A D b) q r).card = (natResidueFiber A q r).card * D.card := by
  rw [_append_residue_fiber hq]
  exact _append_card (fun x hx => hA x (Finset.mem_filter.mp hx).1)

theorem _append_residue_mass {A D : Finset ℕ} {b q r : ℕ}
    (hA : ∀ x ∈ A, x < 2 ^ b) (hD : D.Nonempty) (hq : q ∣ 2 ^ b) :
    natResidueMass (Append A D b) q r = natResidueMass A q r := by
  have hDc : (D.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hD
  unfold natResidueMass
  rw [_append_residue_fiber_card hA hq, _append_card hA, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ hDc

theorem _append_residue_mass_high {A D : Finset ℕ} {b j r : ℕ}
    (hA : ∀ x ∈ A, x < 2 ^ b) (hne : A.Nonempty) (hD : D.Nonempty) (hj : b ≤ j) :
    natResidueMass (Append A D b) (2 ^ j) r ≤ 1 / (A.card : ℝ) := by
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hne
  calc
    natResidueMass (Append A D b) (2 ^ j) r ≤
        natResidueMass (Append A D b) (2 ^ b) r := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast Finset.card_le_card (nat_residue_fiber_mono_modulus (pow_dvd_pow 2 hj))
    _ = natResidueMass A (2 ^ b) r := _append_residue_mass hA hD (dvd_refl _)
    _ ≤ 1 / (A.card : ℝ) := by
      apply div_le_div_of_nonneg_right _ hAc.le
      exact_mod_cast nat_residue_fiber_card_le_one hA

theorem nat_residue_fiber_range_card_le {q N r : ℕ} (hq : 0 < q) :
    (natResidueFiber (Finset.range (q * N)) q r).card ≤ N := by
  have hmap : Set.MapsTo (fun x : ℕ => x / q)
      (natResidueFiber (Finset.range (q * N)) q r) (Finset.range N) := by
    intro x hx
    have hxlt := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr (by simpa only [mul_comm] using hxlt))
  have hinj : Set.InjOn (fun x : ℕ => x / q)
      (natResidueFiber (Finset.range (q * N)) q r) := by
    intro x hx y hy heq
    change x / q = y / q at heq
    have hmod := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    change x % q = y % q at hmod
    have hxdiv := Nat.mod_add_div x q
    have hydiv := Nat.mod_add_div y q
    rw [heq, hmod] at hxdiv
    omega
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn _ hmap hinj

theorem nat_residue_fiber_bounded_card_le {A : Finset ℕ} {b j r : ℕ}
    (hA : ∀ x ∈ A, x < 2 ^ b) (hj : j ≤ b) :
    (natResidueFiber A (2 ^ j) r).card ≤ 2 ^ (b - j) := by
  have hpow : 2 ^ b = 2 ^ j * 2 ^ (b - j) := by rw [← pow_add, Nat.add_sub_of_le hj]
  have hsub : natResidueFiber A (2 ^ j) r ⊆ natResidueFiber (Finset.range (2 ^ b)) (2 ^ j) r := by
    intro x hx
    obtain ⟨hxA, hmod⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hA x hxA), hmod⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [hpow]
  exact nat_residue_fiber_range_card_le (by positivity)

def OddDigits (b : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (b - 1))).image (fun i => 2 * i + 1)

theorem _odd_digits_card (b : ℕ) : (OddDigits b).card = 2 ^ (b - 1) := by
  rw [OddDigits, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro x y h
    change 2 * x + 1 = 2 * y + 1 at h
    omega

theorem _odd_digits_nonempty (b : ℕ) : (OddDigits b).Nonempty := by
  apply Finset.card_pos.mp
  rw [_odd_digits_card]
  positivity

theorem _odd_digits_lt {b : ℕ} (hb : 0 < b) :
    ∀ x ∈ OddDigits b, x < 2 ^ b := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hi := Finset.mem_range.mp hi
  have hp : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb]
  rw [hp]
  omega

theorem _odd_digits_odd {b x : ℕ} (hx : x ∈ OddDigits b) : Odd x := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨i, by ring⟩

theorem _odd_digits_entropy {b : ℕ} {c : ℝ} (hb : 2 ≤ b) (hc : c ≤ 1 / 2) :
    (2 : ℝ) ^ (c * (b : ℝ)) ≤ (OddDigits b).card := by
  rw [_odd_digits_card, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]

theorem _odd_digits_spread {b j r : ℕ} {c : ℝ}
    (hb : 2 ≤ b) (hj : 2 ≤ j) (hjb : j ≤ b) (hc : c ≤ 1) :
    natResidueMass (OddDigits b) (2 ^ j) r ≤ (2 : ℝ) ^ (-(c / 2) * (j : ℝ)) := by
  have hcard := nat_residue_fiber_bounded_card_le (r := r)
    (_odd_digits_lt (by omega : 0 < b)) hjb
  unfold natResidueMass
  rw [_odd_digits_card]
  calc
    ((natResidueFiber (OddDigits b) (2 ^ j) r).card : ℝ) / ((2 ^ (b - 1) : ℕ) : ℝ) ≤
        ((2 ^ (b - j) : ℕ) : ℝ) / ((2 ^ (b - 1) : ℕ) : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hcard
    _ = (2 : ℝ) ^ (1 - (j : ℝ)) := by
      simp only [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
        ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Nat.cast_sub hjb,
        Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
      congr 1
      ring
    _ ≤ (2 : ℝ) ^ (-(c / 2) * (j : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj
      nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

theorem _append_entropy {A D : Finset ℕ} {b l : ℕ} {c : ℝ}
    (hA : ∀ x ∈ A, x < 2 ^ b)
    (hcA : (2 : ℝ) ^ (c * (b : ℝ)) ≤ A.card)
    (hcD : (2 : ℝ) ^ (c * (l : ℝ)) ≤ D.card) :
    (2 : ℝ) ^ (c * ((b + l : ℕ) : ℝ)) ≤ (Append A D b).card := by
  rw [_append_card hA, Nat.cast_mul, Nat.cast_add, mul_add, Real.rpow_add (by norm_num)]
  exact mul_le_mul hcA hcD (by positivity) (Nat.cast_nonneg _)

theorem _append_spread {A D : Finset ℕ} {b l : ℕ} {c : ℝ}
    (hA : ∀ x ∈ A, x < 2 ^ b) (hne : A.Nonempty) (hD : D.Nonempty)
    (hl : l ≤ b) (hc : 0 ≤ c)
    (hcA : (2 : ℝ) ^ (c * (b : ℝ)) ≤ A.card)
    (hspread : ∀ j : ℕ, 2 ≤ j → j ≤ b → ∀ r : ℕ,
      natResidueMass A (2 ^ j) r ≤ (2 : ℝ) ^ (-(c / 2) * (j : ℝ))) :
    ∀ j : ℕ, 2 ≤ j → j ≤ b + l → ∀ r : ℕ,
      natResidueMass (Append A D b) (2 ^ j) r ≤ (2 : ℝ) ^ (-(c / 2) * (j : ℝ)) := by
  intro j hj hjbl r
  by_cases hjb : j ≤ b
  · rw [_append_residue_mass hA hD (pow_dvd_pow 2 hjb)]
    exact hspread j hj hjb r
  · calc
      natResidueMass (Append A D b) (2 ^ j) r ≤ 1 / (A.card : ℝ) :=
        _append_residue_mass_high hA hne hD (by omega)
      _ ≤ 1 / (2 : ℝ) ^ (c * (b : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hcA
      _ = (2 : ℝ) ^ (-(c * (b : ℝ))) := by rw [Real.rpow_neg (by norm_num), one_div]
      _ ≤ (2 : ℝ) ^ (-(c / 2) * (j : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hltwo : (j : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (show j ≤ 2 * b by omega)
        nlinarith [mul_le_mul_of_nonneg_left hltwo hc]

theorem _factorial_digits_nonempty (F l : ℕ) : (FactorialDigits F l).Nonempty := by
  exact ⟨0, Finset.mem_insert_self _ _⟩

theorem _factorial_digits_entropy {F K : ℕ} {c : ℝ}
    (h : ∀ l : ℕ, 1 ≤ l → l ≤ K → (2 : ℝ) ^ (c * (l : ℝ)) ≤ (FactorialDigits F l).card)
    {l : ℕ} (hl : l ≤ K) : (2 : ℝ) ^ (c * (l : ℝ)) ≤ (FactorialDigits F l).card := by
  by_cases hz : l = 0
  · subst l
    simp only [Nat.cast_zero, mul_zero, Real.rpow_zero]
    exact_mod_cast Finset.card_pos.mpr (_factorial_digits_nonempty F 0)
  · exact h l (by omega) hl

theorem _append_odd {A D : Finset ℕ} {b : ℕ} (hb : 0 < b)
    (hA : ∀ x ∈ A, Odd x) : ∀ x ∈ Append A D b, Odd x := by
  intro x hx
  obtain ⟨⟨a, d⟩, had, rfl⟩ := Finset.mem_image.mp hx
  exact (hA a (Finset.mem_product.mp had).1).add_even
    ((even_two.pow_of_ne_zero (Nat.ne_of_gt hb)).mul_right d)

theorem _append_representations {A : Finset ℕ} {F K b l u : ℕ} (hb : b ≤ K)
    (hA : ∀ x ∈ A, HFDM (F + 2 * K) x u) :
    ∀ x ∈ Append A (FactorialDigits F l) b,
      HFDM (F + 2 * K) x (u + 1) := by
  intro x hx
  obtain ⟨⟨a, d⟩, had, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨ha, hd⟩ := Finset.mem_product.mp had
  apply _multiset_add (hA a ha)
  rcases (mem_shortFactorialDigits.mp hd).2 with hz | hdiv
  · rw [hz, mul_zero]
    exact _multiset_zero _ _
  · exact _multiset_singleton (shifted_divisor_dvd_factorial hdiv hb)

structure BinaryBlockProfile (F K b u : ℕ) (c : ℝ) (A : Finset ℕ) : Prop where
  nonempty : A.Nonempty
  bounded : ∀ x ∈ A, x < 2 ^ b
  odd : ∀ x ∈ A, Odd x
  representatives : ∀ x ∈ A, HFDM (F + 2 * K) x u
  entropy : (2 : ℝ) ^ (c * (b : ℝ)) ≤ A.card
  spread : ∀ j : ℕ, 2 ≤ j → j ≤ b → ∀ r : ℕ,
    natResidueMass A (2 ^ j) r ≤ (2 : ℝ) ^ (-(c / 2) * (j : ℝ))

theorem _odd_digits_profile {F K b : ℕ} {c : ℝ}
    (hb : 2 ≤ b) (hF : 2 ^ b ≤ F) (hc : c ≤ 1 / 2) :
    BinaryBlockProfile F K b 1 c (OddDigits b) := by
  refine ⟨_odd_digits_nonempty b, _odd_digits_lt (by omega),
    fun _ hx => _odd_digits_odd hx, ?_, _odd_digits_entropy hb hc, ?_⟩
  · intro x hx
    have hodd := _odd_digits_odd hx
    have hpos : 0 < x := by obtain ⟨t, ht⟩ := hodd; omega
    exact _multiset_singleton (Nat.dvd_factorial hpos
      (by have := _odd_digits_lt (by omega : 0 < b) x hx; omega))
  · intro j hj hjb r
    exact _odd_digits_spread hb hj hjb (by linarith)

theorem _append_profile {F K b l u : ℕ} {c : ℝ} {A : Finset ℕ}
    (hA : BinaryBlockProfile F K b u c A) (hb : 0 < b) (hbK : b ≤ K) (hl : l ≤ b) (hc : 0 ≤ c)
    (hD : (2 : ℝ) ^ (c * (l : ℝ)) ≤ (FactorialDigits F l).card) :
    BinaryBlockProfile F K (b + l) (u + 1) c (Append A (FactorialDigits F l) b) := by
  refine ⟨_append_nonempty hA.nonempty (_factorial_digits_nonempty F l),
    _append_lt hA.bounded (fun _ hd => (mem_shortFactorialDigits.mp hd).1),
    _append_odd hb hA.odd, _append_representations hbK hA.representatives,
    _append_entropy hA.bounded hA.entropy hD, ?_⟩
  exact _append_spread hA.bounded hA.nonempty (_factorial_digits_nonempty F l)
    hl hc hA.entropy hA.spread

def BlockEndpoint (K b₀ i : ℕ) : ℕ := min K (2 ^ i * b₀)

def BlockWidth (K b₀ i : ℕ) : ℕ := BlockEndpoint K b₀ (i + 1) - BlockEndpoint K b₀ i

def BlockSet (F K b₀ : ℕ) : ℕ → Finset ℕ
  | 0 => OddDigits b₀
  | i + 1 => Append (BlockSet F K b₀ i)
      (FactorialDigits F (BlockWidth K b₀ i)) (BlockEndpoint K b₀ i)

theorem _block_endpoint_zero {K b₀ : ℕ} (hb : b₀ ≤ K) : BlockEndpoint K b₀ 0 = b₀ := by
  simp only [BlockEndpoint, pow_zero, one_mul, min_eq_right hb]

theorem _block_endpoint_bounds {K b₀ : ℕ} (hb : b₀ ≤ K) (i : ℕ) :
    b₀ ≤ BlockEndpoint K b₀ i ∧ BlockEndpoint K b₀ i ≤ K := by
  refine ⟨le_min hb ?_, min_le_left _ _⟩
  nlinarith [show 1 ≤ 2 ^ i from Nat.one_le_two_pow]

theorem _block_endpoint_mono (K b₀ i : ℕ) :
    BlockEndpoint K b₀ i ≤ BlockEndpoint K b₀ (i + 1) := by
  apply min_le_min_left
  exact Nat.mul_le_mul_right b₀ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

theorem _block_endpoint_succ_le_twice (K b₀ i : ℕ) :
    BlockEndpoint K b₀ (i + 1) ≤ 2 * BlockEndpoint K b₀ i := by
  unfold BlockEndpoint
  by_cases h : 2 ^ i * b₀ ≤ K
  · rw [min_eq_right h]
    calc
      min K (2 ^ (i + 1) * b₀) ≤ 2 ^ (i + 1) * b₀ := min_le_right _ _
      _ = 2 * (2 ^ i * b₀) := by rw [pow_succ]; ring
  · rw [min_eq_left (by omega : K ≤ 2 ^ i * b₀)]
    exact (min_le_left _ _).trans (by omega)

theorem _block_width_add (K b₀ i : ℕ) :
    BlockEndpoint K b₀ i + BlockWidth K b₀ i = BlockEndpoint K b₀ (i + 1) := by
  exact Nat.add_sub_of_le (_block_endpoint_mono K b₀ i)

theorem _block_width_le (K b₀ i : ℕ) :
    BlockWidth K b₀ i ≤ BlockEndpoint K b₀ i := by
  have := _block_endpoint_succ_le_twice K b₀ i
  unfold BlockWidth
  omega

theorem _block_set_profile {F K b₀ : ℕ} {c : ℝ}
    (hb : 2 ≤ b₀) (hbK : b₀ ≤ K) (hF : 2 ^ b₀ ≤ F) (hc : 0 ≤ c) (hcsmall : c ≤ 1 / 2)
    (hD : ∀ l : ℕ, 1 ≤ l → l ≤ K → (2 : ℝ) ^ (c * (l : ℝ)) ≤ (FactorialDigits F l).card) :
    ∀ i : ℕ, BinaryBlockProfile F K (BlockEndpoint K b₀ i) (i + 1) c (BlockSet F K b₀ i) := by
  intro i
  induction i with
  | zero =>
    rw [_block_endpoint_zero hbK]
    exact _odd_digits_profile hb hF hcsmall
  | succ i ih =>
    have hbds := _block_endpoint_bounds hbK i
    have hw := _block_width_le K b₀ i
    have hstep := _append_profile ih (by omega) hbds.2 hw hc
      (_factorial_digits_entropy hD (hw.trans hbds.2))
    rw [_block_width_add] at hstep
    exact hstep

end Erdos18c
-- END external module DivisorDigits

-- BEGIN external module LinearDigitSupply

open Finset Filter
namespace Erdos18c
noncomputable section

end
end Erdos18c
-- END external module LinearDigitSupply

-- BEGIN external module EntropyEstimates

/-!
Finite numerical estimates used by the proposed entropy argument.
These do not yet formalize the chain rule for random variables or the
conditioning/carry argument, and do not prove the full covering lemma.
-/

open Finset

namespace Erdos18c

theorem sum_squares_control {ι : Type*} (S : Finset ι) (h u : ι → ℝ)
    (hhu : ∀ i ∈ S, h i ^ 2 ≤ 2 * u i) :
    (∑ i ∈ S, h i) ^ 2 ≤ 2 * (S.card : ℝ) * ∑ i ∈ S, u i := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S h (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  calc
    (∑ i ∈ S, h i) ^ 2 ≤ (∑ i ∈ S, h i ^ 2) * (S.card : ℝ) := hcs
    _ ≤ (∑ i ∈ S, 2 * u i) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum hhu) (Nat.cast_nonneg _)
    _ = 2 * (S.card : ℝ) * ∑ i ∈ S, u i := by
      rw [← Finset.mul_sum]
      ring

theorem minority_mass_lower {ι : Type*} (S : Finset ι) (h u : ι → ℝ) (a : ℝ)
    (hcard : 0 < S.card) (ha : 0 ≤ a)
    (hhu : ∀ i ∈ S, h i ^ 2 ≤ 2 * u i)
    (hbudget : a * S.card ≤ ∑ i ∈ S, h i) :
    a ^ 2 * S.card / 2 ≤ ∑ i ∈ S, u i := by
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hcard
  have hsum0 : 0 ≤ ∑ i ∈ S, h i := le_trans (mul_nonneg ha hn.le) hbudget
  have hsquare : (a * S.card) ^ 2 ≤ (∑ i ∈ S, h i) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg ha hn.le) hbudget 2
  have hcs := sum_squares_control S h u hhu
  have hdivide : (S.card : ℝ) * (a ^ 2 * S.card) ≤
      (S.card : ℝ) * (2 * ∑ i ∈ S, u i) := by nlinarith
  have hcancel := le_of_mul_le_mul_left hdivide hn
  linarith

theorem _reciprocal_lower {ι : Type*} (S : Finset ι)
    (u d : ι → ℝ) (D H c : ℝ)
    (hD : 0 < D) (hH : 0 < H)
    (hu : ∀ i ∈ S, 0 ≤ u i)
    (hd : ∀ i ∈ S, 0 < d i ∧ d i ≤ D)
    (hmass : c * D ≤ ∑ i ∈ S, u i) :
    c / H ≤ (∑ i ∈ S, u i / d i) / H := by
  have hsum : (∑ i ∈ S, u i) / D ≤ ∑ i ∈ S, u i / d i := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi
    apply (div_le_div_iff₀ hD (hd i hi).1).mpr
    exact mul_le_mul_of_nonneg_left (hd i hi).2 (hu i hi)
  have hc : c ≤ (∑ i ∈ S, u i) / D := (le_div_iff₀ hD).mpr hmass
  exact div_le_div_of_nonneg_right (hc.trans hsum) hH.le

end Erdos18c
-- END external module EntropyEstimates

-- BEGIN external module DyadicEntropy

/-! Entropy increments for finite lower-bit projections. -/

open Finset
namespace Erdos18c
noncomputable section

def SplitEquiv (j : ℕ) : Fin (2^j) ⊕ Fin (2^j) ≃ Fin (2^(j+1)) :=
  finSumFinEquiv.trans (finCongr (by omega : 2^j+2^j = 2^(j+1)))

def Lower (j : ℕ) (i : Fin (2^j)) : Fin (2^(j+1)) := SplitEquiv j (.inl i)
def Upper (j : ℕ) (i : Fin (2^j)) : Fin (2^(j+1)) := SplitEquiv j (.inr i)

@[simp] theorem Lower_val (j : ℕ) (i : Fin (2^j)) : (Lower j i).val = i.val := rfl
@[simp] theorem Upper_val (j : ℕ) (i : Fin (2^j)) : (Upper j i).val = 2^j+i.val := rfl

theorem _split_sum (j : ℕ) (F : Fin (2^(j+1)) → ℝ) :
    ∑ z, F z = ∑ i, (F (Lower j i) + F (Upper j i)) := by
  have h := Fintype.sum_equiv (SplitEquiv j)
    (fun z => F (SplitEquiv j z)) F (fun _ => rfl)
  simpa only [Fintype.sum_sum_type, Lower, Upper, sum_add_distrib] using h.symm

@[simp] theorem Lower_mod (j : ℕ) (i : Fin (2^j)) :
    Index j (Lower j i).val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

@[simp] theorem Upper_mod (j : ℕ) (i : Fin (2^j)) :
    Index j (Upper j i).val = i := by
  apply Fin.ext
  simp [Index, Nat.mod_eq_of_lt i.isLt]

theorem _parent_mass (j : ℕ) (p : Fin (2^(j+1)) → ℝ) (i : Fin (2^j)) :
    fp p (fun z => Index j z.val) i =
      p (Lower j i) + p (Upper j i) := by
  unfold fp
  rw [sum_filter, _split_sum]
  simp only [Lower_mod, Upper_mod]
  rw [sum_add_distrib]
  simp

theorem _entropy_increment (j : ℕ) (p : Fin (2^(j+1)) → ℝ) :
    finiteEntropy univ p - finiteEntropy univ
      (fp p (fun z => Index j z.val)) =
      ∑ i, pairEntropy (p (Lower j i)) (p (Upper j i)) := by
  unfold finiteEntropy
  rw [_split_sum]
  simp_rw [_parent_mass]
  simp only [pairEntropy, sum_sub_distrib, sum_add_distrib]

theorem _entropy_zero {ι : Type*} [Fintype ι] (p : ι → ℝ) (f : ι → ℕ)
    (hmass : ∑ a, p a = 1) : Entropy p f 0 = 0 := by
  have hi : ∀ a : ι, Index 0 (f a) = (0 : Fin (2^0)) := by
    intro a
    apply Fin.ext
    simp [Index]
  have hv : Distribution p f 0 0 = 1 := by
    simpa only [Distribution, fp, hi, filter_true] using hmass
  unfold Entropy finiteEntropy
  have hh : ∀ r : Fin (2^0), r=0 := by
    intro r
    apply Fin.ext
    have hr := r.isLt
    norm_num at hr
    omega
  simp_rw [hh, hv]
  simp [Real.negMulLog_def]

def Minority {ι : Type*} [Fintype ι] (p : ι → ℝ) (f : ι → ℕ) (j : ℕ) : ℝ :=
  2 * ∑ i, min (Distribution p f (j+1) (Lower j i))
    (Distribution p f (j+1) (Upper j i))

def BitBias {ι : Type*} [Fintype ι] (p : ι → ℝ) (f : ι → ℕ) (j : ℕ) : ℝ :=
  ∑ i, |Distribution p f (j+1) (Lower j i) -
    Distribution p f (j+1) (Upper j i)|

theorem _entropy_step_eq {ι : Type*} [Fintype ι] (p : ι → ℝ) (f : ι → ℕ) (j : ℕ) :
    Entropy p f (j+1) - Entropy p f j =
      ∑ i, pairEntropy (Distribution p f (j+1) (Lower j i))
        (Distribution p f (j+1) (Upper j i)) := by
  have hh := _entropy_increment j (Distribution p f (j+1))
  rw [_distribution_project p f (Nat.le_succ j)] at hh
  exact hh

theorem _entropy_step_sq {ι : Type*} [Fintype ι] (p : ι → ℝ) (f : ι → ℕ)
    (hp : ∀ a, 0 ≤ p a) (hmass : ∑ a, p a = 1) (j : ℕ) :
    (Entropy p f (j+1) - Entropy p f j)^2 ≤ 2 * Minority p f j := by
  rw [_entropy_step_eq]
  have hn := finite_pushforward_nonneg p (fun a => Index (j+1) (f a)) hp
  have hs : ∑ i, (Distribution p f (j+1) (Lower j i) +
      Distribution p f (j+1) (Upper j i)) = 1 := by
    rw [← _split_sum, Distribution, finite_pushforward_sum, hmass]
  have hh := sum_pairEntropy_sq_le _ _ (fun i => hn _) (fun i => hn _) hs
  convert hh using 1 <;> simp only [Minority, Distribution]
  ring

theorem _entropy_step_lower {ι : Type*} [Fintype ι] (p : ι → ℝ) (f : ι → ℕ)
    (hp : ∀ a, 0 ≤ p a) (j : ℕ) :
    Minority p f j * Real.log 2 ≤ Entropy p f (j+1) - Entropy p f j := by
  rw [_entropy_step_eq]
  exact sum_pairEntropy_lower _ _
    (fun i => finite_pushforward_nonneg p _ hp _) (fun i => finite_pushforward_nonneg p _ hp _)

theorem _entropy_telescope {ι : Type*} [Fintype ι] (p : ι → ℝ) (f : ι → ℕ)
    (hmass : ∑ a, p a = 1) (L : ℕ) :
    ∑ j ∈ range L, (Entropy p f (j+1) - Entropy p f j) = Entropy p f L := by
  induction L with
  | zero => simp [_entropy_zero p f hmass]
  | succ L ih => rw [sum_range_succ, ih]; ring

theorem _prefix_minority {ι : Type*} [Fintype ι] (p : ι → ℝ) (f : ι → ℕ)
    (hp : ∀ a, 0 ≤ p a) (hmass : ∑ a, p a = 1) (L : ℕ) (hL : 0<L)
    (g : ℝ) (hg : 0 ≤ g)
    (hbudget : g * L * Real.log 2 ≤ Entropy p f L) :
    g^2 * (Real.log 2)^2 / 2 * L ≤ ∑ j ∈ range L, Minority p f j := by
  have hh := minority_mass_lower (range L)
    (fun j => Entropy p f (j+1) - Entropy p f j)
    (Minority p f) (g*Real.log 2) (by simpa using hL)
    (mul_nonneg hg (Real.log_nonneg (by norm_num)))
    (fun j _ => _entropy_step_sq p f hp hmass j)
    (by rw [_entropy_telescope p f hmass]; simpa only [card_range, mul_assoc, mul_left_comm, mul_comm] using hbudget)
  convert hh using 1
  simp only [card_range]
  ring

end
end Erdos18c
-- END external module DyadicEntropy

-- BEGIN external module FiniteConvolution

/-!
Finite real convolution estimates. The summation/reindexing arguments adapt
the finite convolution infrastructure of the credited Kohlmeyer--Kruer 18(b)
source. The involution-bias contraction is used for the new dyadic mixing step.
-/

open Finset
namespace Erdos18c

noncomputable section
variable {G H : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  [Fintype H] [AddCommGroup H] [DecidableEq H]

def rc (f g : G → ℝ) (x : G) : ℝ := ∑ y, f y * g (x-y)
def realShift (h : G) (f : G → ℝ) (x : G) : ℝ := f (x+h)
def rd (h : G) (f : G → ℝ) (x : G) : ℝ := f x - f (x+h)
def finiteL1 (f : G → ℝ) : ℝ := ∑ x, |f x|
def Bias (h : G) (f : G → ℝ) : ℝ := finiteL1 (rd h f) / 2

omit [AddCommGroup G] [DecidableEq G] in
theorem finiteL1_nonneg (f : G → ℝ) : 0 ≤ finiteL1 f :=
  sum_nonneg fun _ _ => abs_nonneg _

omit [DecidableEq G] in
theorem finiteL1_shift (h : G) (f : G → ℝ) : finiteL1 (realShift h f) = finiteL1 f := by
  exact Fintype.sum_equiv (Equiv.addRight h) _ _ (fun _ => rfl)

omit [DecidableEq G] in
theorem sum_realConvolution (f g : G → ℝ) :
    ∑ x, rc f g x = (∑ x, f x) * (∑ x, g x) := by
  simp only [rc]
  rw [sum_comm]
  calc
    (∑ y, ∑ x, f y * g (x-y)) = ∑ y, f y * ∑ x, g x := by
      apply sum_congr rfl
      intro y _
      rw [← mul_sum]
      congr 1
      exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)
    _ = _ := (sum_mul _ _ _).symm

omit [DecidableEq G] in
theorem realConvolution_nonneg {f g : G → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : G) :
    0 ≤ rc f g x := sum_nonneg (fun y _ => mul_nonneg (hf y) (hg _))

omit [DecidableEq G] in
theorem finiteL1_convolution_le (f g : G → ℝ) :
    finiteL1 (rc f g) ≤ finiteL1 f * finiteL1 g := by
  calc
    _ ≤ ∑ x, ∑ y, |f y| * |g (x-y)| := by
      apply sum_le_sum
      intro x _
      simpa only [rc, abs_mul] using abs_sum_le_sum_abs (s := univ) (f := fun y => f y * g (x-y))
    _ = ∑ y, |f y| * ∑ x, |g x| := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [← mul_sum]
      congr 1
      exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)
    _ = _ := (sum_mul _ _ _).symm

omit [DecidableEq G] in
theorem _shift_right (h : G) (f g : G → ℝ) :
    rc f (realShift h g) = realShift h (rc f g) := by
  funext x
  apply sum_congr rfl
  intro y _
  dsimp [realShift]
  congr 2
  abel

omit [DecidableEq G] in
theorem _shift_left (h : G) (f g : G → ℝ) :
    rc (realShift h f) g = realShift h (rc f g) := by
  funext x
  refine Fintype.sum_equiv (Equiv.addRight h) _ _ ?_
  intro y
  dsimp [realShift]
  congr 2
  abel

omit [DecidableEq G] in
theorem _difference_right (h : G) (f g : G → ℝ) :
    rc f (rd h g) = rd h (rc f g) := by
  funext x
  have hh := congrFun (_shift_right h f g) x
  simpa only [rc, rd, mul_sub, sum_sub_distrib,
    realShift] using congrArg (fun z => rc f g x - z) hh

omit [DecidableEq G] in
theorem _difference_left (h : G) (f g : G → ℝ) :
    rc (rd h f) g = rd h (rc f g) := by
  funext x
  have hh := congrFun (_shift_left h f g) x
  simpa only [rc, rd, sub_mul, sum_sub_distrib,
    realShift] using congrArg (fun z => rc f g x - z) hh

theorem _double_difference (h : G) (hh : h+h=0) (f g : G → ℝ) (x : G) :
    rc (rd h f) (rd h g) x =
      2 * rd h (rc f g) x := by
  rw [_difference_left, _difference_right]
  simp only [rd, add_assoc, hh, add_zero]
  ring

omit [DecidableEq G] in
theorem Bias_nonneg (h : G) (f : G → ℝ) : 0 ≤ Bias h f :=
  div_nonneg (finiteL1_nonneg _) (by norm_num)

omit [DecidableEq G] in
theorem Bias_le_l1 (h : G) (f : G → ℝ) : Bias h f ≤ finiteL1 f := by
  have hb : finiteL1 (rd h f) ≤ finiteL1 f + finiteL1 (realShift h f) := by
    calc
      _ ≤ ∑ x, (|f x| + |f (x+h)|) := sum_le_sum (fun x _ => abs_sub _ _)
      _ = _ := sum_add_distrib
  rw [finiteL1_shift] at hb
  unfold Bias
  linarith

theorem Bias_convolution_le (h : G) (hh : h+h=0) (f g : G → ℝ) :
    Bias h (rc f g) ≤ Bias h f * Bias h g := by
  have hb := finiteL1_convolution_le (rd h f) (rd h g)
  have he : finiteL1 (rc (rd h f) (rd h g)) =
      2 * finiteL1 (rd h (rc f g)) := by
    simp only [finiteL1, _double_difference h hh, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [mul_sum]
  rw [he] at hb
  unfold Bias
  nlinarith

def rcp (f : G → ℝ) : ℕ → G → ℝ
  | 0 => fun x => if x=0 then 1 else 0
  | r+1 => rc f (rcp f r)

theorem Bias_convolutionPow_le (h : G) (hh : h+h=0) (f : G → ℝ) (r : ℕ) :
    Bias h (rcp f r) ≤ Bias h f ^ r := by
  induction r with
  | zero =>
    have hb := Bias_le_l1 h (rcp f 0)
    have hd : finiteL1 (rcp f 0) = 1 := by
      calc
        _ = ∑ x : G, if x=0 then (1:ℝ) else 0 := by
          apply sum_congr rfl
          intro x _
          by_cases hx : x=0 <;> simp [rcp,hx]
        _ = 1 := by simp
    simpa only [hd, pow_zero] using hb
  | succ r ih =>
    calc
      _ ≤ Bias h f * Bias h (rcp f r) :=
        Bias_convolution_le h hh _ _
      _ ≤ Bias h f * Bias h f ^ r :=
        mul_le_mul_of_nonneg_left ih (Bias_nonneg _ _)
      _ = _ := by rw [pow_succ]; ring

theorem realConvolutionPow_probability {f : G → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hsum : ∑ x, f x = 1) (r : ℕ) :
    (∀ x, 0 ≤ rcp f r x) ∧ ∑ x, rcp f r x = 1 := by
  induction r with
  | zero => simp [rcp]; intro x; split_ifs <;> norm_num
  | succ r ih => exact ⟨realConvolution_nonneg hf ih.1, by rw [rcp, sum_realConvolution, hsum, ih.2, one_mul]⟩

theorem sum_test_pushforward {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ι → ℝ) (T : ι → κ) (h : κ → ℝ) :
    (∑ b, h b * fp p T b) = ∑ a, h (T a) * p a := by
  simp only [fp, mul_sum, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [mul_ite, mul_zero]
  simp

omit [DecidableEq G] in
theorem sum_test_realConvolution (f g h : G → ℝ) :
    (∑ a, h a * rc f g a) = ∑ x, ∑ y, h (x+y) * f x * g y := by
  simp only [rc, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ ?_
  intro z
  simp only [Equiv.subRight_apply]
  have he : x+(z-x)=z := by abel
  rw [he]
  ring

theorem _pushforward_left {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (T : ι → G) (g : G → ℝ) (a : G) :
    rc (fp p T) g a = ∑ x, p x * g (a-T x) := by
  simpa only [rc, mul_comm] using sum_test_pushforward p T (fun b => g (a-b))

omit [DecidableEq G] in
theorem _realConvolution (f g : G → ℝ) (T : G →+ H) :
    fp (rc f g) T =
      rc (fp f T) (fp g T) := by
  funext a
  calc
    _ = ∑ z : G, (if T z=a then (1:ℝ) else 0) * rc f g z := by
      simp only [fp, sum_filter, ite_mul, one_mul, zero_mul]
    _ = ∑ x : G, ∑ y : G, (if T (x+y)=a then (1:ℝ) else 0) * f x * g y :=
      sum_test_realConvolution f g _
    _ = ∑ x : G, f x * fp g T (a-T x) := by
      apply sum_congr rfl
      intro x _
      simp only [fp, sum_filter, mul_sum]
      apply sum_congr rfl
      intro y _
      rw [map_add]
      by_cases hy : T y = a-T x
      · simp [hy]
      · have hxy : T x+T y ≠ a := by
          intro heq
          exact hy ((eq_sub_iff_add_eq').mpr heq)
        simp [hy,hxy]
    _ = _ := (_pushforward_left f T _ a).symm

theorem _realConvolutionPow (f : G → ℝ) (T : G →+ H) (r : ℕ) :
    fp (rcp f r) T =
      rcp (fp f T) r := by
  induction r with
  | zero =>
    funext a
    simp only [rcp, fp, sum_filter]
    have he (x : G) : (if T x=a then (if x=0 then (1:ℝ) else 0) else 0) =
        if x=0 then (if a=0 then 1 else 0) else 0 := by
      by_cases hx : x=0
      · subst x; simp [eq_comm]
      · simp [hx]
    simp_rw [he]
    simp
  | succ r ih => rw [rcp, _realConvolution, ih, rcp]

omit [DecidableEq G] [Fintype H] in
theorem _shift (f : G → ℝ) (T : G →+ H) (h : G) :
    fp (realShift h f) T = realShift (T h) (fp f T) := by
  funext b
  simp only [fp, realShift, sum_filter]
  refine Fintype.sum_equiv (Equiv.addRight h) _ _ ?_
  intro a
  simp [map_add]

omit [DecidableEq G] [Fintype H] in
theorem _difference (f : G → ℝ) (T : G →+ H) (h : G) :
    fp (rd h f) T = rd (T h) (fp f T) := by
  have he : fp (rd h f) T =
      fun b => fp f T b - fp (realShift h f) T b := by
    funext b
    simp only [fp, rd, realShift, sum_sub_distrib]
  rw [he, _shift]
  rfl

omit [AddCommGroup G] [AddCommGroup H] in
theorem finiteL1_pushforward_injective (f : G → ℝ) (T : G → H) (hT : Function.Injective T) :
    finiteL1 (fp f T) = finiteL1 f := by
  have he (b : H) : |fp f T b| = fp (fun a => |f a|) T b := by
    by_cases hx : ∃ a, T a=b
    · obtain ⟨a,rfl⟩ := hx
      simp [fp, hT.eq_iff, sum_filter]
    · have hn (a : G) : T a ≠ b := fun ha => hx ⟨a,ha⟩
      simp [fp, hn]
  unfold finiteL1
  simp_rw [he]
  exact finite_pushforward_sum _ _

theorem Bias_pushforward (f : G → ℝ) (T : G →+ H)
    (hT : Function.Injective T) (h : G) :
    Bias (T h) (fp f T) = Bias h f := by
  unfold Bias
  rw [← _difference, finiteL1_pushforward_injective _ T hT]

def finiteMixture {ι : Type*} [Fintype ι] (w : ι → ℝ) (F : ι → G → ℝ) (x : G) : ℝ :=
  ∑ i, w i * F i x

omit [AddCommGroup G] [DecidableEq G] in
theorem sum_finiteMixture {ι : Type*} [Fintype ι] (w : ι → ℝ) (F : ι → G → ℝ) :
    ∑ x, finiteMixture w F x = ∑ i, w i * ∑ x, F i x := by
  simp only [finiteMixture]
  rw [sum_comm]
  simp only [mul_sum]

omit [Fintype G] [AddCommGroup G] [DecidableEq G] in
theorem finiteMixture_nonneg {ι : Type*} [Fintype ι] (w : ι → ℝ) (F : ι → G → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hF : ∀ i x, 0 ≤ F i x) (x : G) : 0 ≤ finiteMixture w F x :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (hF i x)

omit [AddCommGroup G] [DecidableEq G] [Fintype H] [AddCommGroup H] in
theorem _finiteMixture {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (F : ι → G → ℝ) (T : G → H) :
    fp (finiteMixture w F) T = finiteMixture w (fun i => fp (F i) T) := by
  funext b
  unfold fp finiteMixture
  rw [sum_comm]
  simp only [mul_sum]

omit [DecidableEq G] in
theorem Bias_finiteMixture {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (F : ι → G → ℝ) (hw : ∀ i, 0 ≤ w i) (h : G) :
    Bias h (finiteMixture w F) ≤ ∑ i, w i * Bias h (F i) := by
  have hinner (x : G) : rd h (finiteMixture w F) x =
      ∑ i, w i * rd h (F i) x := by
    simp only [finiteMixture, rd, mul_sub, sum_sub_distrib]
  have hb : finiteL1 (rd h (finiteMixture w F)) ≤
      ∑ i, w i * finiteL1 (rd h (F i)) := by
    unfold finiteL1
    simp_rw [hinner]
    calc
      _ ≤ ∑ x, ∑ i, |w i * rd h (F i) x| :=
        sum_le_sum fun x _ => abs_sum_le_sum_abs _ _
      _ = _ := by
        rw [sum_comm]
        simp only [abs_mul, abs_of_nonneg (hw _), mul_sum]
  unfold Bias
  simp_rw [← mul_div_assoc]
  rw [← sum_div]
  exact div_le_div_of_nonneg_right hb (by norm_num)

end
end Erdos18c
-- END external module FiniteConvolution

-- BEGIN external module DyadicConvolution

open Finset
namespace Erdos18c
noncomputable section

def Project {u v : ℕ} (h : u ≤ v) : Fin (2^v) →+ Fin (2^u) where
  toFun x := Index u x.val
  map_zero' := by apply Fin.ext; simp [Index]
  map_add' x y := by
    apply Fin.ext
    change (x.val+y.val) % 2^v % 2^u = (x.val%2^u+y.val%2^u)%2^u
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h)]
    exact Nat.add_mod _ _ _

def Half (j : ℕ) : Fin (2^(j+1)) := ⟨2^j, by
  have hp : 0 < (2:ℕ)^j := pow_pos (by norm_num) _
  rw [pow_succ]
  omega⟩

theorem Half_add_self (j : ℕ) : Half j + Half j = 0 := by
  apply Fin.ext
  change (2^j+2^j)%2^(j+1)=0
  have hh : 2^j+2^j=2^(j+1) := by rw [pow_succ]; omega
  rw [hh, Nat.mod_self]

@[simp] theorem Lower_add_half (j : ℕ) (i : Fin (2^j)) :
    Lower j i + Half j = Upper j i := by
  apply Fin.ext
  change (i.val+2^j)%2^(j+1)=2^j+i.val
  have hi := i.isLt
  rw [Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
  omega

@[simp] theorem Upper_add_half (j : ℕ) (i : Fin (2^j)) :
    Upper j i + Half j = Lower j i := by
  apply Fin.ext
  change (2^j+i.val+2^j)%2^(j+1)=i.val
  have he : 2^j+i.val+2^j=2^(j+1)+i.val := by rw [pow_succ]; omega
  rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (i.isLt.trans_le (by rw [pow_succ]; omega))]

theorem _involutionBias (j : ℕ) (p : Fin (2^(j+1)) → ℝ) :
    Bias (Half j) p = ∑ i, |p (Lower j i)-p (Upper j i)| := by
  unfold Bias finiteL1 rd
  rw [_split_sum]
  simp only [Lower_add_half, Upper_add_half,
    abs_sub_comm (p (Upper j _)) (p (Lower j _))]
  rw [sum_add_distrib]
  ring

theorem _bitBias_eq_involution {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (f : ι → ℕ) (j : ℕ) :
    BitBias p f j = Bias (Half j) (Distribution p f (j+1)) :=
  (_involutionBias j _).symm

theorem abs_sub_add_two_min (x y : ℝ) : |x-y|+2*min x y=x+y := by
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
  · rw [min_eq_right hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]; ring

theorem _bitBias_add_minority {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (f : ι → ℕ) (hmass : ∑ a, p a=1) (j : ℕ) :
    BitBias p f j + Minority p f j = 1 := by
  have hs := sum_congr (s₁ := univ) rfl (fun (i : Fin (2^j)) _ =>
    abs_sub_add_two_min (Distribution p f (j+1) (Lower j i))
      (Distribution p f (j+1) (Upper j i)))
  rw [sum_add_distrib, ← mul_sum] at hs
  change BitBias p f j + Minority p f j = _ at hs
  rw [← _split_sum, Distribution, finite_pushforward_sum, hmass] at hs
  exact hs

theorem Minority_nonneg {ι : Type*} [Fintype ι] (p : ι → ℝ) (f : ι → ℕ)
    (hp : ∀ a, 0 ≤ p a) (j : ℕ) : 0 ≤ Minority p f j := by
  unfold Minority
  apply mul_nonneg (by norm_num)
  apply sum_nonneg
  intro i _
  exact le_min (finite_pushforward_nonneg p _ hp _) (finite_pushforward_nonneg p _ hp _)

theorem _bitBias_convolutionPow {k j : ℕ} (hj : j+1 ≤ k)
    (p : Fin (2^k) → ℝ) (r : ℕ) :
    BitBias (rcp p r) Fin.val j ≤ (BitBias p Fin.val j)^r := by
  rw [_bitBias_eq_involution, _bitBias_eq_involution]
  change Bias (Half j)
    (fp (rcp p r) (Project hj)) ≤ _
  rw [_realConvolutionPow]
  exact Bias_convolutionPow_le _ (Half_add_self j) _ r

end
end Erdos18c
-- END external module DyadicConvolution

-- BEGIN external module DyadicDilations

open Finset
namespace Erdos18c
noncomputable section

def Multiplier (k a : ℕ) (x : Fin (2^k)) : Fin (2^k) :=
  Index k (2^a*x.val)

def Dilate (k a : ℕ) (p : Fin (2^k) → ℝ) : Fin (2^k) → ℝ :=
  fp p (Multiplier k a)

def ScaleBit (a j : ℕ) : Fin (2^(j+1)) →+ Fin (2^(a+j+1)) where
  toFun x := ⟨2^a*x.val, by
    rw [show (2:ℕ)^(a+j+1)=2^a*2^(j+1) by rw [Nat.add_assoc, pow_add]]
    exact Nat.mul_lt_mul_of_pos_left x.isLt (by positivity)⟩
  map_zero' := by apply Fin.ext; simp
  map_add' x y := by
    apply Fin.ext
    change 2^a*((x.val+y.val)%2^(j+1)) = (2^a*x.val+2^a*y.val)%2^(a+j+1)
    rw [← Nat.mul_add, show (2:ℕ)^(a+j+1)=2^a*2^(j+1) by rw [Nat.add_assoc, pow_add], Nat.mul_mod_mul_left]

theorem ScaleBit_injective (a j : ℕ) : Function.Injective (ScaleBit a j) := by
  intro x y h
  apply Fin.ext
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^a) (congrArg Fin.val h)

theorem ScaleBit_half (a j : ℕ) :
    ScaleBit a j (Half j) = Half (a+j) := by
  apply Fin.ext
  change 2^a*2^j=2^(a+j)
  exact (pow_add 2 a j).symm

theorem Dilate_project_bit {k j a : ℕ} (hj : a+j+1 ≤ k)
    (p : Fin (2^k) → ℝ) :
    Distribution (Dilate k a p) Fin.val (a+j+1) =
      fp (Distribution p Fin.val (j+1)) (ScaleBit a j) := by
  unfold Distribution Dilate
  rw [finite_pushforward_comp, finite_pushforward_comp]
  congr 1
  funext x
  apply Fin.ext
  dsimp [Index,Multiplier,ScaleBit]
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hj), Nat.add_assoc, pow_add, Nat.mul_mod_mul_left]

theorem Dilate_bitBias_add {k a j : ℕ} (hj : a+(j+1) ≤ k)
    (p : Fin (2^k) → ℝ) :
    BitBias (Dilate k a p) Fin.val (a+j) = BitBias p Fin.val j := by
  rw [_bitBias_eq_involution, _bitBias_eq_involution]
  rw [Dilate_project_bit (by omega : a+j+1≤k)]
  have hh := Bias_pushforward (Distribution p Fin.val (j+1))
    (ScaleBit a j) (ScaleBit_injective _ _) (Half j)
  rw [ScaleBit_half] at hh
  exact hh

theorem Dilate_bitBias {k a j : ℕ} (hj : j<k) (ha : a≤j)
    (p : Fin (2^k) → ℝ) :
    BitBias (Dilate k a p) Fin.val j = BitBias p Fin.val (j-a) := by
  have he : a+(j-a)=j := Nat.add_sub_of_le ha
  have hh := Dilate_bitBias_add (a:=a) (j:=j-a) (by omega : a+(j-a+1) ≤ k) p
  simpa only [he] using hh

theorem BitBias_le_one {ι : Type*} [Fintype ι] (p : ι → ℝ) (f : ι → ℕ)
    (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a=1) (j : ℕ) : BitBias p f j ≤ 1 := by
  rw [_bitBias_eq_involution]
  have hn := finite_pushforward_nonneg p (fun a => Index (j+1) (f a)) hp
  have hs : finiteL1 (Distribution p f (j+1))=1 := by
    simp only [finiteL1, Distribution, abs_of_nonneg (hn _), finite_pushforward_sum, hsum]
  exact (Bias_le_l1 _ _).trans_eq hs

theorem Dilate_nonneg {k a : ℕ} (p : Fin (2^k) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (x : Fin (2^k)) : 0 ≤ Dilate k a p x :=
  finite_pushforward_nonneg p _ hp x

theorem Dilate_sum {k a : ℕ} (p : Fin (2^k) → ℝ) :
    ∑ x, Dilate k a p x = ∑ x, p x := finite_pushforward_sum _ _

end
end Erdos18c
-- END external module DyadicDilations

-- BEGIN external module HarmonicMixing

open Finset
namespace Erdos18c
noncomputable section

def Sum (k : ℕ) : ℝ := ∑ a ∈ range k, 1 / ((a:ℝ)+1)
def Weight (k a : ℕ) : ℝ := (1 / ((a:ℝ)+1)) / Sum k
def Law (k : ℕ) (p : Fin (2^k) → ℝ) : Fin (2^k) → ℝ :=
  finiteMixture (fun a : Fin k => Weight k a.val) (fun a => Dilate k a.val p)

theorem Sum_pos (k : ℕ) (hk : 0<k) : 0 < Sum k := by
  have hb : (1:ℝ) ≤ Sum k := by
    calc
      1 = 1 / ((0:ℝ)+1) := by norm_num
      _ ≤ _ := by
        simpa [Sum] using single_le_sum (f := fun a : ℕ => 1/((a:ℝ)+1))
          (fun a _ => by positivity) (mem_range.mpr hk)
  linarith

theorem Weight_nonneg (k a : ℕ) : 0 ≤ Weight k a := by
  unfold Weight Sum
  positivity

theorem Weight_sum (k : ℕ) (hk : 0<k) :
    ∑ a ∈ range k, Weight k a = 1 := by
  unfold Weight
  rw [← sum_div]
  change Sum k / Sum k = 1
  exact div_self (Sum_pos k hk).ne'

theorem Law_probability (k : ℕ) (hk : 0<k) (p : Fin (2^k) → ℝ)
    (hp : ∀ x, 0≤p x) (hs : ∑ x, p x=1) :
    (∀ x, 0≤Law k p x) ∧ ∑ x, Law k p x=1 := by
  constructor
  · exact finiteMixture_nonneg _ _ (fun a => Weight_nonneg _ _)
      (fun a => Dilate_nonneg p hp)
  · rw [Law,sum_finiteMixture]
    simp_rw [Dilate_sum, hs, mul_one]
    rw [Fin.sum_univ_eq_sum_range]
    exact Weight_sum k hk

def Defect (k j : ℕ) (p : Fin (2^k) → ℝ) : ℝ :=
  ∑ a ∈ range (j+1), Weight k a * Minority p Fin.val (j-a)

theorem Defect_lower (k j : ℕ) (hk : 0<k) (p : Fin (2^k) → ℝ)
    (hp : ∀ x, 0≤p x) (c : ℝ)
    (hmass : c * (j+1:ℕ) ≤ ∑ t ∈ range (j+1), Minority p Fin.val t) :
    c / Sum k ≤ Defect k j p := by
  have href : (∑ a ∈ range (j+1), Minority p Fin.val (j-a)) =
      ∑ t ∈ range (j+1), Minority p Fin.val t := by
    simpa using sum_range_reflect (Minority p Fin.val) (j+1)
  have hh := _reciprocal_lower (range (j+1))
    (fun a => Minority p Fin.val (j-a)) (fun a => (a:ℝ)+1)
    (j+1:ℕ) (Sum k) c (by positivity) (Sum_pos k hk)
    (fun a _ => Minority_nonneg p Fin.val hp (j-a))
    (fun a ha => ⟨by positivity, by exact_mod_cast (mem_range.mp ha)⟩)
    (by rwa [href])
  apply hh.trans_eq
  unfold Defect Weight
  rw [sum_div]
  apply sum_congr rfl
  intro a _
  ring

theorem Law_bias (k j : ℕ) (hj : j<k) (p : Fin (2^k) → ℝ)
    (hp : ∀ x, 0≤p x) (hs : ∑ x,p x=1) :
    BitBias (Law k p) Fin.val j ≤ 1 - Defect k j p := by
  have hk : 0<k := by omega
  let b := fun a : ℕ => BitBias (Dilate k a p) Fin.val j
  have hble (a : ℕ) : b a ≤ 1 := by
    apply BitBias_le_one
    · exact Dilate_nonneg p hp
    · rw [Dilate_sum,hs]
  have hpos (a : ℕ) : 0 ≤ Weight k a * (1-b a) :=
    mul_nonneg (Weight_nonneg _ _) (sub_nonneg.mpr (hble a))
  have hpartial : Defect k j p ≤ ∑ a ∈ range k, Weight k a*(1-b a) := by
    calc
      _ = ∑ a ∈ range (j+1), Weight k a*(1-b a) := by
        apply sum_congr rfl
        intro a ha
        have haj : a≤j := by have := mem_range.mp ha; omega
        have hb := Dilate_bitBias hj haj p
        have hu := _bitBias_add_minority p Fin.val hs (j-a)
        dsimp [b]
        rw [hb]
        congr 1
        linarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun a _ _ => hpos a)
  have htotal : (∑ a ∈ range k, Weight k a*(1-b a)) =
      1 - ∑ a ∈ range k, Weight k a*b a := by
    simp_rw [mul_sub, mul_one]
    rw [sum_sub_distrib,Weight_sum k hk]
  rw [htotal] at hpartial
  have hb : BitBias (Law k p) Fin.val j ≤
      ∑ a ∈ range k, Weight k a*b a := by
    rw [_bitBias_eq_involution]
    change Bias (Half j)
      (fp (Law k p) (Project (Nat.succ_le_of_lt hj))) ≤ _
    rw [Law,_finiteMixture]
    have hh := Bias_finiteMixture
      (fun a : Fin k => Weight k a.val)
      (fun a : Fin k => fp (Dilate k a.val p) (Project (Nat.succ_le_of_lt hj)))
      (fun a => Weight_nonneg _ _) (Half j)
    apply hh.trans_eq
    calc
      _ = ∑ a : Fin k, Weight k a.val * BitBias (Dilate k a.val p) Fin.val j := by
        apply sum_congr rfl
        intro a _
        congr 1
        exact (_bitBias_eq_involution _ Fin.val j).symm
      _ = _ := Fin.sum_univ_eq_sum_range (fun a => Weight k a*b a) k
  linarith

theorem BitBias_nonneg {ι : Type*} [Fintype ι] (p : ι → ℝ) (f : ι → ℕ) (j : ℕ) :
    0 ≤ BitBias p f j := sum_nonneg fun _ _ => abs_nonneg _

theorem _entropy_lower_of_bias {k : ℕ} (p : Fin (2^k) → ℝ)
    (hp : ∀ x, 0≤p x) (hs : ∑ x,p x=1) (δ : ℝ)
    (hb : ∀ j<k, BitBias p Fin.val j ≤ δ) :
    (k:ℝ) * Real.log 2 * (1-δ) ≤ Entropy p Fin.val k := by
  have hlower : ∀ j∈range k, Real.log 2 * (1-δ) ≤
      Entropy p Fin.val (j+1)-Entropy p Fin.val j := by
    intro j hj
    have hbi := hb j (mem_range.mp hj)
    have he := _bitBias_add_minority p Fin.val hs j
    have hu : 1-δ ≤ Minority p Fin.val j := by linarith
    have hh := _entropy_step_lower p Fin.val hp j
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hu hlog]
  have hh := sum_le_sum hlower
  rw [_entropy_telescope p Fin.val hs] at hh
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id,mul_assoc] using hh

theorem Law_power_entropy (k r : ℕ) (hk : 0<k) (p : Fin (2^k) → ℝ)
    (hp : ∀ x, 0≤p x) (hs : ∑ x,p x=1) (g : ℝ) (hg : 0≤g)
    (hprefix : ∀ L, 0<L → L≤k → g * L * Real.log 2 ≤ Entropy p Fin.val L) :
    (k:ℝ) * Real.log 2 *
      (1-Real.exp (-(r:ℝ)*(g^2*(Real.log 2)^2/2)/Sum k)) ≤
      Entropy (rcp (Law k p) r) Fin.val k := by
  let c := g^2*(Real.log 2)^2/2
  let t := c/Sum k
  have hprob := Law_probability k hk p hp hs
  have hout := realConvolutionPow_probability hprob.1 hprob.2 r
  apply _entropy_lower_of_bias _ hout.1 hout.2
  intro j hj
  have hm := _prefix_minority p Fin.val hp hs (j+1) (by omega) g hg
    (hprefix (j+1) (by omega) (by omega))
  have hdef := Defect_lower k j hk p hp c hm
  have hb0 := Law_bias k j hj p hp hs
  have hb : BitBias (Law k p) Fin.val j ≤ 1-t := by
    dsimp [t]
    linarith
  have hnonneg := BitBias_nonneg (Law k p) Fin.val j
  have hbase : 0 ≤ 1-t := hnonneg.trans hb
  have hpwr := pow_le_pow_left₀ hnonneg hb r
  have hexp : 1-t ≤ Real.exp (-t) := by
    have hh := Real.add_one_le_exp (-t)
    linarith
  have hpowexp := pow_le_pow_left₀ hbase hexp r
  have hconv := _bitBias_convolutionPow (Nat.succ_le_of_lt hj) (Law k p) r
  have hr := hconv.trans (hpwr.trans hpowexp)
  have he : Real.exp (-t) ^ r = Real.exp (-(r:ℝ)*c/Sum k) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [t]
    ring
  rwa [he] at hr

theorem Entropy_full (k : ℕ) (p : Fin (2^k) → ℝ) :
    Entropy p Fin.val k = finiteEntropy univ p := by
  have hid (x : Fin (2^k)) : Index k x.val = x := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt x.isLt
  have he : Distribution p Fin.val k = p := by
    funext x
    simp [Distribution,fp,hid,sum_filter]
  rw [Entropy,he]

def finiteSupport {ι : Type*} [Fintype ι] (p : ι → ℝ) : Finset ι :=
  univ.filter fun x => p x≠0

theorem Law_support_large (k r : ℕ) (hk : 0<k) (p : Fin (2^k) → ℝ)
    (hp : ∀ x,0≤p x) (hs : ∑ x,p x=1) (g : ℝ) (hg : 0≤g)
    (hprefix : ∀ L,0<L → L≤k → g*L*Real.log 2 ≤ Entropy p Fin.val L)
    (hr : Real.log (2*(k:ℝ)) ≤ (r:ℝ)*(g^2*(Real.log 2)^2/2)/Sum k) :
    2^k < 2*(finiteSupport (rcp (Law k p) r)).card := by
  let P := rcp (Law k p) r
  let B := finiteSupport P
  have hprob := Law_probability k hk p hp hs
  have hout := realConvolutionPow_probability hprob.1 hprob.2 r
  have hB : B.Nonempty := by
    by_contra hB
    have hz (x : Fin (2^k)) : P x=0 := by
      by_contra hx
      exact hB ⟨x,by simp [B,finiteSupport,hx]⟩
    have hzero : ∑ x,P x=0 := sum_eq_zero fun x _ => hz x
    have hone : ∑ x,P x=1 := hout.2
    linarith
  have hcardpos : (0:ℝ)<B.card := by exact_mod_cast card_pos.mpr hB
  have hb := finite_entropy_le_log_support P B hout.1 hout.2 (fun x hx => by
    by_contra hn
    exact hx (by simp [B,finiteSupport,hn]))
  have hmain := Law_power_entropy k r hk p hp hs g hg hprefix
  rw [Entropy_full] at hmain
  change (k:ℝ)*Real.log 2*(1-Real.exp (-(r:ℝ)*(g^2*(Real.log 2)^2/2)/Sum k)) ≤ finiteEntropy univ P at hmain
  have hkp : (0:ℝ)<k := by exact_mod_cast hk
  have hexp := Real.exp_le_exp.mpr (neg_le_neg hr)
  have hrhs : Real.exp (-Real.log (2*(k:ℝ))) = (2*(k:ℝ))⁻¹ := by
    rw [Real.exp_neg,Real.exp_log (by positivity : (0:ℝ)<2*(k:ℝ))]
  rw [hrhs] at hexp
  have hdelta : (k:ℝ)*Real.exp (-(r:ℝ)*(g^2*(Real.log 2)^2/2)/Sum k) ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_left hexp hkp.le
    have hid : (k:ℝ)*(2*(k:ℝ))⁻¹ = 1/2 := by field_simp
    have hneg : -((r:ℝ)*(g^2*(Real.log 2)^2/2)/Sum k) =
        -(r:ℝ)*(g^2*(Real.log 2)^2/2)/Sum k := by ring
    rwa [hid,hneg] at hh
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hdelta hlog.le
  have hlower : ((k:ℝ)-1/2)*Real.log 2 ≤ finiteEntropy univ P := by nlinarith
  by_contra hc
  have hc' : 2*B.card ≤ 2^k := Nat.le_of_not_gt hc
  have hcR : (B.card:ℝ) ≤ (2:ℝ)^k/2 := by
    have hh : (2:ℝ)*(B.card:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hc'
    linarith
  have hlogB := Real.log_le_log hcardpos hcR
  rw [Real.log_div (by positivity : (2:ℝ)^k≠0) (by norm_num),Real.log_pow] at hlogB
  linarith

end
end Erdos18c
-- END external module HarmonicMixing

-- BEGIN external module DigitInput

open Finset Filter
namespace Erdos18c
noncomputable section

def uniformDigitWeight (A : Finset ℕ) (_a : A) : ℝ := 1/(A.card:ℝ)
def uniformDigitProjection (A : Finset ℕ) (L : ℕ) : Fin (2^L) → ℝ :=
  Distribution (uniformDigitWeight A) (fun a => a.val) L
def DigitWeight (A : Finset ℕ) (z : A × Fin 2) : ℝ := uniformDigitWeight A z.1 / 2
def DigitValue (A : Finset ℕ) (z : A × Fin 2) : ℕ := z.1.val+z.2.val
def DigitProjection (A : Finset ℕ) (L : ℕ) : Fin (2^L) → ℝ :=
  Distribution (DigitWeight A) (DigitValue A) L

theorem uniformDigitWeight_sum (A : Finset ℕ) (hA : A.Nonempty) :
    ∑ a : A, uniformDigitWeight A a = 1 := by
  have hc : (A.card:ℝ)≠0 := by exact_mod_cast (ne_of_gt (card_pos.mpr hA))
  simp only [uniformDigitWeight,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
  field_simp

theorem uniformDigitProjection_eq (A : Finset ℕ) (L : ℕ) (x : Fin (2^L)) :
    uniformDigitProjection A L x = natResidueMass A (2^L) x.val := by
  unfold uniformDigitProjection Distribution fp uniformDigitWeight
  rw [sum_filter,univ_eq_attach]
  change (∑ a ∈ A.attach, if Index L a.val=x then 1/(A.card:ℝ) else 0) = _
  rw [sum_attach A (fun a : ℕ => if Index L a=x then 1/(A.card:ℝ) else 0)]
  have he (a : ℕ) : Index L a=x ↔ Nat.ModEq (2^L) a x.val := by
    simp only [Fin.ext_iff,Index,Nat.ModEq,Nat.mod_eq_of_lt x.isLt]
  simp_rw [he]
  rw [← sum_filter]
  simp only [sum_const,nsmul_eq_mul,natResidueMass,natResidueFiber,div_eq_mul_inv,one_mul]

theorem Index_add_one (L n : ℕ) :
    Index L (n+1) = Index L n + 1 := by
  apply Fin.ext
  simp [Index,Fin.val_add,Nat.add_mod]

theorem DigitProjection_smooth (A : Finset ℕ) (L : ℕ) (x : Fin (2^L)) :
    DigitProjection A L x =
      (uniformDigitProjection A L x + uniformDigitProjection A L (x-1))/2 := by
  unfold DigitProjection uniformDigitProjection Distribution fp
  rw [sum_filter,Fintype.sum_prod_type]
  have he (a : A) :
      (∑ e : Fin 2, if Index L (DigitValue A (a,e))=x then DigitWeight A (a,e) else 0) =
      ((if Index L a.val=x then uniformDigitWeight A a else 0) +
       (if Index L a.val=x-1 then uniformDigitWeight A a else 0))/2 := by
    simp [Fin.sum_univ_two,DigitValue,DigitWeight,Index_add_one,
      eq_sub_iff_add_eq,add_div]
    split_ifs <;> ring
  simp_rw [he]
  rw [← sum_div,sum_add_distrib]
  simp only [sum_filter]

theorem uniformDigitProjection_probability (A : Finset ℕ) (hA : A.Nonempty) (L : ℕ) :
    (∀ x,0≤uniformDigitProjection A L x) ∧ ∑ x,uniformDigitProjection A L x=1 := by
  refine ⟨finite_pushforward_nonneg _ _ (fun a => by unfold uniformDigitWeight; positivity), ?_⟩
  rw [uniformDigitProjection,Distribution,finite_pushforward_sum,uniformDigitWeight_sum A hA]

theorem odd_uniform_parity (A : Finset ℕ) (hA : A.Nonempty) (hodd : ∀ a∈A,Odd a) :
    uniformDigitProjection A 1 0=0 ∧ uniformDigitProjection A 1 1=1 := by
  have hzero : uniformDigitProjection A 1 0=0 := by
    rw [uniformDigitProjection_eq]
    have he : natResidueFiber A (2^1) 0=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨haA,haM⟩ := mem_filter.mp ha
      have hm : a%2=0 := by simpa [Nat.ModEq] using haM
      have ho : a%2=1 := Nat.odd_iff.mp (hodd a haA)
      omega
    norm_num only [pow_one] at he
    simp [natResidueMass,he]
  have hs := (uniformDigitProjection_probability A hA 1).2
  have hu : (univ : Finset (Fin (2^1)))={0,1} := by decide
  rw [hu,sum_pair (by decide),hzero,zero_add] at hs
  exact ⟨hzero,hs⟩

theorem Digit_uniform_parity (A : Finset ℕ) (hA : A.Nonempty) (hodd : ∀ a∈A,Odd a)
    (x : Fin (2^1)) : DigitProjection A 1 x=1/2 := by
  have h := odd_uniform_parity A hA hodd
  have hm1 : (-1 : Fin (2^1))=1 := by decide
  have hx : x=0 ∨ x=1 := by
    by_cases h0 : x=0
    · exact Or.inl h0
    · right
      apply Fin.ext
      change x.val=1
      have hn := x.isLt
      have hz : x.val≠0 := fun he => h0 (Fin.ext he)
      norm_num at hn
      omega
  rcases hx with rfl | rfl
  · rw [DigitProjection_smooth,zero_sub,hm1,h.1,h.2]
    norm_num
  · rw [DigitProjection_smooth,sub_self,h.1,h.2]
    norm_num

theorem Digit_prefix_cap {F k u : ℕ} {c : ℝ} {A : Finset ℕ}
    (hA : BinaryBlockProfile F k k u c A) (hc : c≤2)
    (L : ℕ) (hL : 0<L) (hLk : L≤k) (x : Fin (2^L)) :
    DigitProjection A L x ≤ (2:ℝ)^(-(c/2)*(L:ℝ)) := by
  by_cases hL1 : L=1
  · subst L
    rw [Digit_uniform_parity A hA.nonempty hA.odd]
    have hh : (2:ℝ)^(-1:ℝ) ≤ (2:ℝ)^(-(c/2)*(1:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    norm_num at hh ⊢
    exact hh
  · have hLL : 2≤L := by omega
    rw [DigitProjection_smooth]
    have h1 := hA.spread L hLL hLk x.val
    have h2 := hA.spread L hLL hLk (x-1).val
    rw [← uniformDigitProjection_eq] at h1 h2
    linarith

theorem finiteEntropy_lower_of_cap {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp : ∀ x,0≤p x) (hs : ∑ x,p x=1) (M : ℝ)
    (hcap : ∀ x,p x≤M) : -Real.log M ≤ finiteEntropy univ p := by
  have hh := sum_mul_log_le_log_bound univ p (fun x _ => hp x) (fun x _ => hcap x)
  rw [hs,one_mul] at hh
  have he : finiteEntropy univ p = -(∑ x,p x*Real.log (p x)) := by
    simp [finiteEntropy,Real.negMulLog_def,neg_mul,sum_neg_distrib]
  rw [he]
  linarith

end
end Erdos18c
-- END external module DigitInput

-- BEGIN external module LocalRepresentatives

open Finset Filter
namespace Erdos18c
noncomputable section

theorem finite_pushforward_support {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (p : ι → ℝ) (T : ι → κ) (x : κ) (hx : fp p T x≠0) :
    ∃ a,T a=x ∧ p a≠0 := by
  obtain ⟨a,ha,hpa⟩ := exists_ne_zero_of_sum_ne_zero hx
  exact ⟨a,(mem_filter.mp ha).2,hpa⟩

theorem Index_add (k a b : ℕ) :
    Index k (a+b) = Index k a + Index k b := by
  apply Fin.ext
  exact Nat.add_mod _ _ _

theorem Index_scale (k a b : ℕ) :
    Index k (2^a*b) = Multiplier k a (Index k b) := by
  apply Fin.ext
  change (2^a*b)%2^k = (2^a*(b%2^k))%2^k
  simp [Nat.mul_mod]

theorem DigitValue_repr {F k u : ℕ} {c : ℝ} {A : Finset ℕ}
    (hA : BinaryBlockProfile F k k u c A) (z : A × Fin 2) :
    0<DigitValue A z ∧ DigitValue A z≤2^k ∧
      HFDM (F+2*k) (DigitValue A z) (u+1) := by
  have hu := hA.representatives z.1.val z.1.property
  have hub := hA.bounded z.1.val z.1.property
  have huo : 0<z.1.val := by
    obtain ⟨t,ht⟩ := hA.odd z.1.val z.1.property
    omega
  have he := z.2.isLt
  refine ⟨by dsimp [DigitValue]; omega,by dsimp [DigitValue]; omega,?_⟩
  by_cases hz : z.2.val=0
  · have heq : DigitValue A z=z.1.val := by dsimp [DigitValue]; omega
    rw [heq]
    exact _multiset_mono hu le_rfl (by omega)
  · have hz1 : z.2.val=1 := by omega
    have heq : DigitValue A z=z.1.val+1 := by dsimp [DigitValue]; omega
    rw [heq]
    exact _multiset_add hu (_multiset_singleton (one_dvd _))

end
end Erdos18c
-- END external module LocalRepresentatives

-- BEGIN external module LocalBounds

open Finset Filter
namespace Erdos18c
noncomputable section

theorem Sum_le (k : ℕ) : Sum k ≤ 1+Real.log (k:ℝ) := by
  have he : Sum k = (harmonic k : ℝ) := by
    simp [Sum,harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
  rw [he]
  exact harmonic_le_one_add_log k

end
end Erdos18c
-- END external module LocalBounds

-- BEGIN optimized H1 digit-supply adapter

open Finset Filter
namespace Erdos18c

theorem choose_lower_sharp_ratio {n v : ℕ} (hv : 0 < v) (_hvn : v ≤ n+1) :
    (((n + 1 - v : ℕ) : ℝ) / (v : ℝ)) ^ v ≤ (n.choose v : ℝ) := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast hv
  have hfac : (v.factorial : ℝ) ≤ (v : ℝ) ^ v := by exact_mod_cast Nat.factorial_le_pow v
  calc
    (((n + 1 - v : ℕ) : ℝ) / (v : ℝ)) ^ v =
        ((n + 1 - v : ℕ) : ℝ) ^ v / (v : ℝ) ^ v := div_pow _ _ _
    _ ≤ ((n + 1 - v : ℕ) : ℝ) ^ v / (v.factorial : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    _ ≤ (n.choose v : ℝ) := Nat.pow_le_choose v n

theorem _primeCounting_two_thirds : ∀ᶠ F : ℕ in atTop,
    (2/3:ℝ)*(F:ℝ)/Real.log (F:ℝ) ≤ (Nat.primeCounting F : ℝ) := by
  have hsmall := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).def (by norm_num : (0:ℝ)<1/100)
  have hsucc : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  filter_upwards [hsucc.eventually hsmall, eventually_ge_atTop 2] with F hs hF
  have hpos : (0:ℝ)<F := by exact_mod_cast (show 0<F by omega)
  have hlogpos : 0<Real.log (F:ℝ) := Real.log_pos (by exact_mod_cast hF)
  have hnorm : |Real.log ((F+1:ℕ):ℝ)| ≤ (1/100) * (((F+1:ℕ):ℝ)) := by
    simp only [Function.comp_apply,id_eq,Real.norm_eq_abs] at hs
    rwa [abs_of_nonneg (show (0:ℝ)≤((F+1:ℕ):ℝ) by positivity)] at hs
  have hlogsmall : Real.log ((F+1:ℕ):ℝ) ≤ (((F+1:ℕ):ℝ))/100 := by
    exact (le_abs_self _).trans (by simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hnorm)
  have hnum : (2/3:ℝ)*(F:ℝ) ≤ (F:ℝ)*Real.log 2 - Real.log ((F+1:ℕ):ℝ) := by
    have htwo := Real.log_two_gt_d9
    push_cast at hlogsmall
    have h1 : (1:ℝ)≤F := by exact_mod_cast (show 1≤F by omega)
    push_cast
    have hprod : (0.6931471803:ℝ)*(F:ℝ) ≤ (F:ℝ)*Real.log 2 := by
      simpa [mul_comm] using mul_le_mul_of_nonneg_left htwo.le hpos.le
    nlinarith
  have hprime := Chebyshev.pi_ge F
  have hh := div_le_div_of_nonneg_right hnum hlogpos.le
  calc
    (2/3:ℝ)*(F:ℝ)/Real.log (F:ℝ) = ((2/3:ℝ)*(F:ℝ))/Real.log (F:ℝ) := by ring
    _ ≤ _ := hh
    _ ≤ _ := by simpa only [Nat.cast_add,Nat.cast_one] using hprime

theorem two_rpow_fourteen_thirds_lt_twentyseven : (2:ℝ)^((14/3:ℝ)) < 27 := by
  have h1 : ((2:ℝ)^((14/3:ℝ)))^3 < (27:ℝ)^3 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2) (14/3:ℝ) 3]
    norm_num
  have ha : 0 ≤ (2:ℝ)^((14/3:ℝ)) := by positivity
  nlinarith [sq_nonneg ((27:ℝ) + (2:ℝ)^((14/3:ℝ))), sq_nonneg ((27:ℝ) - (2:ℝ)^((14/3:ℝ)))]

theorem FactorialDigits_host30_sharp {k l : ℕ}
    (hk : 2 ≤ k)
    (hklog3 : 3 ≤ Real.log (k : ℝ))
    (hklog30 : Real.log 30 ≤ (1/200 : ℝ) * Real.log (k : ℝ))
    (hklog1 : (1 : ℝ) ≤ (1/200 : ℝ) * Real.log (k : ℝ))
    (hkbig : 2 ^ 454 ≤ 30 * k + 1)
    (hprime : (2/3 : ℝ) * (30*k : ℕ) / Real.log ((30*k : ℕ) : ℝ) ≤
      (Nat.primeCounting (30*k) : ℝ))
    (hl : 1 ≤ l) (hlk : l ≤ k) :
    (2 : ℝ) ^ ((3 / Real.log (k : ℝ)) * (l : ℝ)) ≤
      (FactorialDigits (30*k) l).card := by
  let F : ℕ := 30*k
  let a : ℕ := Length F
  have hF : 2 ≤ F := by dsimp [F]; omega
  have hFposNat : 0 < F := by omega
  have hFpos : (0:ℝ) < F := by exact_mod_cast hFposNat
  have hkpos : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  have hklogpos : 0 < Real.log (k : ℝ) := by linarith
  have hlogFpos : 0 < Real.log (F : ℝ) := Real.log_pos (by exact_mod_cast hF)
  have hFval : (F : ℝ) = 30 * (k : ℝ) := by simp [F]
  have hlogFle : Real.log (F : ℝ) ≤ (201/200 : ℝ) * Real.log (k : ℝ) := by
    rw [hFval, Real.log_mul (by norm_num) hkpos.ne']
    linarith
  have haNat : 0 < a := Length_pos F
  have haR : (0:ℝ) < a := by exact_mod_cast haNat
  by_cases hsmall : l ≤ 100 * a
  · have haEight : (a : ℝ) ≤ (121/80 : ℝ) * Real.log (k : ℝ) := by
      have hlog23 : (2/3 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
      have hlogFover : Real.log (F : ℝ) / Real.log 2 ≤ (3/2 : ℝ) * Real.log (F : ℝ) := by
        rw [div_le_iff₀ (by positivity : 0 < Real.log 2)]
        have hprod := mul_le_mul_of_nonneg_left hlog23 hlogFpos.le
        nlinarith only [hprod, hlogFpos]
      have hpowlog : (2:ℝ) ^ (Nat.log 2 F) ≤ (F : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : F ≠ 0)
      have hlogpow := Real.log_le_log (by positivity : (0:ℝ) < 2^(Nat.log 2 F)) hpowlog
      rw [Real.log_pow] at hlogpow
      have hnle : (Nat.log 2 F : ℝ) ≤ Real.log (F : ℝ) / Real.log 2 :=
        (le_div_iff₀ (by positivity : 0 < Real.log 2)).mpr hlogpow
      have haub : (a : ℝ) ≤ Real.log (F : ℝ) / Real.log 2 + 1 := by
        dsimp [a,Length]
        push_cast
        linarith
      have hscale := mul_le_mul_of_nonneg_left hlogFle (by norm_num : (0:ℝ) ≤ 3/2)
      calc
        (a : ℝ) ≤ Real.log (F : ℝ) / Real.log 2 + 1 := haub
        _ ≤ (3/2 : ℝ) * Real.log (F : ℝ) + 1 := add_le_add hlogFover le_rfl
        _ ≤ (3/2 : ℝ) * ((201/200 : ℝ) * Real.log (k : ℝ)) +
            (1/200 : ℝ) * Real.log (k : ℝ) := add_le_add hscale hklog1
        _ = (121/80 : ℝ) * Real.log (k : ℝ) := by ring
    have hexp : (3 / Real.log (k : ℝ)) * (l : ℝ) ≤ 454 := by
      have hlreal : (l : ℝ) ≤ 100 * (a : ℝ) := by exact_mod_cast hsmall
      have h1 : (3 / Real.log (k : ℝ)) * (l : ℝ) ≤
          (3 / Real.log (k : ℝ)) * (100 * (a : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hlreal (by positivity)
      have h2 : (3 / Real.log (k : ℝ)) * (100 * (a : ℝ)) ≤ 454 := by
        rw [show (3 / Real.log (k : ℝ)) * (100 * (a : ℝ)) =
          (300 * (a : ℝ)) / Real.log (k : ℝ) by ring]
        rw [div_le_iff₀ hklogpos]
        nlinarith only [haEight]
      exact h1.trans h2
    have hcoeffle : (3 / Real.log (k : ℝ)) ≤ 1 := by
      rw [div_le_one hklogpos]
      exact hklog3
    have hfirst : (2 : ℝ) ^ ((3 / Real.log (k : ℝ)) * (l : ℝ)) ≤ (F + 1 : ℕ) := by
      calc
        (2 : ℝ) ^ ((3 / Real.log (k : ℝ)) * (l : ℝ)) ≤ (2 : ℝ) ^ (454 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = ((2 ^ 454 : ℕ) : ℝ) := by
          norm_num only [Nat.cast_pow, Nat.cast_ofNat]
          exact Real.rpow_natCast 2 454
        _ ≤ (F + 1 : ℕ) := by
          have hb : 2 ^ 454 ≤ F + 1 := by
            change 2 ^ 454 ≤ 30 * k + 1
            exact hkbig
          exact_mod_cast hb
    have hsecond : (2 : ℝ) ^ ((3 / Real.log (k : ℝ)) * (l : ℝ)) ≤ ((2 ^ l : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hlnonneg : (0:ℝ) ≤ l := Nat.cast_nonneg l
      nlinarith only [hcoeffle, hlnonneg]
    have hmin : (2 : ℝ) ^ ((3 / Real.log (k : ℝ)) * (l : ℝ)) ≤
        (min (F + 1) (2 ^ l) : ℕ) := by
      rw [Nat.cast_min]
      exact le_min hfirst hsecond
    exact hmin.trans (by exact_mod_cast FactorialDigits_small_integers (F := F) (l := l))
  · let v : ℕ := (l - 1) / a
    have hla : a < l := by omega
    have hvpos : 0 < v := Nat.div_pos (by omega) (by omega)
    have hmul : a * v ≤ l - 1 := Nat.mul_div_le (l - 1) a
    have hheight : F ^ v < 2 ^ l := by
      calc
        F ^ v ≤ (2 ^ a) ^ v := Nat.pow_le_pow_left
          (Nat.lt_pow_succ_log_self (by decide : 1 < 2) F).le v
        _ = 2 ^ (a * v) := (pow_mul _ _ _).symm
        _ < 2 ^ l := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    let n : ℕ := Nat.primeCounting F
    have hvposR : (0:ℝ) < v := by exact_mod_cast hvpos
    have hmulR : (a:ℝ) * (v:ℝ) ≤ (l:ℝ) := by
      have hh : (a:ℝ) * (v:ℝ) ≤ ((l-1:ℕ):ℝ) := by exact_mod_cast hmul
      have hcastl : ((l - 1 : ℕ) : ℝ) = (l:ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) hl
      rw [hcastl] at hh
      linarith
    have hvupper_l : (v:ℝ) ≤ (l:ℝ)/(a:ℝ) :=
      (le_div_iff₀ haR).mpr (by nlinarith only [hmulR])
    have hvupper_k : (v:ℝ) ≤ (k:ℝ)/(a:ℝ) := by
      have hlkR : (l:ℝ) ≤ k := by exact_mod_cast hlk
      have hdiv : (l:ℝ)/(a:ℝ) ≤ (k:ℝ)/(a:ℝ) :=
        div_le_div_of_nonneg_right hlkR haR.le
      exact hvupper_l.trans hdiv
    have hFlt2a : (F:ℝ) < (2:ℝ)^a := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) F
    have hlogFlt : Real.log (F:ℝ) < (a:ℝ)*Real.log 2 := by
      have hh := Real.log_lt_log hFpos hFlt2a
      rwa [Real.log_pow] at hh
    have hlogF_lt_seven : Real.log (F:ℝ) < (7/10:ℝ)*(a:ℝ) := by
      have hlog2lt : Real.log 2 < (7/10:ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
      have hh := mul_lt_mul_of_pos_right hlog2lt haR
      nlinarith only [hlogFlt, hh]
    have hprimeF : (2/3:ℝ)*(F:ℝ)/Real.log (F:ℝ) ≤ (n:ℝ) := by
      simpa [F,n] using hprime
    have hnvgt : (200/7:ℝ) < (n:ℝ)/(v:ℝ) := by
      have hvupper_natCast : (v:ℝ) ≤ (k:ℝ)/(a:ℝ) := hvupper_k
      have hApos : (0:ℝ) ≤ (2/3:ℝ)*(F:ℝ)/Real.log (F:ℝ) := by positivity
      have hstep1 : ((2/3:ℝ)*(F:ℝ)/Real.log (F:ℝ))/(v:ℝ) ≤ (n:ℝ)/(v:ℝ) :=
        div_le_div_of_nonneg_right hprimeF hvposR.le
      have hstep2 : ((2/3:ℝ)*(F:ℝ)/Real.log (F:ℝ))/((k:ℝ)/(a:ℝ)) ≤
          ((2/3:ℝ)*(F:ℝ)/Real.log (F:ℝ))/(v:ℝ) :=
        div_le_div_of_nonneg_left hApos hvposR hvupper_natCast
      have heq : ((2/3:ℝ)*(F:ℝ)/Real.log (F:ℝ))/((k:ℝ)/(a:ℝ)) =
          20*(a:ℝ)/Real.log (F:ℝ) := by
        rw [hFval]
        field_simp [hkpos.ne', haR.ne', hlogFpos.ne']
        ring
      have hcore : (200/7:ℝ) < 20*(a:ℝ)/Real.log (F:ℝ) := by
        have hmul : (10/7:ℝ)*Real.log (F:ℝ) < (a:ℝ) := by
          nlinarith only [hlogF_lt_seven]
        have hdiv : (10/7:ℝ) < (a:ℝ)/Real.log (F:ℝ) :=
          (lt_div_iff₀ hlogFpos).mpr (by nlinarith only [hmul])
        have hmul20 := mul_lt_mul_of_pos_right hdiv (by norm_num : (0:ℝ)<20)
        calc
          (200/7:ℝ) = (10/7:ℝ) * 20 := by norm_num
          _ < ((a:ℝ)/Real.log (F:ℝ)) * 20 := hmul20
          _ = 20*(a:ℝ)/Real.log (F:ℝ) := by ring
      rw [heq] at hstep2
      exact hcore.trans_le (hstep2.trans hstep1)
    have hvn1 : v ≤ n + 1 := by
      have hlt : (v:ℝ) < n := by
        have h1 : (1:ℝ) < (n:ℝ)/(v:ℝ) := by linarith
        have hh := (one_lt_div hvposR).mp h1
        exact hh
      have hnat : v < n := by exact_mod_cast hlt
      omega
    have hR : (27 : ℝ) ≤ (((n + 1 - v : ℕ) : ℝ) / (v : ℝ)) := by
      have hcast : ((n + 1 - v : ℕ) : ℝ) = (n:ℝ) + 1 - (v:ℝ) := by
        have hh : ((n + 1 - v : ℕ) : ℝ) = ((n+1:ℕ):ℝ) - (v:ℝ) := by
          simpa using Nat.cast_sub (R := ℝ) hvn1
        push_cast at hh
        exact hh
      have hshape : (((n + 1 - v : ℕ) : ℝ) / (v : ℝ)) = ((n:ℝ)+1)/(v:ℝ)-1 := by
        rw [hcast]
        field_simp [hvposR.ne'] <;> ring
      have hlt : (193/7:ℝ) < ((n:ℝ)+1)/(v:ℝ)-1 := by
        have hposinv : (0:ℝ) < 1/(v:ℝ) := by positivity
        have hrewrite : ((n:ℝ)+1)/(v:ℝ)-1 = (n:ℝ)/(v:ℝ)-1+1/(v:ℝ) := by
          field_simp [hvposR.ne'] <;> ring
        nlinarith only [hnvgt, hposinv, hrewrite]
      rw [hshape]
      linarith
    have hexpkey : (3 / Real.log (k : ℝ)) * (l : ℝ) ≤ (14/3 : ℝ) * (v : ℝ) := by
      have haSharp : (a : ℝ) ≤ (121/80 : ℝ) * Real.log (k : ℝ) := by
        have hlog23 : (2/3 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
        have hlogFover : Real.log (F : ℝ) / Real.log 2 ≤ (3/2 : ℝ) * Real.log (F : ℝ) := by
          rw [div_le_iff₀ (by positivity : 0 < Real.log 2)]
          have hprod := mul_le_mul_of_nonneg_left hlog23 hlogFpos.le
          nlinarith only [hprod, hlogFpos]
        have hpowlog : (2:ℝ) ^ (Nat.log 2 F) ≤ (F : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : F ≠ 0)
        have hlogpow := Real.log_le_log (by positivity : (0:ℝ) < 2^(Nat.log 2 F)) hpowlog
        rw [Real.log_pow] at hlogpow
        have hnle : (Nat.log 2 F : ℝ) ≤ Real.log (F : ℝ) / Real.log 2 :=
          (le_div_iff₀ (by positivity : 0 < Real.log 2)).mpr hlogpow
        have haub : (a : ℝ) ≤ Real.log (F : ℝ) / Real.log 2 + 1 := by
          dsimp [a,Length]
          push_cast
          linarith
        have hscale := mul_le_mul_of_nonneg_left hlogFle (by norm_num : (0:ℝ) ≤ 3/2)
        calc
          (a : ℝ) ≤ Real.log (F : ℝ) / Real.log 2 + 1 := haub
          _ ≤ (3/2 : ℝ) * Real.log (F : ℝ) + 1 := add_le_add hlogFover le_rfl
          _ ≤ (3/2 : ℝ) * ((201/200 : ℝ) * Real.log (k : ℝ)) +
              (1/200 : ℝ) * Real.log (k : ℝ) := add_le_add hscale hklog1
          _ = (121/80 : ℝ) * Real.log (k : ℝ) := by ring
      have hsucc : l - 1 < a * (v + 1) := Nat.lt_mul_div_succ (l - 1) haNat
      have hsuccR : (l:ℝ) < (a:ℝ)*((v:ℝ)+1)+1 := by
        have hh : ((l-1:ℕ):ℝ) < (a:ℝ)*((v:ℝ)+1) := by exact_mod_cast hsucc
        have hcastl : ((l - 1 : ℕ) : ℝ) = (l:ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) hl
        rw [hcastl] at hh
        linarith
      have hlargeR : 100*(a:ℝ) < (l:ℝ) := by exact_mod_cast (show 100*a<l by omega)
      have hlowerav : (49/50:ℝ)*(l:ℝ) ≤ (a:ℝ)*(v:ℝ) := by
        have haOneR : (1:ℝ) ≤ a := by exact_mod_cast haNat
        have hlinear : (49/50:ℝ)*(l:ℝ) ≤ (l:ℝ) - (a:ℝ) - 1 := by
          nlinarith only [hlargeR, haOneR]
        have hshift : (l:ℝ) - (a:ℝ) - 1 ≤ (a:ℝ)*(v:ℝ) := by
          nlinarith only [hsuccR]
        exact hlinear.trans hshift
      have hvlower : (49/50:ℝ)*((l:ℝ)/(a:ℝ)) ≤ (v:ℝ) := by
        have hh : ((49/50:ℝ)*(l:ℝ))/(a:ℝ) ≤ (v:ℝ) :=
          (div_le_iff₀ haR).mpr (by nlinarith only [hlowerav])
        simpa [mul_div_assoc] using hh
      have haMul : (a:ℝ) ≤ (343/225:ℝ)*Real.log (k:ℝ) := by
        nlinarith only [haSharp]
      have hcoeff0 : (3*(a:ℝ))/Real.log (k:ℝ) ≤ (343/75:ℝ) := by
        rw [div_le_iff₀ hklogpos]
        nlinarith only [haMul]
      have hcoeff : (3/Real.log (k:ℝ))*(a:ℝ) ≤ (343/75:ℝ) := by
        rwa [show (3/Real.log (k:ℝ))*(a:ℝ)=(3*(a:ℝ))/Real.log (k:ℝ) by ring]
      have hbase : (3/Real.log (k:ℝ)) ≤ (343/75:ℝ)/(a:ℝ) :=
        (le_div_iff₀ haR).mpr hcoeff
      have hlnonneg : (0:ℝ) ≤ l := Nat.cast_nonneg l
      have hscale := mul_le_mul_of_nonneg_right hbase hlnonneg
      have hright : ((343/75:ℝ)/(a:ℝ))*(l:ℝ) ≤ (14/3:ℝ)*(v:ℝ) := by
        have hs := mul_le_mul_of_nonneg_left hvlower (by norm_num : (0:ℝ)≤14/3)
        have heq : ((343/75:ℝ)/(a:ℝ))*(l:ℝ) =
            (14/3:ℝ) * ((49/50:ℝ) * ((l:ℝ)/(a:ℝ))) := by ring
        rw [heq]
        exact hs
      exact hscale.trans hright
    calc
      (2 : ℝ) ^ ((3 / Real.log (k : ℝ)) * (l : ℝ)) ≤
          (2 : ℝ) ^ ((14/3 : ℝ) * (v : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexpkey
      _ = ((2 : ℝ) ^ ((14/3 : ℝ))) ^ v := by
        rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) (14/3:ℝ) v]
      _ ≤ (27 : ℝ) ^ v :=
        pow_le_pow_left₀ (by positivity) two_rpow_fourteen_thirds_lt_twentyseven.le v
      _ ≤ ((((n + 1 - v : ℕ) : ℝ) / (v : ℝ))) ^ v :=
        pow_le_pow_left₀ (by norm_num) hR v
      _ ≤ (n.choose v : ℝ) := choose_lower_sharp_ratio hvpos hvn1
      _ ≤ (FactorialDigits F l).card := by
        exact_mod_cast FactorialDigits_choose_lower hheight

theorem _shortFactorialDigits_host30_sharp : ∀ᶠ k : ℕ in atTop,
    ∀ l : ℕ, 1 ≤ l → l ≤ k →
      (2 : ℝ) ^ ((3 / Real.log (k : ℝ)) * (l : ℝ)) ≤
        (FactorialDigits (30*k) l).card := by
  have htend : Tendsto (fun k : ℕ => Real.log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hFtend : Tendsto (fun k : ℕ => 30*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k (by norm_num)) tendsto_id
  filter_upwards [hFtend.eventually _primeCounting_two_thirds,
    htend.eventually_ge_atTop (200 * max 1 (Real.log 30)),
    htend.eventually_ge_atTop 3,
    eventually_ge_atTop (2^454), eventually_ge_atTop 2]
    with k hprime hlogbig hlog3 hkHuge hk2
  intro l hl hlk
  have hklogpos : 0 < Real.log (k:ℝ) := by linarith
  have hklog30 : Real.log 30 ≤ (1/200 : ℝ) * Real.log (k:ℝ) := by
    have hm : Real.log 30 ≤ max 1 (Real.log 30) := le_max_right _ _
    have hs := mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤200)
    nlinarith
  have hklog1 : (1:ℝ) ≤ (1/200 : ℝ) * Real.log (k:ℝ) := by
    have hm : (1:ℝ) ≤ max 1 (Real.log 30) := le_max_left _ _
    have hs := mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤200)
    nlinarith
  have hkbig : 2^454 ≤ 30*k+1 := by
    calc
      2^454 ≤ k := hkHuge
      _ ≤ 30*k := Nat.le_mul_of_pos_left k (by norm_num)
      _ ≤ 30*k+1 := Nat.le_succ _
  exact FactorialDigits_host30_sharp hk2 (by linarith) hklog30 hklog1 hkbig
    (by simpa using hprime) hl hlk

def InitialBits (k : ℕ) : ℕ := Nat.log 2 k

def BlockSteps (k : ℕ) : ℕ :=
  Nat.log 2 (k / InitialBits k) + 1

def DigitSet (k : ℕ) : Finset ℕ :=
  BlockSet (30*k) k (InitialBits k) (BlockSteps k)

theorem _block_endpoint_top {k : ℕ}
    (hk4 : 4 ≤ InitialBits k) :
    BlockEndpoint k (InitialBits k) (BlockSteps k) = k := by
  let b := InitialBits k
  let q := k / b
  have hb : 0 < b := by omega
  apply min_eq_left
  have hqpow : q + 1 ≤ 2 ^ BlockSteps k := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
    dsimp [BlockSteps,q]
    exact hh
  have hdiv : k < b * (q + 1) := Nat.lt_mul_div_succ k hb
  have hmul : (q + 1) * b ≤ 2 ^ BlockSteps k * b :=
    Nat.mul_le_mul_right b hqpow
  rw [Nat.mul_comm b (q+1)] at hdiv
  exact le_of_lt (lt_of_lt_of_le hdiv hmul)

theorem _blockSteps_length_le {k : ℕ}
    (hk4 : 4 ≤ InitialBits k) :
    BlockSteps k + 2 ≤ Nat.log 2 k + 1 := by
  have hqle : k / InitialBits k ≤ k / 4 :=
    Nat.div_le_div_left hk4 (by norm_num)
  have hlogle := Nat.log_mono_right (b := 2) hqle
  have hlog4 : Nat.log 2 (k / 4) = Nat.log 2 k - 2 := by
    change Nat.log 2 (k / 2^2) = Nat.log 2 k - 2
    exact Nat.log_div_base_pow 2 k 2
  have hklog : 4 ≤ Nat.log 2 k := hk4
  dsimp [BlockSteps] at hlogle ⊢
  omega

theorem InitialBits_ge_four {k : ℕ} (hk : 16 ≤ k) :
    4 ≤ InitialBits k := by
  dsimp [InitialBits]
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  exact (by norm_num : 2^4 ≤ 16).trans hk

theorem _digit_profile_large {k : ℕ} (hk : 16 ≤ k)
    {c : ℝ} (hc0 : 0 ≤ c) (hcsmall : c ≤ 1/2)
    (hD : ∀ l : ℕ, 1 ≤ l → l ≤ k →
      (2 : ℝ) ^ (c * (l : ℝ)) ≤ (FactorialDigits (30*k) l).card) :
    BinaryBlockProfile (30*k) k k (BlockSteps k + 1) c (DigitSet k) := by
  have hb4 := InitialBits_ge_four hk
  have hb : 2 ≤ InitialBits k := by omega
  have hbK : InitialBits k ≤ k := by
    dsimp [InitialBits]
    exact Nat.log_le_self 2 k
  have hF : 2 ^ InitialBits k ≤ 30*k := by
    have hkpos : k ≠ 0 := by omega
    have hh := Nat.pow_log_le_self 2 hkpos
    exact hh.trans (Nat.le_mul_of_pos_left k (by norm_num))
  have hp := _block_set_profile hb hbK hF hc0 hcsmall hD (BlockSteps k)
  have hend := _block_endpoint_top hb4
  dsimp [DigitSet]
  rwa [hend] at hp

theorem _optimized_digit_profile : ∀ᶠ k : ℕ in atTop,
    BinaryBlockProfile (30*k) k k (BlockSteps k + 1)
      (3 / Real.log (k:ℝ)) (DigitSet k) := by
  have htend : Tendsto (fun k : ℕ => Real.log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [_shortFactorialDigits_host30_sharp,
    htend.eventually_ge_atTop 6, eventually_ge_atTop 16] with k hD hlog6 hk
  have hklogpos : 0 < Real.log (k:ℝ) := by linarith
  have hc0 : 0 ≤ 3 / Real.log (k:ℝ) := by positivity
  have hcsmall : 3 / Real.log (k:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ hklogpos]
    nlinarith
  exact _digit_profile_large hk hc0 hcsmall hD

noncomputable def DigitList (A : Finset ℕ) : List ℕ :=
  A.toList ++ A.toList.map (fun a => a + 1)

theorem DigitList_length (A : Finset ℕ) :
    (DigitList A).length = 2 * A.card := by
  simp [DigitList, Finset.length_toList, two_mul]

theorem _filter_toList_length (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (A.toList.filter P).length = (A.filter P).card := by
  rw [← List.toFinset_card_of_nodup ((Finset.nodup_toList A).filter P)]
  congr 1
  ext x
  simp

theorem _filter_map_toList_length (A : Finset ℕ) (f : ℕ → ℕ)
    (P : ℕ → Prop) [DecidablePred P] :
    ((A.toList.map f).filter P).length = (A.filter fun a => P (f a)).card := by
  rw [List.filter_map, List.length_map]
  exact _filter_toList_length A (fun a => P (f a))

theorem Index_eq_iff_modEq (L n : ℕ) (x : Fin (2^L)) :
    Index L n = x ↔ Nat.ModEq (2^L) n x.val := by
  simp only [Fin.ext_iff, Index, Nat.ModEq, Nat.mod_eq_of_lt x.isLt]

theorem Index_add_one_iff (L n : ℕ) (x : Fin (2^L)) :
    Index L (n+1) = x ↔ Index L n = x - 1 := by
  rw [Index_add_one]
  exact eq_sub_iff_add_eq.symm

theorem DigitList_fiber_mass (A : Finset ℕ) (hA : A.Nonempty)
    (L : ℕ) (x : Fin (2^L)) :
    (((DigitList A).filter fun n : ℕ => Index L n = x).length : ℝ) /
        ((DigitList A).length : ℝ) =
      DigitProjection A L x := by
  have hcardpos : (A.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hA).ne'
  have hlen : (DigitList A).length = 2 * A.card := DigitList_length A
  have hfilter :
      ((DigitList A).filter fun n : ℕ => Index L n = x).length =
        (natResidueFiber A (2^L) x.val).card +
          (natResidueFiber A (2^L) (x-1).val).card := by
    unfold DigitList
    rw [List.filter_append, List.length_append]
    have hfirst :
        (A.toList.filter fun n : ℕ => Index L n = x).length =
          (natResidueFiber A (2^L) x.val).card := by
      rw [_filter_toList_length]
      congr 1
      ext a
      simp [natResidueFiber, Index_eq_iff_modEq]
    have hsecond :
        ((A.toList.map fun a => a+1).filter fun n : ℕ => Index L n = x).length =
          (natResidueFiber A (2^L) (x-1).val).card := by
      rw [_filter_map_toList_length]
      congr 1
      ext a
      constructor
      · intro ha
        obtain ⟨haA, hpred⟩ := Finset.mem_filter.mp ha
        apply Finset.mem_filter.mpr
        refine ⟨haA, ?_⟩
        have hd : Index L a = x - 1 := (Index_add_one_iff L a x).mp hpred
        exact (Index_eq_iff_modEq L a (x-1)).mp hd
      · intro ha
        obtain ⟨haA, hpred⟩ := Finset.mem_filter.mp ha
        apply Finset.mem_filter.mpr
        refine ⟨haA, ?_⟩
        have hd : Index L a = x - 1 := (Index_eq_iff_modEq L a (x-1)).mpr hpred
        exact (Index_add_one_iff L a x).mpr hd
    rw [hfirst, hsecond]
  rw [hfilter, hlen]
  have hu := uniformDigitProjection_eq A L x
  have hu1 := uniformDigitProjection_eq A L (x-1)
  rw [DigitProjection_smooth, hu, hu1]
  unfold natResidueMass
  field_simp [hcardpos]
  push_cast
  ring

theorem _multiset_to_list {F R u : ℕ}
    (h : HFDM F R u) :
    ∃ S : List ℕ, (∀ d ∈ S, d ∣ F.factorial) ∧ S.length ≤ u ∧ S.sum = R := by
  obtain ⟨s, hs, hsum, hcard⟩ := h
  refine ⟨s.toList, ?_, ?_, ?_⟩
  · intro d hd
    exact hs d (Multiset.mem_toList.mp hd)
  · rw [Multiset.length_toList]
    exact hcard
  · rw [Multiset.sum_toList, hsum]

theorem DigitList_representations {k : ℕ} (hk : 16 ≤ k)
    (hA : BinaryBlockProfile (30*k) k k (BlockSteps k + 1)
      (3 / Real.log (k:ℝ)) (DigitSet k)) :
    ∀ x ∈ DigitList (DigitSet k), x ≤ 2 ^ k ∧ ∃ S : List ℕ,
      (∀ d ∈ S, d ∣ (32 * k).factorial) ∧
      S.length ≤ Nat.log 2 k + 1 ∧ S.sum = x := by
  intro x hx
  unfold DigitList at hx
  rw [List.mem_append] at hx
  have hb4 := InitialBits_ge_four hk
  have hlenbound := _blockSteps_length_le hb4
  have hfinish (a : ℕ) (haA : a ∈ DigitSet k) (e : Fin 2)
      (hxeq : x = a + e.val) :
      x ≤ 2 ^ k ∧ ∃ S : List ℕ,
        (∀ d ∈ S, d ∣ (32 * k).factorial) ∧
        S.length ≤ Nat.log 2 k + 1 ∧ S.sum = x := by
    let z : DigitSet k × Fin 2 := ⟨⟨a, haA⟩, e⟩
    have hv := DigitValue_repr hA z
    have hval : DigitValue (DigitSet k) z = x := by
      simp [DigitValue, z, hxeq]
    obtain ⟨hpos, hbound, hrepr⟩ := hv
    have hrepr32 : HFDM (32*k)
        (DigitValue (DigitSet k) z) (BlockSteps k + 2) := by
      have hh : 30*k + 2*k = 32*k := by ring
      rwa [hh] at hrepr
    obtain ⟨S, hSdiv, hSlen, hSsum⟩ := _multiset_to_list hrepr32
    rw [hval] at hbound hSsum
    exact ⟨hbound, S, hSdiv, hSlen.trans hlenbound, hSsum⟩
  rcases hx with hx | hx
  · have haA : x ∈ DigitSet k := Finset.mem_toList.mp hx
    exact hfinish x haA 0 (by simp)
  · obtain ⟨a, haA, rfl⟩ := List.mem_map.mp hx
    exact hfinish a (Finset.mem_toList.mp haA) 1 rfl

theorem zmod_eq_dyadicIndex_iff (L n : ℕ) (x : Fin (2^L)) :
    ((n : ZMod (2^L)) = (x.val : ZMod (2^L))) ↔ Index L n = x := by
  rw [ZMod.natCast_eq_natCast_iff' n x.val (2^L), Nat.mod_eq_of_lt x.isLt]
  constructor
  · intro h
    apply Fin.ext
    exact h
  · intro h
    rw [← h]
    rfl

theorem list_filter_length_congr (xs : List ℕ) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x ↔ Q x) :
    (xs.filter P).length = (xs.filter Q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      by_cases hx : P x
      · have hq : Q x := (h x).mp hx
        simp [hx, hq, ih]
      · have hq : ¬ Q x := fun hq => hx ((h x).mpr hq)
        simp [hx, hq, ih]

theorem DigitList_cap {k : ℕ}
    (hA : BinaryBlockProfile (30*k) k k (BlockSteps k + 1)
      (3 / Real.log (k:ℝ)) (DigitSet k))
    (hc : 3 / Real.log (k:ℝ) ≤ 2)
    (L : ℕ) (hL : 0 < L) (hLk : L ≤ k) (z : ZMod (2^L)) :
    (((DigitList (DigitSet k)).filter fun n : ℕ =>
        ((n : ZMod (2^L)) = z)).length : ℝ) /
      ((DigitList (DigitSet k)).length : ℝ) ≤
        (2 : ℝ) ^ (-(3 / 2 : ℝ) * (L : ℝ) / Real.log (k:ℝ)) := by
  have : NeZero (2^L) := ⟨by positivity⟩
  let x : Fin (2^L) := ⟨z.val, z.val_lt⟩
  have hxz : (x.val : ZMod (2^L)) = z := by
    dsimp [x]
    exact ZMod.natCast_zmod_val z
  have hpred (n : ℕ) : ((n : ZMod (2^L)) = z) ↔ Index L n = x := by
    rw [← hxz]
    exact zmod_eq_dyadicIndex_iff L n x
  have hcong := list_filter_length_congr (DigitList (DigitSet k))
    (fun n : ℕ => ((n : ZMod (2^L)) = z)) (fun n : ℕ => Index L n = x) hpred
  rw [hcong, DigitList_fiber_mass _ hA.nonempty L x]
  have hcap := Digit_prefix_cap hA hc L hL hLk x
  have hrw : -( (3 / Real.log (k:ℝ)) / 2) * (L:ℝ) =
      -(3 / 2 : ℝ) * (L : ℝ) / Real.log (k:ℝ) := by ring
  rwa [hrw] at hcap

theorem zmod_filter_length_eq (xs : List ℕ) (L : ℕ) (z : ZMod (2^L)) :
    ((xs.filter fun x => (x : ZMod (2^L)) = z).length) =
    ((xs.filter fun n : ℕ => ((n : ZMod (2^L)) = z)).length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      by_cases hx : ((x : ZMod (2^L)) = z)
      · simp [hx]
        exact ih
      · simp [hx]
        exact ih

theorem _optimized_digit_law : ∀ᶠ k : ℕ in atTop,
    ∃ xs : List ℕ,
      0 < xs.length ∧
      (∀ x ∈ xs, x ≤ 2 ^ k ∧ ∃ S : List ℕ,
        (∀ d ∈ S, d ∣ (32 * k).factorial) ∧
        S.length ≤ Nat.log 2 k + 1 ∧ S.sum = x) ∧
      (∀ L : ℕ, 1 ≤ L → L ≤ k → ∀ z : ZMod (2 ^ L),
        (((xs.filter fun x => (x : ZMod (2 ^ L)) = z).length : ℝ) / (xs.length : ℝ)) ≤
          (2 : ℝ) ^ (-(3 / 2 : ℝ) * (L : ℝ) / Real.log (k : ℝ))) := by
  have htend : Tendsto (fun k : ℕ => Real.log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [_optimized_digit_profile, htend.eventually_ge_atTop 3,
    eventually_ge_atTop 16] with k hprofile hlog3 hk
  let xs := DigitList (DigitSet k)
  have hklogpos : 0 < Real.log (k:ℝ) := by linarith
  have hc : 3 / Real.log (k:ℝ) ≤ 2 := by
    have h1 : 3 / Real.log (k:ℝ) ≤ 1 := by
      rw [div_le_one hklogpos]
      exact hlog3
    linarith
  refine ⟨xs, ?_, ?_, ?_⟩
  · have hcard : 0 < (DigitSet k).card := Finset.card_pos.mpr hprofile.nonempty
    dsimp [xs]
    rw [DigitList_length]
    omega
  · exact DigitList_representations hk hprofile
  · intro L hL hLk z
    rw [zmod_filter_length_eq xs L z]
    exact DigitList_cap hprofile hc L (by omega) hLk z

-- BEGIN integrated H2 harmonic adapter
noncomputable section
def h2DigitWeight (xs : List ℕ) (_i : Fin xs.length) : ℝ := 1/(xs.length:ℝ)
def h2DigitValue (xs : List ℕ) (i : Fin xs.length) : ℕ := xs.get i
def h2DigitProjection (xs : List ℕ) (L : ℕ) : Fin (2^L) → ℝ :=
  Distribution (h2DigitWeight xs) (h2DigitValue xs) L

theorem h2DigitWeight_sum (xs : List ℕ) (hxs : 0 < xs.length) :
    ∑ i : Fin xs.length, h2DigitWeight xs i = 1 := by
  have hc : (xs.length:ℝ) ≠ 0 := by exact_mod_cast hxs.ne'
  simp only [h2DigitWeight, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  field_simp

theorem h2DigitProjection_probability (xs : List ℕ) (hxs : 0 < xs.length) (L : ℕ) :
    (∀ x, 0 ≤ h2DigitProjection xs L x) ∧ ∑ x, h2DigitProjection xs L x = 1 := by
  refine ⟨?_, ?_⟩
  · change ∀ x, 0 ≤ fp (h2DigitWeight xs) (fun i => Index L (h2DigitValue xs i)) x
    exact finite_pushforward_nonneg _ _ (fun i => by
      have hc : (0:ℝ) < xs.length := by exact_mod_cast hxs
      exact div_nonneg zero_le_one hc.le)
  · rw [h2DigitProjection, Distribution, finite_pushforward_sum, h2DigitWeight_sum xs hxs]

theorem list_filter_length_eq_indicator_sum (xs : List ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((xs.filter P).length : ℝ) =
      ∑ i : Fin xs.length, if P (xs.get i) then (1 : ℝ) else 0 := by
  have hreal : ((xs.filter P).length : ℝ) =
      (xs.map (fun x => if P x then (1 : ℝ) else 0)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
        by_cases hx : P x <;> simp [hx, ih, Nat.add_comm]
  rw [hreal]
  exact (Fin.sum_univ_fun_getElem xs (fun x => if P x then (1 : ℝ) else 0)).symm

theorem h2DigitProjection_eq_count (xs : List ℕ) (hxs : 0 < xs.length)
    (L : ℕ) (x : Fin (2^L)) :
    h2DigitProjection xs L x =
      ((xs.filter fun n : ℕ => ((n : ZMod (2^L)) = (x.val : ZMod (2^L)))).length : ℝ) /
        (xs.length : ℝ) := by
  have hlen : (xs.length:ℝ) ≠ 0 := by exact_mod_cast hxs.ne'
  change (∑ i ∈ Finset.univ.filter (fun i => Index L (h2DigitValue xs i) = x),
      h2DigitWeight xs i) = _
  rw [Finset.sum_filter]
  simp only [h2DigitWeight]
  have hfactor :
      (∑ i : Fin xs.length,
        if Index L (h2DigitValue xs i) = x then (1/(xs.length:ℝ)) else 0) =
      (1/(xs.length:ℝ)) * ∑ i : Fin xs.length,
        if Index L (h2DigitValue xs i) = x then (1:ℝ) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : Index L (h2DigitValue xs i) = x <;> simp [h]
  rw [hfactor]
  have hcount := list_filter_length_eq_indicator_sum xs
    (fun n : ℕ => ((n : ZMod (2^L)) = (x.val : ZMod (2^L))))
  have hind :
      (∑ i : Fin xs.length,
        if ((xs.get i : ℕ) : ZMod (2^L)) = (x.val : ZMod (2^L)) then (1:ℝ) else 0) =
      (∑ i : Fin xs.length,
        if Index L (xs.get i) = x then (1:ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    change (if (((xs.get i : ℕ) : ZMod (2^L)) = (x.val : ZMod (2^L))) then (1:ℝ) else 0) =
      if Index L (xs.get i) = x then (1:ℝ) else 0
    by_cases hz : ((xs.get i : ZMod (2^L)) = (x.val : ZMod (2^L)))
    · have hd : Index L (xs.get i) = x := (zmod_eq_dyadicIndex_iff L (xs.get i) x).mp hz
      rw [if_pos hz, if_pos hd]
    · have hd : ¬ Index L (xs.get i) = x := by
        intro hd
        exact hz ((zmod_eq_dyadicIndex_iff L (xs.get i) x).mpr hd)
      rw [if_neg hz, if_neg hd]
  change (1/(xs.length:ℝ)) * (∑ i : Fin xs.length,
      if Index L (xs.get i) = x then (1:ℝ) else 0) = _
  rw [← hind, ← hcount]
  field_simp [hlen]

theorem h2Digit_entropy_prefix (xs : List ℕ) (hxs : 0 < xs.length) (k : ℕ)
    (hklog : 0 < Real.log (k:ℝ))
    (hcap : ∀ L : ℕ, 1 ≤ L → L ≤ k → ∀ z : ZMod (2 ^ L),
      (((xs.filter fun n : ℕ => ((n : ZMod (2 ^ L)) = z)).length : ℝ) / (xs.length : ℝ)) ≤
        (2 : ℝ) ^ (-(3 / 2 : ℝ) * (L : ℝ) / Real.log (k:ℝ)))
    (L : ℕ) (hL : 0 < L) (hLk : L ≤ k) :
    ((3 / 2 : ℝ) / Real.log (k:ℝ)) * (L:ℝ) * Real.log 2 ≤
      Entropy (h2DigitProjection xs k) Fin.val L := by
  have he : Distribution (h2DigitProjection xs k) Fin.val L = h2DigitProjection xs L :=
    _distribution_project (h2DigitWeight xs) (h2DigitValue xs) hLk
  unfold Entropy
  rw [he]
  have hp := h2DigitProjection_probability xs hxs L
  have hcapatom : ∀ x : Fin (2^L),
      h2DigitProjection xs L x ≤
        (2 : ℝ) ^ (-(3 / 2 : ℝ) * (L : ℝ) / Real.log (k:ℝ)) := by
    intro x
    rw [h2DigitProjection_eq_count xs hxs L x]
    exact hcap L (by omega) hLk (x.val : ZMod (2^L))
  have hh := finiteEntropy_lower_of_cap _ hp.1 hp.2 _ hcapatom
  have hlogpow := Real.log_rpow (by norm_num : (0:ℝ)<2)
    (-(3 / 2 : ℝ) * (L : ℝ) / Real.log (k:ℝ))
  rw [hlogpow] at hh
  have hrw : -((-(3 / 2 : ℝ) * (L : ℝ) / Real.log (k:ℝ)) * Real.log 2) =
      ((3 / 2 : ℝ) / Real.log (k:ℝ)) * (L:ℝ) * Real.log 2 := by
    field_simp [hklog.ne']
  rw [hrw] at hh
  exact hh

theorem h2Digit_harmonicLaw_support_repr (xs : List ℕ) (k : ℕ) (x : Fin (2^k))
    (hx : Law k (h2DigitProjection xs k) x ≠ 0) :
    ∃ a : ℕ, a < k ∧ ∃ d ∈ xs, Index k (2^a*d) = x := by
  change (∑ a : Fin k, Weight k a.val *
      Dilate k a.val (h2DigitProjection xs k) x) ≠ 0 at hx
  obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero hx
  have hdilate : Dilate k a.val (h2DigitProjection xs k) x ≠ 0 :=
    (mul_ne_zero_iff.mp ha).2
  change fp (h2DigitProjection xs k) (Multiplier k a.val) x ≠ 0 at hdilate
  obtain ⟨y, hymult, hpy⟩ := finite_pushforward_support
    (h2DigitProjection xs k) (Multiplier k a.val) x hdilate
  change fp (h2DigitWeight xs)
    (fun i => Index k (h2DigitValue xs i)) y ≠ 0 at hpy
  obtain ⟨i, hi, _⟩ := finite_pushforward_support (h2DigitWeight xs)
    (fun i => Index k (h2DigitValue xs i)) y hpy
  refine ⟨a.val, a.isLt, xs.get i, List.get_mem xs i, ?_⟩
  change Index k (2^a.val * h2DigitValue xs i) = x
  have hscale := Index_scale k a.val (h2DigitValue xs i)
  rw [hi, hymult] at hscale
  exact hscale

theorem Pow_harmonicDigit_repr (xs : List ℕ) (k r : ℕ) (x : Fin (2^k))
    (hx : rcp (Law k (h2DigitProjection xs k)) r x ≠ 0) :
    ∃ w : List (ℕ × ℕ), w.length = r ∧
      (∀ p ∈ w, p.1 < k ∧ p.2 ∈ xs) ∧
      Index k ((w.map fun p => 2 ^ p.1 * p.2).sum) = x := by
  induction r generalizing x with
  | zero =>
      have hx0 : x = 0 := by
        by_contra h
        simp [rcp, h] at hx
      subst x
      exact ⟨[], by simp, by simp, by simp [Index]⟩
  | succ r ih =>
      change (∑ a, Law k (h2DigitProjection xs k) a *
        rcp (Law k (h2DigitProjection xs k)) r (x-a)) ≠ 0 at hx
      obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero hx
      obtain ⟨shift, hshift, digit, hdmem, hrep⟩ :=
        h2Digit_harmonicLaw_support_repr xs k a (mul_ne_zero_iff.mp ha).1
      obtain ⟨w, hwlen, hwvalid, hwcong⟩ := ih (x-a) (mul_ne_zero_iff.mp ha).2
      refine ⟨(shift,digit)::w, by simp [hwlen], ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hptail
        · exact ⟨hshift, hdmem⟩
        · exact hwvalid p hptail
      · rw [List.map_cons, List.sum_cons, Index_add, hrep, hwcong]
        abel

theorem h2_copy_condition_large (k : ℕ) (hk : 8 ≤ k) :
    Real.log (2*(k:ℝ)) ≤ ((Nat.log 2 k+1:ℝ)^4) *
      ((((3/2:ℝ)/Real.log (k:ℝ))^2*(Real.log 2)^2/2)/Sum k) := by
  set t := Real.log (k:ℝ)
  set q := (Nat.log 2 k+1:ℝ)
  have hkposNat : 0 < k := by omega
  have hkpos : (0:ℝ) < k := by exact_mod_cast hkposNat
  have hkR : (8:ℝ) ≤ k := by exact_mod_cast hk
  have ht2 : 2 ≤ t := by
    have hmono : Real.log 8 ≤ Real.log (k:ℝ) := Real.log_le_log (by norm_num) hkR
    have h8 : (2:ℝ) ≤ Real.log 8 := by
      rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
      have htwo := Real.log_two_gt_d9
      norm_num at htwo ⊢
      linarith
    exact h8.trans hmono
  have htpos : 0 < t := by linarith
  have hleft : Real.log (2*(k:ℝ)) ≤ (3/2)*t := by
    rw [Real.log_mul (by norm_num) hkpos.ne']
    have htwo := Real.log_two_lt_d9
    nlinarith [ht2]
  have hHpos : 0 < Sum k := Sum_pos k hkposNat
  have hHle : Sum k ≤ (3/2)*t := by
    have hh := Sum_le k
    nlinarith [ht2]
  have hpow : k < 2^(Nat.log 2 k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  have hpowR : (k:ℝ) < ((2^(Nat.log 2 k+1) : ℕ):ℝ) := by exact_mod_cast hpow
  have hqpos : 0 < q := by positivity
  have hqlog : t ≤ q*Real.log 2 := by
    have hh := Real.log_le_log hkpos hpowR.le
    rw [Nat.cast_pow, Real.log_pow] at hh
    simpa [q, t] using hh
  have hu : (0:ℝ) < 0.6931471808 := by norm_num
  have hqmul : t < q*0.6931471808 := by
    have htwo := Real.log_two_lt_d9
    have hh := mul_lt_mul_of_pos_left htwo hqpos
    linarith
  have hqt : t/0.6931471808 ≤ q := by
    rw [div_le_iff₀ hu]
    exact hqmul.le
  have hrpow : (t/0.6931471808)^4 ≤ q^4 :=
    pow_le_pow_left₀ (div_nonneg htpos.le hu.le) hqt 4
  have hsq : (0.6931471803:ℝ)^2 ≤ (Real.log 2)^2 :=
    pow_le_pow_left₀ (by norm_num) Real.log_two_gt_d9.le 2
  have hg20 : 0 ≤ ((3/2:ℝ)/t)^2 := by positivity
  have hmulsq := mul_le_mul_of_nonneg_left hsq hg20
  have hAlower : ((3/2:ℝ)/t)^2*(0.6931471803)^2/2 ≤
      ((3/2:ℝ)/t)^2*(Real.log 2)^2/2 := by
    have hh := mul_le_mul_of_nonneg_right hmulsq (by norm_num : (0:ℝ) ≤ 1/2)
    nlinarith
  have hA_nonneg : 0 ≤ ((3/2:ℝ)/t)^2*(Real.log 2)^2/2 := by positivity
  have hdiv : (((3/2:ℝ)/t)^2*(Real.log 2)^2/2)/((3/2)*t) ≤
      (((3/2:ℝ)/t)^2*(Real.log 2)^2/2)/Sum k :=
    div_le_div_of_nonneg_left hA_nonneg hHpos hHle
  have htDpos : 0 < (3/2)*t := mul_pos (by norm_num) htpos
  have hA0div_nonneg : 0 ≤ (((3/2:ℝ)/t)^2*(0.6931471803)^2/2)/((3/2)*t) := by
    exact div_nonneg (by positivity) htDpos.le
  have hqpow_nonneg : 0 ≤ q^4 := pow_nonneg hqpos.le 4
  have hmain :
      ((t/0.6931471808)^4) *
        ((((3/2:ℝ)/t)^2*(0.6931471803)^2/2)/((3/2)*t)) ≤
        q^4 * ((((3/2:ℝ)/t)^2*(Real.log 2)^2/2)/Sum k) := by
    calc
      ((t/0.6931471808)^4) *
          ((((3/2:ℝ)/t)^2*(0.6931471803)^2/2)/((3/2)*t))
          ≤ q^4 * ((((3/2:ℝ)/t)^2*(0.6931471803)^2/2)/((3/2)*t)) :=
        mul_le_mul_of_nonneg_right hrpow hA0div_nonneg
      _ ≤ q^4 * ((((3/2:ℝ)/t)^2*(Real.log 2)^2/2)/((3/2)*t)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hAlower htDpos.le) hqpow_nonneg
      _ ≤ q^4 * ((((3/2:ℝ)/t)^2*(Real.log 2)^2/2)/Sum k) :=
        mul_le_mul_of_nonneg_left hdiv hqpow_nonneg
  have hnum :
      ((t/0.6931471808)^4) *
        ((((3/2:ℝ)/t)^2*(0.6931471803)^2/2)/((3/2)*t)) =
        (3*(0.6931471803:ℝ)^2/(4*(0.6931471808)^4))*t := by
    field_simp [htpos.ne']
    ring
  rw [hnum] at hmain
  have hC : (3/2:ℝ) ≤ 3*(0.6931471803:ℝ)^2/(4*(0.6931471808)^4) := by norm_num
  have hleftC : Real.log (2*(k:ℝ)) ≤
      (3*(0.6931471803:ℝ)^2/(4*(0.6931471808)^4))*t := by
    nlinarith [hleft]
  exact hleftC.trans hmain

open Filter in

theorem h2_pair_shift_sum_bound (xs : List ℕ) (k : ℕ) (w : List (ℕ × ℕ))
    (hxbound : ∀ x ∈ xs, x ≤ 2^k) :
    (∀ p ∈ w, p.1 < k ∧ p.2 ∈ xs) →
    (w.map fun p : ℕ × ℕ => 2^p.1*p.2).sum ≤ w.length*2^(2*k) := by
  induction w with
  | nil =>
      intro hwvalid
      simp
  | cons p w ih =>
      intro hwvalid
      have hp : p.1 < k ∧ p.2 ∈ xs := hwvalid p (by simp)
      have htailvalid : ∀ q ∈ w, q.1 < k ∧ q.2 ∈ xs := by
        intro q hq
        exact hwvalid q (by simp [hq])
      have htail := ih htailvalid
      have hpow : 2^p.1 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt hp.1)
      have hdigit : p.2 ≤ 2^k := hxbound p.2 hp.2
      have hterm : 2^p.1*p.2 ≤ 2^(2*k) := by
        calc
          2^p.1*p.2 ≤ 2^k*2^k := Nat.mul_le_mul hpow hdigit
          _ = 2^(2*k) := by
            rw [← pow_add]
            congr 1
            omega
      rw [List.map_cons,List.sum_cons,List.length_cons]
      exact (Nat.add_le_add hterm htail).trans_eq (by ring)

lemma pow_step16 (k : ℕ) (hk : 16 ≤ k) : (k+1)^4 ≤ 2*k^4 := by
  have hkR : (16:ℝ) ≤ k := by exact_mod_cast hk
  have hlin : ((k+1:ℕ):ℝ) ≤ (9/8:ℝ)*k := by
    norm_num
    nlinarith
  have hpow : ((k+1:ℕ):ℝ)^4 ≤ ((9/8:ℝ)*k)^4 := by
    exact pow_le_pow_left₀ (by positivity) hlin 4
  have hfactor : ((9/8:ℝ)^4) ≤ 2 := by norm_num
  have hreal : ((k+1:ℕ):ℝ)^4 ≤ 2*(k:ℝ)^4 := by
    calc
      ((k+1:ℕ):ℝ)^4 ≤ ((9/8:ℝ)*k)^4 := hpow
      _ = ((9/8:ℝ)^4)*(k:ℝ)^4 := by ring
      _ ≤ 2*(k:ℝ)^4 := mul_le_mul_of_nonneg_right hfactor (by positivity)
  exact_mod_cast hreal

theorem pow4_le_two_pow_pred (k : ℕ) (hk : 32 ≤ k) : k^4 ≤ 2^(k-1) := by
  induction' k, hk using Nat.le_induction with k hk ih
  · norm_num
  · have hk16 : 16 ≤ k := by omega
    calc
      (k+1)^4 ≤ 2*k^4 := pow_step16 k hk16
      _ ≤ 2*2^(k-1) := Nat.mul_le_mul_left 2 ih
      _ = 2^((k-1)+1) := by
        rw [pow_succ]
        ring
      _ = 2^((k+1)-1) := by
        congr 1
        omega

theorem h2_height_bound_large (k : ℕ) (hk : 31 ≤ k) :
    (Nat.log 2 k+1)^4*2^(2*k) ≤ 2^(3*k) := by
  have hq : Nat.log 2 k+1 ≤ k+1 := Nat.succ_le_succ (Nat.log_le_self 2 k)
  have hpow : (Nat.log 2 k+1)^4 ≤ (k+1)^4 := Nat.pow_le_pow_left hq 4
  have hk32 : 32 ≤ k+1 := by omega
  have hpred := pow4_le_two_pow_pred (k+1) hk32
  have hpred' : (k+1)^4 ≤ 2^k := by
    simpa using hpred
  have hqpow : (Nat.log 2 k+1)^4 ≤ 2^k := hpow.trans hpred'
  calc
    (Nat.log 2 k+1)^4*2^(2*k) ≤ 2^k*2^(2*k) := Nat.mul_le_mul_right _ hqpow
    _ = 2^(3*k) := by
      rw [← pow_add]
      congr 1
      omega

def finToZModEmbedding (n : ℕ) [NeZero n] : Fin n ↪ ZMod n where
  toFun x := (x.val : ZMod n)
  inj' := by
    intro x y h
    rw [ZMod.natCast_eq_natCast_iff'] at h
    apply Fin.ext
    rwa [Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] at h

theorem h2_construct_large (k : ℕ) (hk : 31 ≤ k) (xs : List ℕ)
    (hxs : 0 < xs.length)
    (hrep : ∀ x ∈ xs, x ≤ 2 ^ k ∧ ∃ S : List ℕ,
      (∀ d ∈ S, d ∣ (32 * k).factorial) ∧
      S.length ≤ Nat.log 2 k + 1 ∧ S.sum = x)
    (hcap : ∀ L : ℕ, 1 ≤ L → L ≤ k → ∀ z : ZMod (2 ^ L),
      (((xs.filter fun x => (x : ZMod (2 ^ L)) = z).length : ℝ) / (xs.length : ℝ)) ≤
        (2 : ℝ) ^ (-(3 / 2 : ℝ) * (L : ℝ) / Real.log (k : ℝ))) :
    ∃ B : Finset (ZMod (2 ^ k)),
      2 ^ k < 2 * B.card ∧ ∀ y ∈ B, ∃ w : List (ℕ × ℕ),
        w.length ≤ (Nat.log 2 k + 1) ^ 4 ∧
        (∀ p ∈ w, p.1 < k ∧ p.2 ∈ xs) ∧
        (w.map fun p => 2 ^ p.1 * p.2).sum ≤ 2 ^ (3 * k) ∧
        (((w.map fun p => 2 ^ p.1 * p.2).sum : ℕ) : ZMod (2 ^ k)) = y := by
  have hk8 : 8 ≤ k := by omega
  have hkpos : 0 < k := by omega
  have : NeZero (2^k) := ⟨by positivity⟩
  let r : ℕ := (Nat.log 2 k+1)^4
  let g : ℝ := (3/2:ℝ)/Real.log (k:ℝ)
  have hklog : 0 < Real.log (k:ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < k by omega)
  have hcapnat : ∀ L : ℕ, 1 ≤ L → L ≤ k → ∀ z : ZMod (2 ^ L),
      (((xs.filter fun n : ℕ => ((n : ZMod (2 ^ L)) = z)).length : ℝ) / (xs.length : ℝ)) ≤
        (2 : ℝ) ^ (-(3 / 2 : ℝ) * (L : ℝ) / Real.log (k : ℝ)) := by
    intro L hL hLk z
    rw [← zmod_filter_length_eq xs L z]
    exact hcap L hL hLk z
  have hprefix : ∀ L : ℕ, 0 < L → L ≤ k →
      g*(L:ℝ)*Real.log 2 ≤ Entropy (h2DigitProjection xs k) Fin.val L := by
    intro L hL hLk
    exact h2Digit_entropy_prefix xs hxs k hklog hcapnat L hL hLk
  have hp := h2DigitProjection_probability xs hxs k
  have hg : 0 ≤ g := by
    exact le_of_lt (div_pos (by norm_num) hklog)
  have hrcopy0 := h2_copy_condition_large k hk8
  have hcastpow : ((((Nat.log 2 k+1)^4 : ℕ) : ℝ)) = (Nat.log 2 k+1:ℝ)^4 := by norm_num
  have hrcopy : Real.log (2*(k:ℝ)) ≤ (r:ℝ)*(g^2*(Real.log 2)^2/2)/Sum k := by
    rw [mul_div_assoc]
    simpa [r,g,hcastpow] using hrcopy0
  have hdense := Law_support_large k r hkpos (h2DigitProjection xs k) hp.1 hp.2 g hg hprefix hrcopy
  let Bfin : Finset (Fin (2^k)) := finiteSupport (rcp (Law k (h2DigitProjection xs k)) r)
  let emb : Fin (2^k) ↪ ZMod (2^k) := finToZModEmbedding (2^k)
  refine ⟨Bfin.map emb, ?_, ?_⟩
  · simpa [Bfin] using hdense
  · intro y hy
    rw [Finset.mem_map] at hy
    obtain ⟨x,hxB,rfl⟩ := hy
    have hxne : rcp (Law k (h2DigitProjection xs k)) r x ≠ 0 := by
      have hxmem : x ∈ finiteSupport (rcp (Law k (h2DigitProjection xs k)) r) := by
        simpa [Bfin] using hxB
      exact (Finset.mem_filter.mp hxmem).2
    obtain ⟨w,hwlen,hwvalid,hwcong⟩ := Pow_harmonicDigit_repr xs k r x hxne
    refine ⟨w, ?_, hwvalid, ?_, ?_⟩
    · rw [hwlen]
    · have hxbound : ∀ x ∈ xs, x ≤ 2^k := by
        intro x hx
        exact (hrep x hx).1
      have hsum := h2_pair_shift_sum_bound xs k w hxbound hwvalid
      rw [hwlen] at hsum
      exact hsum.trans (by simpa [r] using h2_height_bound_large k hk)
    · have hz := (zmod_eq_dyadicIndex_iff k ((w.map fun p => 2 ^ p.1 * p.2).sum) x).mpr hwcong
      change (((w.map fun p => 2 ^ p.1 * p.2).sum : ℕ) : ZMod (2 ^ k)) = (x.val : ZMod (2 ^ k))
      exact hz

open Filter in
theorem _h2_kernel :
    ∀ᶠ k : ℕ in atTop, ∀ xs : List ℕ,
    0 < xs.length →
    (∀ x ∈ xs, x ≤ 2 ^ k ∧ ∃ S : List ℕ,
      (∀ d ∈ S, d ∣ (32 * k).factorial) ∧
      S.length ≤ Nat.log 2 k + 1 ∧ S.sum = x) →
    (∀ L : ℕ, 1 ≤ L → L ≤ k → ∀ z : ZMod (2 ^ L),
      (((xs.filter fun x => (x : ZMod (2 ^ L)) = z).length : ℝ) / (xs.length : ℝ)) ≤
        (2 : ℝ) ^ (-(3 / 2 : ℝ) * (L : ℝ) / Real.log (k : ℝ))) →
    ∃ B : Finset (ZMod (2 ^ k)),
      2 ^ k < 2 * B.card ∧ ∀ y ∈ B, ∃ w : List (ℕ × ℕ),
        w.length ≤ (Nat.log 2 k + 1) ^ 4 ∧
        (∀ p ∈ w, p.1 < k ∧ p.2 ∈ xs) ∧
        (w.map fun p => 2 ^ p.1 * p.2).sum ≤ 2 ^ (3 * k) ∧
        (((w.map fun p => 2 ^ p.1 * p.2).sum : ℕ) : ZMod (2 ^ k)) = y := by
  filter_upwards [eventually_ge_atTop 31] with k hk
  intro xs hxs hrep hcap
  exact h2_construct_large k hk xs hxs hrep hcap

-- END integrated H2 harmonic adapter

-- BEGIN factorial shift arithmetic
theorem list_sum_map_mul_left (c : ℕ) : ∀ U : List ℕ,
    (U.map fun d => c * d).sum = c * U.sum := by
  intro U
  induction U with
  | nil => simp
  | cons d U ih =>
      simp [ih, Nat.mul_add]

theorem exists_shift_expansion {k : ℕ} {xs : List ℕ}
    (hrep : ∀ x ∈ xs, x ≤ 2 ^ k ∧ ∃ S : List ℕ,
      (∀ d ∈ S, d ∣ (32 * k).factorial) ∧
      S.length ≤ Nat.log 2 k + 1 ∧ S.sum = x) :
    ∀ w : List (ℕ × ℕ), (∀ p ∈ w, p.1 < k ∧ p.2 ∈ xs) →
      ∃ T : List ℕ,
        (∀ d ∈ T, d ∣ (36 * k).factorial) ∧
        T.length ≤ w.length * (Nat.log 2 k + 1) ∧
        T.sum = (w.map fun p => 2 ^ p.1 * p.2).sum := by
  intro w
  induction w with
  | nil =>
      intro _
      exact ⟨[], by simp, by simp, by simp⟩
  | cons p w ih =>
      intro hw
      have hp : p.1 < k ∧ p.2 ∈ xs := hw p (by simp)
      have htail : ∀ q ∈ w, q.1 < k ∧ q.2 ∈ xs := by
        intro q hq
        exact hw q (by simp [hq])
      obtain ⟨T, hTdiv, hTlen, hTsum⟩ := ih htail
      obtain ⟨hxbound, U, hUdiv, hUlen, hUsum⟩ := hrep p.2 hp.2
      refine ⟨(U.map fun d => 2 ^ p.1 * d) ++ T, ?_, ?_, ?_⟩
      · intro d hd
        rw [List.mem_append] at hd
        rcases hd with hdV | hdT
        · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hdV
          have hd0div : d₀ ∣ (32 * k).factorial := hUdiv d₀ hd₀
          have hshift : 2 ^ p.1 * d₀ ∣ (32 * k + 2 * k).factorial :=
            shifted_divisor_dvd_factorial hd0div (Nat.le_of_lt hp.1)
          have hhost : (32 * k + 2 * k).factorial ∣ (36 * k).factorial :=
            Nat.factorial_dvd_factorial (by omega)
          exact hshift.trans hhost
        · exact hTdiv d hdT
      · rw [List.length_append, List.length_map]
        calc
          U.length + T.length ≤
              (Nat.log 2 k + 1) + w.length * (Nat.log 2 k + 1) :=
            Nat.add_le_add hUlen hTlen
          _ = (w.length + 1) * (Nat.log 2 k + 1) := by ring
          _ = (p :: w).length * (Nat.log 2 k + 1) := by simp
      · rw [List.sum_append, list_sum_map_mul_left, hUsum, hTsum]
        simp

-- END factorial shift arithmetic

theorem _h1_kernel_unwrapped :
    ∀ᶠ k : ℕ in atTop, ∃ B : Finset (ZMod (2 ^ k)),
      2 ^ k < 2 * B.card ∧ ∀ y ∈ B, ∃ S : List ℕ,
        (∀ d ∈ S, d ∣ (36 * k).factorial) ∧ S.length ≤ (Nat.log 2 k + 1) ^ 5 ∧
        S.sum ≤ 2 ^ (3 * k) ∧ (S.sum : ZMod (2 ^ k)) = y := by
  filter_upwards [_optimized_digit_law, _h2_kernel] with k hlawk hmixk
  obtain ⟨xs, hxne, hrep, hcap⟩ := hlawk
  obtain ⟨B, hdense, hwitness⟩ := hmixk xs hxne hrep hcap
  refine ⟨B, hdense, ?_⟩
  intro y hy
  obtain ⟨w, hwlen, hwvalid, hwheight, hwcong⟩ := hwitness y hy
  obtain ⟨T, hTdiv, hTlen, hTsum⟩ := exists_shift_expansion hrep w hwvalid
  refine ⟨T, hTdiv, ?_, ?_, ?_⟩
  · calc
      T.length ≤ w.length * (Nat.log 2 k + 1) := hTlen
      _ ≤ (Nat.log 2 k + 1) ^ 4 * (Nat.log 2 k + 1) :=
        Nat.mul_le_mul_right _ hwlen
      _ = (Nat.log 2 k + 1) ^ 5 := by ring
  · rw [hTsum]
    exact hwheight
  · rw [hTsum]
    exact hwcong

end
end Erdos18c
-- END optimized H1 digit-supply adapter scaffold

theorem OMA.solution : OMA.R_Erdos18_erdos_18a_R1.H1 :=
  Erdos18c._h1_kernel_unwrapped
