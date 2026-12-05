import OMAStatements.S_oeis_a177775
import Mathlib

/-!
 A177775: a(n) is odd iff n is a power of 2

Source of the Lean proof: the-omega-institute/trureturing (https://github.com/the-omega-institute/trureturing),
commit 2f6852af52bff80c0ef75470fe248a9cc2b8e2b6, files:
  D5/S1/Recurrence/Invariants/CompositionalIterateCongruence.lean
  D5/S1/Recurrence/Parity/DiagonalIterateEven.lean
  D5/S1/Recurrence/Invariants/CubicFifteenSubstitutionParity.lean
  D5/S1/Recurrence/Parity/DiagonalOrdinaryParity.lean
Copyright the trureturing contributors (the-omega-institute).
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Used and adapted under that licence. Changes: the modules are flattened into one file, their
imports, module headers and axiom printouts are removed, and a final bridge to the statement's
definitions is added.
-/

-- Compatibility shims for the pinned Lean toolchain (these lemmas are in newer Lean cores).
noncomputable section
/- Escape audit unfinished for published suppliers: https://github.com/the-omega-institute/trureturing/issues/19089. -/

/-
agree_subst: proof_shape: bind-only; consumer: HannaBilateralReversionParity.regular_subst
Escape audit unfinished: https://github.com/the-omega-institute/trureturing/issues/19114
-/

open PowerSeries
namespace D5.S1.Recurrence.Invariants.CompositionalIterateCongruence
variable {R : Type*} [CommRing R]

def Agree (degree : ℕ) (left right : PowerSeries R) : Prop :=
  ∀ index < degree, coeff index left = coeff index right

private theorem agree_iff (degree : ℕ) (left right : PowerSeries R) :
    Agree degree left right ↔ (X : PowerSeries R) ^ degree ∣ left - right := by
  simp [Agree, X_pow_dvd_iff, map_sub, sub_eq_zero]

private theorem agree_pow {degree : ℕ} {left right : PowerSeries R}
    (hyp : Agree degree left right) (exponent : ℕ) :
    Agree degree (left ^ exponent) (right ^ exponent) := by
  exact (agree_iff _ _ _).mpr ((agree_iff _ _ _).mp hyp |>.trans
    (sub_dvd_pow_sub_pow left right exponent))

private theorem coeff_pow_zero {series : PowerSeries R} (hz : constantCoeff series = 0)
    {index exponent : ℕ} (hi : index < exponent) : coeff index (series ^ exponent) = 0 :=
  X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hz) exponent) index hi

theorem agree_subst {degree : ℕ} {left right inner other : PowerSeries R}
    (hz : constantCoeff inner = 0) (hw : constantCoeff other = 0)
    (outer_agree : Agree degree left right) (inner_agree : Agree degree inner other) :
    Agree degree (left.subst inner) (right.subst other) := by
  intro index hi
  rw [coeff_subst' (.of_constantCoeff_zero hz), coeff_subst' (.of_constantCoeff_zero hw)]
  apply finsum_congr
  intro exponent
  by_cases he : exponent < degree
  · rw [outer_agree exponent he, agree_pow inner_agree exponent index hi]
  · rw [coeff_pow_zero hz (by omega : index < exponent),
      coeff_pow_zero hw (by omega : index < exponent), smul_zero, smul_zero]

noncomputable def iterate (series : PowerSeries R) : ℕ → PowerSeries R
  | 0 => X
  | count + 1 => (iterate series count).subst series

private theorem iterate_zero (series : PowerSeries R) (hz : constantCoeff series = 0)
    (count : ℕ) : constantCoeff (iterate series count) = 0 := by
  induction count with
  | zero => simp [iterate]
  | succ count ih => exact constantCoeff_subst_eq_zero hz _ ih

private theorem iterate_agree {degree : ℕ} {left right : PowerSeries R}
    (hl : constantCoeff left = 0) (hr : constantCoeff right = 0)
    (hyp : Agree degree left right) (count : ℕ) :
    Agree degree (iterate left count) (iterate right count) := by
  induction count with
  | zero => intro index hi; rfl
  | succ count ih => exact agree_subst hl hr ih hyp

noncomputable def step (series : PowerSeries R) : PowerSeries R :=
  X + iterate series 5 * iterate series 6

private theorem step_zero {series : PowerSeries R} (hz : constantCoeff series = 0) :
    constantCoeff (step series) = 0 := by
  simp [step, iterate_zero series hz]

private theorem step_agree {degree : ℕ} {left right : PowerSeries R}
    (hl : constantCoeff left = 0) (hr : constantCoeff right = 0)
    (hyp : Agree degree left right) : Agree (degree + 1) (step left) (step right) := by
  have h5 := (agree_iff _ _ _).mp (iterate_agree hl hr hyp 5)
  have h6 := (agree_iff _ _ _).mp (iterate_agree hl hr hyp 6)
  have z5 := X_dvd_iff.mpr (iterate_zero right hr 5)
  have z6 := X_dvd_iff.mpr (iterate_zero left hl 6)
  apply (agree_iff _ _ _).mpr
  have first := mul_dvd_mul h5 z6
  have second := mul_dvd_mul z5 h6
  rw [← pow_succ] at first
  rw [mul_comm X, ← pow_succ] at second
  convert dvd_add first second using 1
  simp [step]
  ring

noncomputable def approximation : ℕ → PowerSeries R
  | 0 => 0
  | depth + 1 => step (approximation depth)

private theorem approximation_zero (depth : ℕ) :
    constantCoeff (approximation (R := R) depth) = 0 := by
  induction depth with
  | zero => simp [approximation]
  | succ depth ih => exact step_zero ih

private theorem approximation_stable {depth stage : ℕ} (hle : depth ≤ stage) :
    Agree depth (approximation (R := R) depth) (approximation stage) := by
  induction depth generalizing stage with
  | zero => intro index hi; omega
  | succ depth ih =>
    cases stage with
    | zero => omega
    | succ stage =>
      exact step_agree (approximation_zero depth) (approximation_zero stage)
        (ih (by omega))

noncomputable def a (index : ℕ) : ℤ :=
  coeff index (approximation (R := ℤ) (index + 1))

noncomputable def generatingSeries : PowerSeries ℤ := mk a

private theorem generating_agree (depth : ℕ) :
    Agree depth generatingSeries (approximation depth) := by
  intro index hi
  simpa only [generatingSeries, coeff_mk, a] using
    approximation_stable (R := ℤ) (by omega : index + 1 ≤ depth) index (by omega)

theorem generating_equation : constantCoeff generatingSeries = 0 ∧
    generatingSeries = X + iterate generatingSeries 5 * iterate generatingSeries 6 := by
  have hz : constantCoeff generatingSeries = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    rw [generating_agree 1 0 (by omega), coeff_zero_eq_constantCoeff]
    exact approximation_zero 1
  refine ⟨hz, ?_⟩
  ext index
  have hg := generating_agree (index + 2) index (by omega)
  have hs := step_agree hz (approximation_zero (index + 1))
    (generating_agree (index + 1)) index (by omega)
  exact hg.trans hs.symm

private theorem map_iterate {S : Type*} [CommRing S] (hom : R →+* S)
    (series : PowerSeries R) (hz : constantCoeff series = 0) (count : ℕ) :
    (iterate series count).map hom = iterate (series.map hom) count := by
  induction count with
  | zero => simp [iterate]
  | succ count ih =>
    change (iterate series count |>.subst series).map hom =
      (iterate (series.map hom) count).subst (series.map hom)
    rw [show (iterate series count |>.subst series).map hom =
      ((iterate series count).map hom).subst (series.map hom) from
      map_subst (.of_constantCoeff_zero hz) _, ih]

end D5.S1.Recurrence.Invariants.CompositionalIterateCongruence

end

noncomputable section
open PowerSeries
open D5.S1.Recurrence.Invariants.CompositionalIterateCongruence (iterate)

namespace D5.S1.Recurrence.Parity.DiagonalIterateEven
variable {R : Type*} [CommRing R]

-- The coefficient perturbation argument follows the private helpers in
-- IterateProductNineModThree; that module exposes no public perturbation API.
private def Agree (n : ℕ) (f g : PowerSeries R) : Prop :=
  ∀ k < n, coeff k f = coeff k g

private theorem agree_iff (n : ℕ) (f g : PowerSeries R) :
    Agree n f g ↔ (X : PowerSeries R) ^ n ∣ f - g := by
  simp [Agree, X_pow_dvd_iff, map_sub, sub_eq_zero]

private theorem agree_pow {n : ℕ} {f g : PowerSeries R}
    (h : Agree n f g) (k : ℕ) : Agree n (f ^ k) (g ^ k) :=
  (agree_iff _ _ _).mpr ((agree_iff _ _ _).mp h |>.trans
    (sub_dvd_pow_sub_pow f g k))

private theorem pow_low {f : PowerSeries R} (hf : constantCoeff f = 0)
    {n k : ℕ} (h : n < k) : coeff n (f ^ k) = 0 :=
  X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) k) n h

private theorem agree_mul {n : ℕ} {f g u v : PowerSeries R}
    (hf : constantCoeff f = 0) (hv : constantCoeff v = 0)
    (hfg : Agree n f g) (huv : Agree n u v) :
    Agree (n + 1) (f * u) (g * v) := by
  apply (agree_iff _ _ _).mpr
  have h1 := mul_dvd_mul (X_dvd_iff.mpr hf) ((agree_iff _ _ _).mp huv)
  have h2 := mul_dvd_mul ((agree_iff _ _ _).mp hfg) (X_dvd_iff.mpr hv)
  rw [mul_comm X, ← pow_succ] at h1
  rw [← pow_succ] at h2
  convert dvd_add h1 h2 using 1
  ring

private theorem agree_subst {n : ℕ} {f g u v : PowerSeries R}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (hfg : Agree n f g) (huv : Agree n u v) :
    Agree n (f.subst u) (g.subst v) := by
  intro k hk
  rw [coeff_subst' (.of_constantCoeff_zero hu), coeff_subst' (.of_constantCoeff_zero hv)]
  apply finsum_congr
  intro e
  by_cases he : e < n
  · rw [hfg e he, agree_pow huv e k hk]
  · rw [pow_low hu (by omega : k < e), pow_low hv (by omega : k < e),
      smul_zero, smul_zero]

private theorem subst_coeff (f u : PowerSeries R) (hu : constantCoeff u = 0) (n : ℕ) :
    coeff n (f.subst u) = ∑ k ∈ Finset.range (n + 1), coeff k f * coeff n (u ^ k) := by
  rw [coeff_subst' (.of_constantCoeff_zero hu)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply Finset.mem_range.mpr
  by_contra h
  exact hk (by dsimp; rw [pow_low hu (by omega), mul_zero])

private theorem leading_pow {u : PowerSeries R} (hu : constantCoeff u = 0)
    (hu1 : coeff 1 u = 1) (n : ℕ) : coeff n (u ^ n) = 1 := by
  obtain ⟨v, rfl⟩ := X_dvd_iff.mpr hu
  have hv : constantCoeff v = 1 := by simpa using hu1
  simp [mul_pow, coeff_X_pow_mul', hv]

private theorem pow_top {n : ℕ} {u v : PowerSeries R}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (h : Agree n u v) (k : ℕ) : coeff n (u ^ (k + 2)) = coeff n (v ^ (k + 2)) := by
  have hh := agree_mul hu (show constantCoeff (v ^ (k + 1)) = 0 by simp [hv])
    h (agree_pow h (k + 1)) n (by omega)
  simpa only [← pow_succ'] using hh

private theorem subst_outer_top {n : ℕ} {f g u : PowerSeries R}
    (hu : constantCoeff u = 0) (hu1 : coeff 1 u = 1) (h : Agree n f g) :
    coeff n (f.subst u) - coeff n (g.subst u) = coeff n f - coeff n g := by
  rw [subst_coeff f u hu, subst_coeff g u hu, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single n]
  · rw [leading_pow hu hu1, mul_one, mul_one]
  · intro k hk hkn
    have hk' : k < n := by have := Finset.mem_range.mp hk; omega
    rw [h k hk', sub_self]
  · simp

private theorem subst_inner_top {n : ℕ} {u v : PowerSeries R} (f : PowerSeries R)
    (hn : 1 < n) (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (h : Agree n u v) :
    coeff n (f.subst u) - coeff n (f.subst v) =
      coeff 1 f * (coeff n u - coeff n v) := by
  rw [subst_coeff f u hu, subst_coeff f v hv, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single 1]
  · simp only [pow_one, mul_sub]
  · intro k hk hk1
    rcases k with _ | _ | k
    · simp
    · exact (hk1 rfl).elim
    · rw [pow_top hu hv h k, sub_self]
  · simp [show 1 < n + 1 by omega]

private theorem subst_top {n : ℕ} {f g u v : PowerSeries R}
    (hn : 1 < n) (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (hu1 : coeff 1 u = 1) (hg1 : coeff 1 g = 1)
    (hfg : Agree n f g) (huv : Agree n u v) :
    coeff n (f.subst u) - coeff n (g.subst v) =
      (coeff n f - coeff n g) + (coeff n u - coeff n v) := by
  have h1 := subst_outer_top hu hu1 hfg
  have h2 := subst_inner_top g hn hu hv huv
  rw [hg1, one_mul] at h2
  linear_combination h1 + h2

private theorem iterate_normal {f : PowerSeries R} (hf : constantCoeff f = 0)
    (hf1 : coeff 1 f = 1) (j : ℕ) :
    constantCoeff (iterate f j) = 0 ∧ coeff 1 (iterate f j) = 1 := by
  induction j with
  | zero => simp [iterate]
  | succ j ih =>
    refine ⟨constantCoeff_subst_eq_zero hf _ ih.1, ?_⟩
    rw [iterate, subst_coeff _ _ hf]
    simp [Finset.sum_range_succ, hf1, ih.2]

private theorem iterate_agree {n : ℕ} {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (h : Agree n f g) (j : ℕ) : Agree n (iterate f j) (iterate g j) := by
  induction j with
  | zero => intro k hk; rfl
  | succ j ih => exact agree_subst hf hg ih h

private theorem iterate_top {n : ℕ} {f g : PowerSeries R}
    (hn : 1 < n) (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1)
    (h : Agree n f g) (j : ℕ) :
    coeff n (iterate f j) - coeff n (iterate g j) =
      (j : R) * (coeff n f - coeff n g) := by
  induction j with
  | zero => simp [iterate]
  | succ j ih =>
    rw [iterate, iterate, subst_top hn hf hg hf1 (iterate_normal hg hg1 j).2
      (iterate_agree hf hg h j) h, ih]
    push_cast
    ring

private noncomputable def residual (f : PowerSeries R) (n : ℕ) : R :=
  coeff n (iterate f n) - coeff n (iterate f (n - 1))

private theorem residual_top {n : ℕ} {f g : PowerSeries R}
    (hn : 1 < n) (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1) (h : Agree n f g) :
    residual f n - residual g n = coeff n f - coeff n g := by
  have hnext := iterate_top hn hf hg hf1 hg1 h n
  have hprev := iterate_top hn hf hg hf1 hg1 h (n - 1)
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hprev
  dsimp only [residual]
  linear_combination hnext - hprev

private theorem diagonal_unique {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1)
    (hf2 : coeff 2 f = 1) (hg2 : coeff 2 g = 1)
    (hfe : ∀ n, 2 < n → residual f n = 0)
    (hge : ∀ n, 2 < n → residual g n = 0) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst n; simp only [coeff_zero_eq_constantCoeff, hf, hg]
    by_cases hn1 : n = 1
    · subst n; exact hf1.trans hg1.symm
    by_cases hn2 : n = 2
    · subst n; exact hf2.trans hg2.symm
    have ht := residual_top (by omega : 1 < n) hf hg hf1 hg1 ih
    rw [hfe n (by omega), hge n (by omega), sub_self] at ht
    exact sub_eq_zero.mp ht.symm

private noncomputable def extend (n : ℕ) (f : PowerSeries R) : PowerSeries R :=
  f - C (residual f n) * X ^ n

private theorem extend_agree (n : ℕ) (f : PowerSeries R) : Agree n (extend n f) f := by
  intro k hk
  simp only [extend, map_sub, coeff_C_mul_X_pow, if_neg (show k ≠ n by omega), sub_zero]

private theorem residual_agree {d : ℕ} {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) (h : Agree d f g)
    (n : ℕ) (hn : n < d) : residual f n = residual g n := by
  rw [residual, residual, iterate_agree hf hg h n n hn,
    iterate_agree hf hg h (n - 1) n hn]

private theorem extend_normal {n : ℕ} {f : PowerSeries R} (hn : 2 < n)
    (hf : constantCoeff f = 0) (hf1 : coeff 1 f = 1) (hf2 : coeff 2 f = 1) :
    constantCoeff (extend n f) = 0 ∧ coeff 1 (extend n f) = 1 ∧
      coeff 2 (extend n f) = 1 := by
  refine ⟨?_, (extend_agree n f 1 (by omega)).trans hf1,
    (extend_agree n f 2 hn).trans hf2⟩
  simpa only [coeff_zero_eq_constantCoeff, hf] using extend_agree n f 0 (by omega)

private theorem extend_correct {n : ℕ} {f : PowerSeries R} (hn : 2 < n)
    (hf : constantCoeff f = 0) (hf1 : coeff 1 f = 1) (hf2 : coeff 2 f = 1) :
    residual (extend n f) n = 0 := by
  have hz := extend_normal hn hf hf1 hf2
  have ht := residual_top (by omega : 1 < n) hz.1 hf hz.2.1 hf1 (extend_agree n f)
  simp only [extend, map_sub, coeff_C_mul_X_pow, ↓reduceIte] at ht
  dsimp only [extend]
  linear_combination ht

private noncomputable def approximation : ℕ → PowerSeries R
  | 0 => X + X ^ 2
  | j + 1 => extend (j + 3) (approximation j)

private theorem approximation_normal (j : ℕ) :
    constantCoeff (approximation (R := R) j) = 0 ∧
    coeff 1 (approximation (R := R) j) = 1 ∧ coeff 2 (approximation (R := R) j) = 1 := by
  induction j with
  | zero => simp [approximation, coeff_X, coeff_X_pow]
  | succ j ih => exact extend_normal (by omega) ih.1 ih.2.1 ih.2.2

private theorem approximation_correct (j n : ℕ) (hn : 2 < n) (hj : n < j + 3) :
    residual (approximation (R := R) j) n = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hnj : n < j + 3
    · exact (residual_agree (approximation_normal (j + 1)).1
        (approximation_normal j).1 (extend_agree (j + 3) (approximation j)) n hnj).trans
        (ih hnj)
    · have he : n = j + 3 := by omega
      subst n
      exact extend_correct (by omega) (approximation_normal j).1
        (approximation_normal j).2.1 (approximation_normal j).2.2

private theorem approximation_stable {j k : ℕ} (hjk : j ≤ k) :
    Agree (j + 3) (approximation (R := R) k) (approximation j) := by
  induction k, hjk using Nat.le_induction with
  | base => intro i hi; rfl
  | succ k hk ih =>
    intro i hi
    exact (extend_agree (k + 3) (approximation k) i (by omega)).trans (ih i hi)

private noncomputable def limitSeries : PowerSeries R :=
  mk fun n => coeff n (approximation n)

private theorem limit_agree (j : ℕ) : Agree (j + 3) (limitSeries (R := R)) (approximation j) := by
  intro n hn
  simp only [limitSeries, coeff_mk]
  by_cases hnj : n ≤ j
  · exact (approximation_stable hnj n (by omega)).symm
  · exact approximation_stable (by omega : j ≤ n) n hn

private theorem limit_spec : constantCoeff (limitSeries (R := R)) = 0 ∧
    coeff 1 (limitSeries (R := R)) = 1 ∧ coeff 2 (limitSeries (R := R)) = 1 ∧
    ∀ n, 2 < n → residual (limitSeries (R := R)) n = 0 := by
  have hz : constantCoeff (limitSeries (R := R)) = 0 := by
    simpa only [coeff_zero_eq_constantCoeff, (approximation_normal 0).1] using
      limit_agree (R := R) 0 0 (by omega)
  refine ⟨hz, (limit_agree 0 1 (by omega)).trans (approximation_normal 0).2.1,
    (limit_agree 0 2 (by omega)).trans (approximation_normal 0).2.2, ?_⟩
  intro n hn
  exact (residual_agree hz (approximation_normal n).1 (limit_agree n) n (by omega)).trans
    (approximation_correct n n hn (by omega))

noncomputable def generatingSeries : PowerSeries ℤ := limitSeries

noncomputable def a (n : ℕ) : ℤ := coeff n (iterate generatingSeries n)

theorem generating_equation : constantCoeff generatingSeries = 0 ∧
    coeff 1 generatingSeries = 1 ∧ coeff 2 generatingSeries = 1 ∧
    ∀ n, 2 < n → coeff n (iterate generatingSeries n) =
      coeff n (iterate generatingSeries (n - 1)) := by
  exact ⟨limit_spec.1, limit_spec.2.1, limit_spec.2.2.1,
    fun n hn => sub_eq_zero.mp (limit_spec.2.2.2 n hn)⟩

theorem generating_unique (f : PowerSeries ℤ)
    (hf : constantCoeff f = 0) (hf1 : coeff 1 f = 1) (hf2 : coeff 2 f = 1)
    (he : ∀ n, 2 < n → coeff n (iterate f n) = coeff n (iterate f (n - 1))) :
    f = generatingSeries :=
  diagonal_unique hf limit_spec.1 hf1 limit_spec.2.1 hf2 limit_spec.2.2.1
    (fun n hn => sub_eq_zero.mpr (he n hn)) limit_spec.2.2.2

-- The brief's initial value 4 is inconsistent with g₁=g₂=1; the value is 2.
private noncomputable def quadratic : PowerSeries (ZMod 2) := X + X ^ 2

private instance : CharP (PowerSeries (ZMod 2)) 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by
    simpa only [map_ofNat, map_zero] using
      congrArg (C (R := ZMod 2)) (show (2 : ZMod 2) = 0 by decide))

private theorem quadratic_unit : IsUnit (coeff 1 quadratic) := by
  simp [quadratic, coeff_X_pow]

noncomputable def H : PowerSeries (ZMod 2) :=
  quadratic.substInvOfIsUnit quadratic_unit

theorem H_zero : constantCoeff H = 0 := constantCoeff_substInvOfIsUnit _ _

theorem H_quadratic : H + H ^ 2 = X := by
  have he := subst_substInvOfIsUnit_right quadratic (by simp [quadratic]) quadratic_unit
  change quadratic.subst H = X at he
  simpa only [quadratic, subst_add (.of_constantCoeff_zero H_zero),
    subst_pow (.of_constantCoeff_zero H_zero), subst_X (.of_constantCoeff_zero H_zero)] using he

private theorem H_one : coeff 1 H = 1 := by
  have hc := congrArg (coeff 1) H_quadratic
  simpa only [map_add, pow_low H_zero (by omega : 1 < 2), add_zero, coeff_one_X] using hc

private theorem H_two : coeff 2 H = 1 := by
  have hc := congrArg (coeff 2) H_quadratic
  simp only [map_add, leading_pow H_zero H_one, coeff_X, show (2 : ℕ) ≠ 1 by omega,
    if_false] at hc
  have hz : (2 : ZMod 2) = 0 := by decide
  linear_combination hc - hz

private theorem iterate_add {f : PowerSeries R}
    (hf : constantCoeff f = 0) (hf1 : coeff 1 f = 1) (j k : ℕ) :
    iterate f (j + k) = (iterate f j).subst (iterate f k) := by
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
    change (iterate f (j + k)).subst f = (iterate f j).subst ((iterate f k).subst f)
    rw [ih]
    exact subst_comp_subst_apply (.of_constantCoeff_zero (iterate_normal hf hf1 k).1)
      (.of_constantCoeff_zero hf) (iterate f j)

private theorem H_recurrence (m : ℕ) :
    iterate H (m + 1) + iterate H (m + 1) ^ 2 = iterate H m := by
  induction m with
  | zero => simpa [iterate, subst_X (.of_constantCoeff_zero H_zero)] using H_quadratic
  | succ m ih =>
    change (iterate H (m + 1)).subst H + ((iterate H (m + 1)).subst H) ^ 2 =
      (iterate H m).subst H
    simpa only [subst_add (.of_constantCoeff_zero H_zero),
      subst_pow (.of_constantCoeff_zero H_zero)] using
      congrArg (subst H) ih

private theorem double_gap (u : PowerSeries (ZMod 2)) (hu : constantCoeff u = 0)
    (q : ℕ) (he : u + u ^ (2 ^ q) = X) :
    u.subst u + (u.subst u) ^ (2 ^ (q + q)) = X := by
  have hv : u.subst u + (u.subst u) ^ (2 ^ q) = u := by
    simpa only [subst_add (.of_constantCoeff_zero hu), subst_pow (.of_constantCoeff_zero hu),
      subst_X (.of_constantCoeff_zero hu)] using congrArg (subst u) he
  have hw := congrArg (fun v : PowerSeries (ZMod 2) => v ^ (2 ^ q)) hv
  rw [add_pow_char_pow _ _ 2 q, ← pow_mul, ← pow_add] at hw
  have htwo : (2 : PowerSeries (ZMod 2)) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (C (R := ZMod 2)) (show (2 : ZMod 2) = 0 by decide)
  linear_combination hv + hw + he - (u.subst u) ^ (2 ^ q) * htwo

-- Successive doubling opens a degree gap far beyond the iteration index.
private theorem H_dyadic_gap (r : ℕ) :
    iterate H (2 ^ r) + iterate H (2 ^ r) ^ (2 ^ (2 ^ r)) = X := by
  induction r with
  | zero => simpa [iterate, subst_X (.of_constantCoeff_zero H_zero)] using H_quadratic
  | succ r ih =>
    have hd := double_gap (iterate H (2 ^ r)) (iterate_normal H_zero H_one _).1 (2 ^ r) ih
    rw [← iterate_add H_zero H_one] at hd
    simpa only [pow_succ, Nat.mul_two] using hd

private theorem H_dyadic_coeff (r n : ℕ) (hn : n < 2 ^ (2 ^ r)) :
    coeff n (iterate H (2 ^ r)) = coeff n (X : PowerSeries (ZMod 2)) := by
  have hc := congrArg (coeff n) (H_dyadic_gap r)
  simpa only [map_add, pow_low (iterate_normal H_zero H_one _).1 hn, add_zero] using hc

private theorem square_subst (f : PowerSeries (ZMod 2)) : f ^ 2 = f.subst (X ^ 2) := by
  have h := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2)
    2 (by decide) (f := f)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
  exact h.symm.trans (expand_apply 2 (by decide) f)

private theorem H_support (n : ℕ) : (¬ ∃ r : ℕ, n = 2 ^ r) →
    ∀ m, coeff n (iterate H m) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn m
    by_cases hn0 : n = 0
    · subst n
      simpa only [coeff_zero_eq_constantCoeff] using (iterate_normal H_zero H_one m).1
    have hn1 : n ≠ 1 := by
      intro he
      exact hn ⟨0, by simpa using he⟩
    induction m with
    | zero => simp [iterate, coeff_X, hn1]
    | succ m ihm =>
      have hc := congrArg (coeff n) (H_recurrence m)
      rw [map_add, square_subst, coeff_subst_X_pow (by decide : 2 ≠ 0),
        Algebra.algebraMap_self, RingHom.id_apply] at hc
      by_cases hd : 2 ∣ n
      · have hh : ¬ ∃ r : ℕ, n / 2 = 2 ^ r := by
          rintro ⟨r, hr⟩
          apply hn
          refine ⟨r + 1, ?_⟩
          have he := Nat.mod_eq_zero_of_dvd hd
          rw [pow_succ]
          omega
        rw [if_pos hd, ih (n / 2) (by omega) hh (m + 1), add_zero, ihm] at hc
        exact hc
      · simpa only [if_neg hd, add_zero, ihm] using hc

private theorem H_diagonal (n : ℕ) (hn : 2 ≤ n) : coeff n (iterate H n) = 0 := by
  by_cases hp : ∃ r : ℕ, n = 2 ^ r
  · obtain ⟨r, rfl⟩ := hp
    rw [H_dyadic_coeff r _ (Nat.lt_two_pow_self : 2 ^ r < 2 ^ (2 ^ r))]
    simp only [coeff_X, if_neg (by omega : 2 ^ r ≠ 1)]
  · exact H_support n hp n

private theorem H_previous_diagonal (n : ℕ) (hn : 2 < n) :
    coeff n (iterate H (n - 1)) = 0 := by
  by_cases hp : ∃ r : ℕ, n = 2 ^ r
  · obtain ⟨r, hr⟩ := hp
    have hi : n / 2 < 2 ^ (2 ^ r) := by
      have hbound : n < 2 ^ n := Nat.lt_two_pow_self
      rw [hr] at hbound
      omega
    have hh : coeff (n / 2) (iterate H n) = 0 := by
      have hni : n / 2 ≠ 1 := by
        rcases r with _ | _ | r
        · norm_num at hr; omega
        · norm_num at hr; omega
        · have hp : 0 < 2 ^ r := pow_pos (by omega) _
          simp only [pow_succ] at hr
          omega
      have hh' := H_dyadic_coeff r (n / 2) hi
      rw [← hr] at hh'
      simpa only [coeff_X, if_neg hni] using hh'
    have hc := congrArg (coeff n) (H_recurrence (n - 1))
    rw [show n - 1 + 1 = n by omega, map_add, H_diagonal n (by omega), zero_add,
      square_subst, coeff_subst_X_pow (by decide : 2 ≠ 0),
      Algebra.algebraMap_self, RingHom.id_apply] at hc
    rw [hh] at hc
    simpa only [ite_self] using hc.symm
  · exact H_support n hp (n - 1)

private theorem H_residual (n : ℕ) (hn : 2 < n) : residual H n = 0 := by
  rw [residual, H_diagonal n (by omega), H_previous_diagonal n hn, sub_self]

private theorem map_iterate {S : Type*} [CommRing S] (hom : R →+* S)
    {f : PowerSeries R} (hf : constantCoeff f = 0) (m : ℕ) :
    (iterate f m).map hom = iterate (f.map hom) m := by
  induction m with
  | zero => simp [iterate]
  | succ m ih =>
    change ((iterate f m).subst f).map hom = (iterate (f.map hom) m).subst (f.map hom)
    rw [map_subst (.of_constantCoeff_zero hf), ih]
    rfl

theorem mod_two_identity : generatingSeries.map (Int.castRingHom (ZMod 2)) = H := by
  let hom := Int.castRingHom (ZMod 2)
  have hg := generating_equation
  have hz : constantCoeff (generatingSeries.map hom) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hg.1, map_zero]
  have h1 : coeff 1 (generatingSeries.map hom) = 1 := by simp [hg.2.1]
  have h2 : coeff 2 (generatingSeries.map hom) = 1 := by simp [hg.2.2.1]
  refine diagonal_unique hz H_zero h1 H_one h2 H_two ?_ H_residual
  intro n hn
  dsimp only [residual]
  rw [← map_iterate hom hg.1, ← map_iterate hom hg.1, coeff_map, coeff_map,
    hg.2.2.2 n hn, sub_self]

theorem hanna_conjecture (n : ℕ) (hn : 2 ≤ n) : 2 ∣ a n := by
  have hc := H_diagonal n hn
  rw [← mod_two_identity, ← map_iterate (Int.castRingHom (ZMod 2)) generating_equation.1,
    coeff_map] at hc
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc

end D5.S1.Recurrence.Parity.DiagonalIterateEven

end

noncomputable section
/- Escape audit unfinished for D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity.agree_iff, D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity.agree_pow, D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity.agree_subst_order, D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity.power_two_one: https://github.com/the-omega-institute/trureturing/issues/19794. -/
-- Escape audit unfinished for published theorems: https://github.com/the-omega-institute/trureturing/issues/19129.

/- Escape audit unfinished for these published suppliers: https://github.com/the-omega-institute/trureturing/issues/19133
proof_shape: power_two_zero: bind-only; consumer: D5.S1.Recurrence.Invariants.HannaSquareCompositionModFour.result (via its live helper chain).
-/

open PowerSeries

namespace D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity

theorem prime_power_subst (p : ℕ) [Fact p.Prime]
    (f : PowerSeries (ZMod p)) : f ^ p = f.subst (X ^ p) := by
  have h := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod p)
    p (NeZero.ne p) (f := f)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
  exact h.symm.trans (PowerSeries.expand_apply p (NeZero.ne p) f)

noncomputable def powerTwoSeries : PowerSeries (ZMod 2) := by
  classical
  exact mk fun n => if ∃ k : ℕ, n = 2 ^ k then 1 else 0

private theorem dyadic_halve (n : ℕ) (hn : n ≠ 1) :
    (∃ k : ℕ, n = 2 ^ k) ↔ 2 ∣ n ∧ ∃ k : ℕ, n / 2 = 2 ^ k := by
  constructor
  · rintro ⟨k, rfl⟩
    cases k with
    | zero => simp at hn
    | succ k =>
      rw [pow_succ]
      exact ⟨dvd_mul_left _ _, k, Nat.mul_div_cancel _ (by decide)⟩
  · rintro ⟨hd, k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [pow_succ, ← hk, Nat.div_mul_cancel hd]

theorem power_two_zero : constantCoeff powerTwoSeries = 0 := by
  have hz : ¬ ∃ k : ℕ, 0 = 2 ^ k := by
    rintro ⟨k, hk⟩
    exact pow_ne_zero k (by decide : (2 : ℕ) ≠ 0) hk.symm
  simp only [powerTwoSeries, constantCoeff_mk, if_neg hz]

theorem power_two_one : coeff 1 powerTwoSeries = 1 := by
  simp only [powerTwoSeries, coeff_mk, if_pos (show ∃ k : ℕ, 1 = 2 ^ k from ⟨0, rfl⟩)]

private theorem power_two_quadratic : powerTwoSeries = X + powerTwoSeries ^ 2 := by
  classical
  rw [prime_power_subst]
  ext n
  rw [map_add, coeff_subst_X_pow (by decide)]
  by_cases hn : n = 1
  · subst n
    simp [power_two_one]
  · simp only [powerTwoSeries, coeff_mk, coeff_X, if_neg hn, zero_add]
    rw [dyadic_halve n hn]
    by_cases hd : 2 ∣ n <;> simp [hd]

theorem quadratic_unique {u v : PowerSeries (ZMod 2)}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (h : u + u ^ 2 = v + v ^ 2) : u = v := by
  have hz : (u - v) * (1 + u + v) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hz with he | he
  · exact sub_eq_zero.mp he
  · have hc := congrArg constantCoeff he
    simp [hu, hv] at hc

theorem thue_series_equation :
    powerTwoSeries = X + powerTwoSeries ^ 2 ∧
    powerTwoSeries ^ 3 = powerTwoSeries.subst (X ^ 3 + X * powerTwoSeries ^ 3) := by
  refine ⟨power_two_quadratic, ?_⟩
  let t : PowerSeries (ZMod 2) := X ^ 3 + X * powerTwoSeries ^ 3
  have ht : constantCoeff t = 0 := by simp [t]
  have hs : HasSubst t := .of_constantCoeff_zero ht
  have hc : powerTwoSeries + powerTwoSeries ^ 2 = X := by
    have hz : (2 : PowerSeries (ZMod 2)) = 0 := by
      rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
    linear_combination power_two_quadratic + powerTwoSeries ^ 2 * hz
  have hd : powerTwoSeries ^ 3 + (powerTwoSeries ^ 3) ^ 2 = t := by
    dsimp [t]
    have hz : (2 : PowerSeries (ZMod 2)) = 0 := by
      rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
    linear_combination
      (powerTwoSeries ^ 4 + powerTwoSeries ^ 3 +
        (X + 1) * powerTwoSeries ^ 2 + X * powerTwoSeries + X ^ 2) * hc -
        (powerTwoSeries ^ 5 + powerTwoSeries ^ 4 + X * powerTwoSeries ^ 3) * hz
  have he := congrArg (subst t) hc
  rw [subst_add hs, subst_pow hs, subst_X hs] at he
  exact quadratic_unique (by simp [power_two_zero])
    (constantCoeff_subst_eq_zero ht _ power_two_zero) (hd.trans he.symm)

section Coefficients

variable {R : Type*} [CommRing R]

private def Agree (n : ℕ) (f g : PowerSeries R) : Prop :=
  ∀ k < n, coeff k f = coeff k g

theorem agree_iff (n : ℕ) (f g : PowerSeries R) :
    Agree n f g ↔ (X : PowerSeries R) ^ n ∣ f - g := by
  simp [Agree, X_pow_dvd_iff, map_sub, sub_eq_zero]

theorem agree_pow {n : ℕ} {f g : PowerSeries R}
    (h : Agree n f g) (k : ℕ) : Agree n (f ^ k) (g ^ k) :=
  (agree_iff _ _ _).mpr ((agree_iff _ _ _).mp h |>.trans
    (sub_dvd_pow_sub_pow f g k))

private theorem pow_low {u : PowerSeries R} {d e k : ℕ}
    (hu : (X : PowerSeries R) ^ d ∣ u) (hk : k < d * e) : coeff k (u ^ e) = 0 := by
  apply X_pow_dvd_iff.mp _ k hk
  simpa only [← pow_mul] using pow_dvd_pow_of_dvd hu e

private theorem agree_cube {n : ℕ} {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (h : Agree n f g) : Agree (n + 2) (f ^ 3) (g ^ 3) := by
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr hf
  obtain ⟨v, hv⟩ := X_dvd_iff.mpr hg
  obtain ⟨w, hw⟩ := (agree_iff _ _ _).mp h
  apply (agree_iff _ _ _).mpr
  refine ⟨w * (u ^ 2 + u * v + v ^ 2), ?_⟩
  calc
    f ^ 3 - g ^ 3 = (f - g) * (f ^ 2 + f * g + g ^ 2) := by ring
    _ = X ^ (n + 2) * (w * (u ^ 2 + u * v + v ^ 2)) := by
      rw [hw, hu, hv, pow_add]
      ring

private theorem cube_top {n : ℕ} {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1) (h : Agree n f g) :
    coeff (n + 2) (f ^ 3) - coeff (n + 2) (g ^ 3) =
      3 * (coeff n f - coeff n g) := by
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr hf
  obtain ⟨v, hv⟩ := X_dvd_iff.mpr hg
  have hu0 : constantCoeff u = 1 := by simpa [hu] using hf1
  have hv0 : constantCoeff v = 1 := by simpa [hv] using hg1
  obtain ⟨w, hw⟩ := (agree_iff _ _ _).mp h
  have he : f ^ 3 - g ^ 3 = X ^ (n + 2) * (w * (u ^ 2 + u * v + v ^ 2)) := by
    calc
      f ^ 3 - g ^ 3 = (f - g) * (f ^ 2 + f * g + g ^ 2) := by ring
      _ = _ := by rw [hw, hu, hv, pow_add]; ring
  have hc := congrArg (coeff (n + 2)) he
  have hd := congrArg (coeff n) hw
  simp only [map_sub, coeff_X_pow_mul', le_refl, ↓reduceIte, Nat.sub_self,
    coeff_zero_eq_constantCoeff, map_mul, map_add, map_pow, hu0, hv0,
    one_pow, one_mul] at hc hd
  rw [hd]
  linear_combination hc

theorem agree_subst_order {n m d : ℕ} {f g u v : PowerSeries R}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (hud : (X : PowerSeries R) ^ d ∣ u) (hvd : (X : PowerSeries R) ^ d ∣ v)
    (hm : m ≤ d * n) (hfg : Agree n f g) (huv : Agree m u v) :
    Agree m (f.subst u) (g.subst v) := by
  intro k hk
  rw [coeff_subst' (.of_constantCoeff_zero hu), coeff_subst' (.of_constantCoeff_zero hv)]
  apply finsum_congr
  intro e
  by_cases he : e < n
  · rw [hfg e he, agree_pow huv e k hk]
  · have he' : n ≤ e := by omega
    have hke : k < d * e := lt_of_lt_of_le (lt_of_lt_of_le hk hm) (Nat.mul_le_mul_left d he')
    rw [pow_low hud hke, pow_low hvd hke, smul_zero, smul_zero]

private noncomputable def inner (f : PowerSeries R) : PowerSeries R :=
  X ^ 3 + 15 * X * f ^ 3

private theorem inner_zero (f : PowerSeries R) : constantCoeff (inner f) = 0 := by
  simp [inner]

private theorem inner_order {f : PowerSeries R} (hf : constantCoeff f = 0) :
    (X : PowerSeries R) ^ 3 ∣ inner f := by
  apply dvd_add (dvd_refl _)
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) 3) _

private theorem inner_agree {n : ℕ} {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) (h : Agree n f g) :
    Agree (n + 3) (inner f) (inner g) := by
  apply (agree_iff _ _ _).mpr
  obtain ⟨w, hw⟩ := (agree_iff _ _ _).mp (agree_cube hf hg h)
  refine ⟨15 * w, ?_⟩
  have he : inner f - inner g = 15 * X * (f ^ 3 - g ^ 3) := by dsimp [inner]; ring
  rw [he, hw, show n + 3 = (n + 2) + 1 by omega, pow_succ]
  ring

private theorem rhs_agree {n : ℕ} {f g : PowerSeries R} (hn : 1 < n)
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) (h : Agree n f g) :
    Agree (n + 3) (f.subst (inner f)) (g.subst (inner g)) :=
  agree_subst_order (inner_zero f) (inner_zero g) (inner_order hf) (inner_order hg)
    (by omega) h (inner_agree hf hg h)

private noncomputable def residual (f : PowerSeries R) : PowerSeries R :=
  f ^ 3 - f.subst (inner f)

private theorem residual_agree {n : ℕ} {f g : PowerSeries R} (hn : 1 < n)
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) (h : Agree n f g) :
    Agree (n + 2) (residual f) (residual g) := by
  intro k hk
  simp only [residual, map_sub]
  rw [agree_cube hf hg h k hk, rhs_agree hn hf hg h k (by omega)]

private theorem residual_top {n : ℕ} {f g : PowerSeries R} (hn : 1 < n)
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1) (h : Agree n f g) :
    coeff (n + 2) (residual f) - coeff (n + 2) (residual g) =
      3 * (coeff n f - coeff n g) := by
  have hc := cube_top hf hg hf1 hg1 h
  have hr := rhs_agree hn hf hg h (n + 2) (by omega)
  simp only [residual, map_sub]
  linear_combination hc - hr

end Coefficients

private theorem residual_divisible (f : PowerSeries ℤ) (n : ℕ) :
    3 ∣ coeff n (residual f) := by
  let hom := Int.castRingHom (ZMod 3)
  have h15 : (15 : PowerSeries (ZMod 3)) = 0 := by
    rw [← map_ofNat C 15, show (15 : ZMod 3) = 0 by decide, map_zero]
  have hi : (inner f).map hom = X ^ 3 := by
    simp only [inner, map_add, map_mul, map_pow, map_X, map_ofNat, h15, zero_mul, add_zero]
  have he : (residual f).map hom = 0 := by
    simp only [residual, map_sub, map_pow]
    rw [show PowerSeries.map hom (f.subst (inner f)) =
        (f.map hom).subst ((inner f).map hom) from
      map_subst (.of_constantCoeff_zero (inner_zero f)) _, hi,
      prime_power_subst, sub_self]
  have hc := congrArg (coeff n) he
  simp only [coeff_map, map_zero, hom, Int.coe_castRingHom] at hc
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc

private noncomputable def correction (n : ℕ) (f : PowerSeries ℤ) : ℤ :=
  -(coeff (n + 2) (residual f) / 3)

private noncomputable def extend (n : ℕ) (f : PowerSeries ℤ) : PowerSeries ℤ :=
  f + C (correction n f) * X ^ n

private theorem extend_agree (n : ℕ) (f : PowerSeries ℤ) : Agree n (extend n f) f := by
  intro k hk
  simp only [extend, map_add, coeff_C_mul_X_pow, if_neg (show k ≠ n by omega), add_zero]

private theorem extend_normal {n : ℕ} {f : PowerSeries ℤ}
    (hn : 1 < n) (hf : constantCoeff f = 0) (hf1 : coeff 1 f = 1) :
    constantCoeff (extend n f) = 0 ∧ coeff 1 (extend n f) = 1 := by
  constructor
  · simpa only [coeff_zero_eq_constantCoeff, hf] using extend_agree n f 0 (by omega)
  · simpa only [hf1] using extend_agree n f 1 hn

private theorem extend_correct {n : ℕ} {f : PowerSeries ℤ}
    (hn : 1 < n) (hf : constantCoeff f = 0) (hf1 : coeff 1 f = 1)
    (he : Agree (n + 2) (residual f) 0) :
    Agree (n + 3) (residual (extend n f)) 0 := by
  have hz := extend_normal hn hf hf1
  have ht := residual_top hn hz.1 hf hz.2 hf1 (extend_agree n f)
  have hc : 3 * correction n f = -coeff (n + 2) (residual f) := by
    dsimp [correction]
    rw [mul_neg, Int.mul_ediv_cancel' (residual_divisible f (n + 2))]
  have hcoeff : coeff n (extend n f) - coeff n f = correction n f := by
    simp only [extend, map_add, coeff_C_mul_X_pow, ↓reduceIte]
    ring
  rw [hcoeff, hc] at ht
  intro k hk
  by_cases hkn : k < n + 2
  · exact (residual_agree hn hz.1 hf (extend_agree n f) k hkn).trans (he k hkn)
  · have hk' : k = n + 2 := by omega
    subst k
    simp only [map_zero]
    linear_combination ht

private noncomputable def approximation : ℕ → PowerSeries ℤ
  | 0 => X
  | j + 1 => extend (j + 2) (approximation j)

private theorem approximation_spec (j : ℕ) :
    constantCoeff (approximation j) = 0 ∧ coeff 1 (approximation j) = 1 ∧
    Agree (j + 4) (residual (approximation j)) 0 := by
  induction j with
  | zero =>
    refine ⟨by simp [approximation], by simp [approximation], ?_⟩
    intro k hk
    simp only [map_zero]
    have hd : (X : PowerSeries ℤ) ^ 4 ∣ residual (approximation 0) := by
      refine ⟨-15, ?_⟩
      simp only [approximation, residual]
      rw [subst_X (.of_constantCoeff_zero (inner_zero _))]
      dsimp [inner]
      ring
    exact X_pow_dvd_iff.mp hd k hk
  | succ j ih =>
    have hz := extend_normal (by omega : 1 < j + 2) ih.1 ih.2.1
    exact ⟨hz.1, hz.2, extend_correct (by omega) ih.1 ih.2.1 ih.2.2⟩

private theorem approximation_stable {j k : ℕ} (hjk : j ≤ k) :
    Agree (j + 2) (approximation k) (approximation j) := by
  induction k, hjk using Nat.le_induction with
  | base => intro i hi; rfl
  | succ k hk ih =>
    intro i hi
    exact (extend_agree (k + 2) (approximation k) i (by omega)).trans (ih i hi)

private noncomputable def limitSeries : PowerSeries ℤ :=
  mk fun n => coeff n (approximation n)

private theorem limit_agree (j : ℕ) : Agree (j + 2) limitSeries (approximation j) := by
  intro n hn
  simp only [limitSeries, coeff_mk]
  by_cases hnj : n ≤ j
  · exact (approximation_stable hnj n (by omega)).symm
  · exact approximation_stable (by omega : j ≤ n) n hn

private theorem exists_series : ∃ f : PowerSeries ℤ,
    constantCoeff f = 0 ∧ coeff 1 f = 1 ∧
    f ^ 3 = f.subst (X ^ 3 + 15 * X * f ^ 3) := by
  have hz : constantCoeff limitSeries = 0 := by
    simpa only [coeff_zero_eq_constantCoeff, approximation, constantCoeff_X] using
      limit_agree 0 0 (by omega)
  have h1 : coeff 1 limitSeries = 1 := by
    simpa only [approximation, coeff_one_X] using limit_agree 0 1 (by omega)
  refine ⟨limitSeries, hz, h1, ?_⟩
  change limitSeries ^ 3 = limitSeries.subst (inner limitSeries)
  apply sub_eq_zero.mp
  change residual limitSeries = 0
  ext n
  exact (residual_agree (by omega) hz (approximation_spec n).1 (limit_agree n)
    n (by omega)).trans ((approximation_spec n).2.2 n (by omega))

noncomputable def generatingSeries : PowerSeries ℤ := Classical.choose exists_series

noncomputable def a (n : ℕ) : ℤ := coeff n generatingSeries

theorem generating_equation : constantCoeff generatingSeries = 0 ∧
    coeff 1 generatingSeries = 1 ∧
    generatingSeries ^ 3 =
      generatingSeries.subst (X ^ 3 + 15 * X * generatingSeries ^ 3) :=
  Classical.choose_spec exists_series

private theorem solution_unique {R : Type*} [CommRing R] [NoZeroDivisors R]
    (h3 : (3 : R) ≠ 0) {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1)
    (he : residual f = 0) (he' : residual g = 0) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst n
      simpa only [coeff_zero_eq_constantCoeff, hf] using hg.symm
    by_cases hn1 : n = 1
    · subst n
      exact hf1.trans hg1.symm
    have ht := residual_top (by omega : 1 < n) hf hg hf1 hg1 ih
    rw [he, he', map_zero, sub_self] at ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left h3)

theorem generating_unique (f : PowerSeries ℤ)
    (hf : constantCoeff f = 0) (hf1 : coeff 1 f = 1)
    (he : f ^ 3 = f.subst (X ^ 3 + 15 * X * f ^ 3)) : f = generatingSeries :=
  solution_unique (by decide) hf generating_equation.1 hf1 generating_equation.2.1
    (sub_eq_zero.mpr he) (sub_eq_zero.mpr generating_equation.2.2)

private theorem generating_mod_two :
    generatingSeries.map (Int.castRingHom (ZMod 2)) = powerTwoSeries := by
  let hom := Int.castRingHom (ZMod 2)
  have hz : constantCoeff (generatingSeries.map hom) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
      generating_equation.1, map_zero]
  have h1 : coeff 1 (generatingSeries.map hom) = 1 := by
    rw [coeff_map, generating_equation.2.1, map_one]
  have hi : PowerSeries.map hom (inner generatingSeries) = inner (generatingSeries.map hom) := by
    simp only [inner, map_add, map_mul, map_pow, map_X, map_ofNat]
  have he : residual (generatingSeries.map hom) = 0 := by
    have h := congrArg (PowerSeries.map hom) (sub_eq_zero.mpr generating_equation.2.2)
    change PowerSeries.map hom (residual generatingSeries) = PowerSeries.map hom 0 at h
    simp only [residual, map_sub, map_pow, map_zero] at h ⊢
    rw [show PowerSeries.map hom (generatingSeries.subst (inner generatingSeries)) =
      (generatingSeries.map hom).subst ((inner generatingSeries).map hom) from
      map_subst (.of_constantCoeff_zero (inner_zero generatingSeries)) _, hi] at h
    exact h
  have h15 : (15 : PowerSeries (ZMod 2)) = 1 := by
    rw [← map_ofNat C 15, show (15 : ZMod 2) = 1 by decide, map_one]
  have hc : residual powerTwoSeries = 0 := by
    simp only [residual, inner, h15, one_mul]
    exact sub_eq_zero.mpr thue_series_equation.2
  exact solution_unique (by decide : (3 : ZMod 2) ≠ 0) hz power_two_zero h1 power_two_one he hc

theorem hanna_conjecture (n : ℕ) (_hn : 1 ≤ n) : Odd (a n) ↔ ∃ k : ℕ, n = 2 ^ k := by
  classical
  have hc := congrArg (coeff n) generating_mod_two
  change (a n : ZMod 2) = coeff n powerTwoSeries at hc
  rw [← ZMod.intCast_eq_one_iff_odd, hc]
  simp only [powerTwoSeries, coeff_mk]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun he => (zero_ne_one he).elim, fun he => (h he).elim⟩

end D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity

end

noncomputable section
open PowerSeries
open D5.S1.Recurrence.Parity.DiagonalIterateEven

namespace D5.S1.Recurrence.Parity.DiagonalOrdinaryParity

theorem result (n : ℕ) (_hn : 1 ≤ n) :
    Odd (coeff n generatingSeries) ↔ ∃ k : ℕ, n = 2 ^ k := by
  classical
  let P := D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity.powerTwoSeries
  have hp : P + P ^ 2 = (X : PowerSeries (ZMod 2)) := by
    have h := D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity.thue_series_equation.1
    have hz : (2 : PowerSeries (ZMod 2)) = 0 := by
      simpa only [map_ofNat, map_zero] using
        congrArg (C (R := ZMod 2)) (show (2 : ZMod 2) = 0 by decide)
    change P = X + P ^ 2 at h
    linear_combination h + P ^ 2 * hz
  have hh : H = P :=
    D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity.quadratic_unique
      H_zero D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity.power_two_zero
      (H_quadratic.trans hp.symm)
  have hc := congrArg (coeff n) (mod_two_identity.trans hh)
  rw [coeff_map] at hc
  change ((coeff n generatingSeries : ℤ) : ZMod 2) = coeff n P at hc
  rw [← ZMod.intCast_eq_one_iff_odd, hc]
  simp only [P, D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity.powerTwoSeries,
    coeff_mk, ite_eq_left_iff, zero_ne_one, imp_false, not_not]

end D5.S1.Recurrence.Parity.DiagonalOrdinaryParity

end

namespace OMA.P_oeis_a177775

open PowerSeries

theorem iterate_eq (A : PowerSeries ℤ) : ∀ k,
    OMA.S_oeis_a177775.iterate A k =
      D5.S1.Recurrence.Invariants.CompositionalIterateCongruence.iterate A k
  | 0 => rfl
  | k + 1 => by
      rw [OMA.S_oeis_a177775.iterate,
        D5.S1.Recurrence.Invariants.CompositionalIterateCongruence.iterate, iterate_eq A k]

theorem eq_gf (A : PowerSeries ℤ) (hA : OMA.S_oeis_a177775.IsGF A) :
    A = D5.S1.Recurrence.Parity.DiagonalIterateEven.generatingSeries := by
  obtain ⟨h0, h1, h2, h⟩ := hA
  refine D5.S1.Recurrence.Parity.DiagonalIterateEven.generating_unique A h0 h1 h2 ?_
  intro n hn
  rw [← iterate_eq, ← iterate_eq]
  exact h n hn

end OMA.P_oeis_a177775

theorem OMA.solution : type_of% @OMA.S_oeis_a177775.main := by
  refine ⟨⟨D5.S1.Recurrence.Parity.DiagonalIterateEven.generatingSeries, ?_⟩, ?_⟩
  · obtain ⟨h0, h1, h2, h⟩ := D5.S1.Recurrence.Parity.DiagonalIterateEven.generating_equation
    refine ⟨h0, h1, h2, fun n hn => ?_⟩
    rw [OMA.P_oeis_a177775.iterate_eq, OMA.P_oeis_a177775.iterate_eq]
    exact h n hn
  · intro A hA n hn
    rw [OMA.P_oeis_a177775.eq_gf A hA]
    exact D5.S1.Recurrence.Parity.DiagonalOrdinaryParity.result n hn
