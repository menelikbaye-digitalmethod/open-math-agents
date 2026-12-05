import OMAStatements.S_mo_428252
import Mathlib

open scoped BigOperators Matrix
open OMA.S_mo_428252

namespace Proof_mo_428252

/-! ### Step 1: Talagrand's Convex Distance Inequality on Finite Product Spaces -/

private lemma exp_quarter_le : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 4 : ℝ))
    linarith
  rw [show (1 / 4 : ℝ) = -(-(1 / 4 : ℝ)) by ring, Real.exp_neg]
  calc (Real.exp (-(1 / 4 : ℝ)))⁻¹ ≤ (3 / 4 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) h1
    _ = 4 / 3 := by norm_num

private lemma exp_neg_half_le : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    have := Real.add_one_le_exp (1 / 2 : ℝ)
    linarith
  rw [Real.exp_neg]
  calc (Real.exp (1 / 2 : ℝ))⁻¹ ≤ (3 / 2 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) h1
    _ = 2 / 3 := by norm_num

private lemma talagrand_1d_aux (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    Real.exp (s - s ^ 2) + Real.exp (-s) ≤ 2 := by
  let f : ℝ → ℝ := fun t => Real.exp (t - t ^ 2) + Real.exp (-t)
  have hf_hasDeriv : ∀ t : ℝ, HasDerivAt f
      ((1 - 2 * t) * Real.exp (t - t ^ 2) - Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x - x ^ 2) (1 - 2 * t) t := by
      have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
      have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact hid.sub hpow
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (x - x ^ 2))
        (Real.exp (t - t ^ 2) * (1 - 2 * t)) t := h1.exp
    have h3 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_neg t).exp
    have h4 : HasDerivAt f (Real.exp (t - t ^ 2) * (1 - 2 * t) + Real.exp (-t) * (-1)) t :=
      h2.add h3
    convert h4 using 1
    ring
  have hf_diff : Differentiable ℝ f := fun t => (hf_hasDeriv t).differentiableAt
  have hf_anti : AntitoneOn f (Set.Icc 0 (1 / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
    · exact hf_diff.continuous.continuousOn
    · exact hf_diff.differentiableOn
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hf_hasDeriv t).deriv]
      have h_lin : 1 - 2 * t ≤ Real.exp (-2 * t) := by
        have := Real.add_one_le_exp (-2 * t)
        linarith
      have h_mul : (1 - 2 * t) * Real.exp (t - t ^ 2) ≤
          Real.exp (-2 * t) * Real.exp (t - t ^ 2) :=
        mul_le_mul_of_nonneg_right h_lin (Real.exp_pos _).le
      rw [← Real.exp_add] at h_mul
      have h_exp : Real.exp (-2 * t + (t - t ^ 2)) ≤ Real.exp (-t) := by
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg t]
      linarith
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := by constructor <;> norm_num
  have hs : s ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hs0, hs1⟩
  have hle := hf_anti h0 hs hs0
  dsimp only [f] at hle
  norm_num at hle
  exact hle

private lemma talagrand_1d (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ r ^ (-lam) * Real.exp ((1 - lam) ^ 2 / 4) ≤ 2 - r := by
  by_cases h : Real.exp (-(1 / 2 : ℝ)) ≤ r
  · refine ⟨1 + 2 * Real.log r, ?_, ?_, ?_⟩
    · have hlog : -(1 / 2 : ℝ) ≤ Real.log r := by
        rw [← Real.log_exp (-(1 / 2 : ℝ))]
        exact Real.log_le_log (Real.exp_pos _) h
      linarith
    · have hlog : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1
      linarith
    · set s := -Real.log r
      have hs0 : 0 ≤ s := neg_nonneg.mpr (Real.log_nonpos hr0.le hr1)
      have hs1 : s ≤ 1 / 2 := by
        have hlog : -(1 / 2 : ℝ) ≤ Real.log r := by
          rw [← Real.log_exp (-(1 / 2 : ℝ))]
          exact Real.log_le_log (Real.exp_pos _) h
        linarith
      have hr_eq : r = Real.exp (-s) := by
        simp only [s, neg_neg, Real.exp_log hr0]
      have hlhs : r ^ (-(1 + 2 * Real.log r)) * Real.exp ((1 - (1 + 2 * Real.log r)) ^ 2 / 4) =
          Real.exp (s - s ^ 2) := by
        rw [Real.rpow_def_of_pos hr0, ← Real.exp_add]
        congr 1
        simp only [s]
        ring
      rw [hlhs, hr_eq]
      have := talagrand_1d_aux s hs0 hs1
      linarith
  · push Not at h
    refine ⟨0, le_rfl, zero_le_one, ?_⟩
    simp only [neg_zero, Real.rpow_zero, one_mul, sub_zero, one_pow]
    have h1 := exp_quarter_le
    have h2 := exp_neg_half_le
    linarith

section Talagrand

private def prodW {Ω : Type*} (w : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) : ℝ :=
  ∏ i : Fin n, w (x i)

private def prob {Ω : Type*} (w : Ω → ℝ) {n : ℕ} (A : Finset (Fin n → Ω)) : ℝ :=
  ∑ x ∈ A, prodW w x

private lemma prodW_pos {Ω : Type*} {w : Ω → ℝ} (hw : ∀ ω, 0 < w ω) {n : ℕ} (x : Fin n → Ω) :
    0 < prodW w x :=
  Finset.prod_pos fun i _ => hw (x i)

private lemma prob_pos {Ω : Type*} {w : Ω → ℝ} (hw : ∀ ω, 0 < w ω) {n : ℕ}
    {A : Finset (Fin n → Ω)} (hA : A.Nonempty) :
    0 < prob w A :=
  Finset.sum_pos (fun x _ => prodW_pos hw x) hA

private lemma prob_union_le {Ω : Type*} {w : Ω → ℝ} (hw : ∀ ω, 0 < w ω) {n : ℕ}
    [DecidableEq Ω] (A B : Finset (Fin n → Ω)) :
    prob w (A ∪ B) ≤ prob w A + prob w B := by
  unfold prob
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := prodW w)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, prodW w x := Finset.sum_nonneg fun x _ => (prodW_pos hw x).le
  linarith

private lemma prob_biUnion_le {Ω ι : Type*} [DecidableEq Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 < w ω)
    {n : ℕ} (I : Finset ι) (f : ι → Finset (Fin n → Ω)) :
    prob w (I.biUnion f) ≤ ∑ i ∈ I, prob w (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [prob]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := prob_union_le hw (f a) (s.biUnion f)
    linarith

private lemma sum_prodW {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw1 : ∑ ω : Ω, w ω = 1) (n : ℕ) :
    ∑ x : Fin n → Ω, prodW w x = 1 := by
  have := (Fintype.prod_sum (fun (_ : Fin n) (ω : Ω) => w ω)).symm
  simp only [hw1, Finset.prod_const_one] at this
  exact this

private noncomputable def dTSet {Ω : Type*} [DecidableEq Ω] {n : ℕ}
    (x : Fin n → Ω) (A : Finset (Fin n → Ω)) : Set ℝ :=
  { t : ℝ | ∃ α : Fin n → ℝ, (∀ i, 0 ≤ α i) ∧ (∑ i : Fin n, (α i) ^ 2 ≤ 1) ∧
    ∀ y ∈ A, t ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), α i }

private noncomputable def dT {Ω : Type*} [DecidableEq Ω] {n : ℕ}
    (x : Fin n → Ω) (A : Finset (Fin n → Ω)) : ℝ :=
  sSup (dTSet x A)

private lemma zero_mem_dTSet {Ω : Type*} [DecidableEq Ω] {n : ℕ}
    (x : Fin n → Ω) (A : Finset (Fin n → Ω)) :
    (0 : ℝ) ∈ dTSet x A :=
  ⟨fun _ => 0, fun _ => le_rfl, by simp, fun _ _ => by simp⟩

private lemma bddAbove_dTSet {Ω : Type*} [DecidableEq Ω] {n : ℕ}
    (x : Fin n → Ω) {A : Finset (Fin n → Ω)} (hA : A.Nonempty) : BddAbove (dTSet x A) := by
  obtain ⟨y₀, hy₀⟩ := hA
  refine ⟨(n : ℝ), ?_⟩
  rintro t ⟨α, hα0, hα2, hle⟩
  calc t ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y₀ i), α i := hle y₀ hy₀
    _ ≤ ∑ i : Fin n, α i := Finset.sum_le_univ_sum_of_nonneg hα0
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hsq : (α i) ^ 2 ≤ 1 :=
          (Finset.single_le_sum (f := fun j => (α j) ^ 2)
            (fun j _ => sq_nonneg (α j)) (Finset.mem_univ i)).trans hα2
        nlinarith [hα0 i]
    _ = (n : ℝ) := by simp

private lemma dT_nonneg {Ω : Type*} [DecidableEq Ω] {n : ℕ}
    (x : Fin n → Ω) {A : Finset (Fin n → Ω)} (hA : A.Nonempty) :
    0 ≤ dT x A :=
  le_csSup (bddAbove_dTSet x hA) (zero_mem_dTSet x A)

private lemma le_dT_of_mem {Ω : Type*} [DecidableEq Ω] {n : ℕ}
    {x : Fin n → Ω} {A : Finset (Fin n → Ω)} (hA : A.Nonempty)
    {t : ℝ} (ht : t ∈ dTSet x A) : t ≤ dT x A :=
  le_csSup (bddAbove_dTSet x hA) ht

private lemma exists_mem_sum_le_mul_dT {Ω : Type*} [DecidableEq Ω] {n : ℕ}
    (x : Fin n → Ω) {A : Finset (Fin n → Ω)}
    (hA : A.Nonempty) (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i) :
    ∃ y ∈ A, (∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), α i) ≤
      Real.sqrt (∑ i : Fin n, (α i) ^ 2) * dT x A := by
  by_cases hS : ∑ i : Fin n, (α i) ^ 2 = 0
  · obtain ⟨y, hy⟩ := hA
    have hα_zero : ∀ i, α i = 0 := by
      intro i
      have hsq : (α i) ^ 2 = 0 := le_antisymm
        ((Finset.single_le_sum (f := fun j => (α j) ^ 2)
          (fun j _ => sq_nonneg (α j)) (Finset.mem_univ i)).trans hS.le)
        (sq_nonneg (α i))
      exact sq_eq_zero_iff.mp hsq
    refine ⟨y, hy, ?_⟩
    simp [hα_zero]
  · have hS_pos : 0 < ∑ i : Fin n, (α i) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (α i)) (Ne.symm hS)
    set s := Real.sqrt (∑ i : Fin n, (α i) ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hS_pos
    let β : Fin n → ℝ := fun i => α i / s
    have hβ0 : ∀ i, 0 ≤ β i := fun i => div_nonneg (hα i) hs_pos.le
    have hβ2 : ∑ i : Fin n, (β i) ^ 2 ≤ 1 := by
      have : ∑ i : Fin n, (β i) ^ 2 = (∑ i : Fin n, (α i) ^ 2) / s ^ 2 := by
        simp only [β, div_pow, ← Finset.sum_div]
      rw [this, Real.sq_sqrt hS_pos.le, div_self hS_pos.ne']
    obtain ⟨y, hyA, hy_min⟩ := Finset.exists_min_image A
      (fun z => ∑ i ∈ Finset.univ.filter (fun i => x i ≠ z i), β i) hA
    have hmem : (∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), β i) ∈ dTSet x A :=
      ⟨β, hβ0, hβ2, fun z hz => hy_min z hz⟩
    have hle : (∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), β i) ≤ dT x A :=
      le_dT_of_mem hA hmem
    refine ⟨y, hyA, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hle hs_pos.le
    have hsum_eq : s * (∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), β i) =
        ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), α i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [β]
      field_simp
    linarith

private lemma dT_cons_sq_le_of_nonempty {Ω : Type*} [DecidableEq Ω] {n : ℕ}
    (ω : Ω) (x' : Fin n → Ω)
    {A : Finset (Fin (n + 1) → Ω)} (hA : A.Nonempty)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hslice : ((A.filter (fun y => y 0 = ω)).image Fin.tail).Nonempty) :
    (dT (Fin.cons ω x') A) ^ 2 ≤
      (1 - lam) ^ 2 +
      lam * (dT x' ((A.filter (fun y => y 0 = ω)).image Fin.tail)) ^ 2 +
      (1 - lam) * (dT x' (A.image Fin.tail)) ^ 2 := by
  set Aω := (A.filter (fun y => y 0 = ω)).image Fin.tail
  set B := A.image Fin.tail
  have hB : B.Nonempty := hA.image _
  set R := (1 - lam) ^ 2 + lam * (dT x' Aω) ^ 2 + (1 - lam) * (dT x' B) ^ 2
  have hR0 : 0 ≤ R := by
    have := sub_nonneg.mpr hlam1
    positivity
  have hle_sqrt : dT (Fin.cons ω x') A ≤ Real.sqrt R := by
    apply csSup_le ⟨0, zero_mem_dTSet _ _⟩
    rintro t ⟨α, hα0, hα2, htle⟩
    by_cases ht0 : t ≤ 0
    · exact ht0.trans (Real.sqrt_nonneg R)
    · push Not at ht0
      set a₀ := α 0
      let α' : Fin n → ℝ := Fin.tail α
      have hα'0 : ∀ i, 0 ≤ α' i := fun i => hα0 i.succ
      set s := Real.sqrt (∑ i : Fin n, (α' i) ^ 2)
      have ha₀s : a₀ ^ 2 + s ^ 2 ≤ 1 := by
        rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (α' i))]
        have hsplit : ∑ i : Fin (n + 1), (α i) ^ 2 = a₀ ^ 2 + ∑ i : Fin n, (α' i) ^ 2 :=
          Fin.sum_univ_succ (fun i => (α i) ^ 2)
        linarith
      obtain ⟨y₁', hy₁', hsum₁⟩ := exists_mem_sum_le_mul_dT x' hslice α' hα'0
      obtain ⟨y₁, hy₁_filt, rfl⟩ := Finset.mem_image.mp hy₁'
      obtain ⟨hy₁A, hy₁0⟩ := Finset.mem_filter.mp hy₁_filt
      let x : Fin (n + 1) → Ω := Fin.cons ω x'
      have ht1 : t ≤ s * dT x' Aω := by
        have hsum1_eq : (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => x i ≠ y₁ i), α i) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => x' i ≠ Fin.tail y₁ i), α' i := by
          rw [Finset.sum_filter, Finset.sum_filter]
          rw [Fin.sum_univ_succ (f := fun i : Fin (n + 1) => if x i ≠ y₁ i then α i else 0)]
          simp [x, hy₁0, α', Fin.tail]
        have := htle y₁ hy₁A
        linarith
      obtain ⟨y₂', hy₂', hsum₂⟩ := exists_mem_sum_le_mul_dT x' hB α' hα'0
      obtain ⟨y₂, hy₂A, rfl⟩ := Finset.mem_image.mp hy₂'
      have ht2 : t ≤ a₀ + s * dT x' B := by
        have hsum2_le : (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => x i ≠ y₂ i), α i) ≤
            a₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin n => x' i ≠ Fin.tail y₂ i), α' i := by
          rw [Finset.sum_filter, Finset.sum_filter]
          rw [Fin.sum_univ_succ (f := fun i : Fin (n + 1) => if x i ≠ y₂ i then α i else 0)]
          have h0 : (if x 0 ≠ y₂ 0 then α 0 else 0) ≤ a₀ := by
            split_ifs <;> linarith [hα0 0]
          have htail : (∑ i : Fin n,
              if x i.succ ≠ y₂ i.succ then α i.succ else 0) =
              ∑ i : Fin n, if x' i ≠ Fin.tail y₂ i then α' i else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [x, α', Fin.tail]
          linarith
        have := htle y₂ hy₂A
        linarith
      set D := lam * dT x' Aω + (1 - lam) * dT x' B
      have ht_comb : t ≤ (1 - lam) * a₀ + s * D := by
        have h1 := mul_le_mul_of_nonneg_left ht1 hlam0
        have h2 := mul_le_mul_of_nonneg_left ht2 (sub_nonneg.mpr hlam1)
        linarith
      have ht_sq : t ^ 2 ≤ R := by
        have hcs : ((1 - lam) * a₀ + s * D) ^ 2 ≤ ((1 - lam) ^ 2 + D ^ 2) * (a₀ ^ 2 + s ^ 2) := by
          nlinarith [sq_nonneg ((1 - lam) * s - a₀ * D)]
        have hD_sq : D ^ 2 ≤ lam * (dT x' Aω) ^ 2 + (1 - lam) * (dT x' B) ^ 2 := by
          have hnn : 0 ≤ lam * (1 - lam) * (dT x' Aω - dT x' B) ^ 2 := by
            have := sub_nonneg.mpr hlam1
            positivity
          nlinarith
        have htsq1 : t ^ 2 ≤ ((1 - lam) * a₀ + s * D) ^ 2 := by
          nlinarith [ht0.le, ht_comb]
        have hnorm : ((1 - lam) ^ 2 + D ^ 2) * (a₀ ^ 2 + s ^ 2) ≤ (1 - lam) ^ 2 + D ^ 2 := by
          nlinarith [sq_nonneg (1 - lam), sq_nonneg D]
        linarith
      exact Real.le_sqrt_of_sq_le ht_sq
  have hnn : 0 ≤ dT (Fin.cons ω x') A := dT_nonneg _ hA
  calc (dT (Fin.cons ω x') A) ^ 2 ≤ (Real.sqrt R) ^ 2 := by nlinarith
    _ = R := Real.sq_sqrt hR0

private lemma dT_cons_sq_le_empty {Ω : Type*} [DecidableEq Ω] {n : ℕ}
    (ω : Ω) (x' : Fin n → Ω)
    {A : Finset (Fin (n + 1) → Ω)} (hA : A.Nonempty) :
    (dT (Fin.cons ω x') A) ^ 2 ≤ 1 + (dT x' (A.image Fin.tail)) ^ 2 := by
  set B := A.image Fin.tail
  have hB : B.Nonempty := hA.image _
  set R := 1 + (dT x' B) ^ 2
  have hR0 : 0 ≤ R := by positivity
  have hle_sqrt : dT (Fin.cons ω x') A ≤ Real.sqrt R := by
    apply csSup_le ⟨0, zero_mem_dTSet _ _⟩
    rintro t ⟨α, hα0, hα2, htle⟩
    by_cases ht0 : t ≤ 0
    · exact ht0.trans (Real.sqrt_nonneg R)
    · push Not at ht0
      set a₀ := α 0
      let α' : Fin n → ℝ := Fin.tail α
      have hα'0 : ∀ i, 0 ≤ α' i := fun i => hα0 i.succ
      set s := Real.sqrt (∑ i : Fin n, (α' i) ^ 2)
      have ha₀s : a₀ ^ 2 + s ^ 2 ≤ 1 := by
        rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (α' i))]
        have hsplit : ∑ i : Fin (n + 1), (α i) ^ 2 = a₀ ^ 2 + ∑ i : Fin n, (α' i) ^ 2 :=
          Fin.sum_univ_succ (fun i => (α i) ^ 2)
        linarith
      obtain ⟨y₂', hy₂', hsum₂⟩ := exists_mem_sum_le_mul_dT x' hB α' hα'0
      obtain ⟨y₂, hy₂A, rfl⟩ := Finset.mem_image.mp hy₂'
      let x : Fin (n + 1) → Ω := Fin.cons ω x'
      have ht2 : t ≤ a₀ + s * dT x' B := by
        have hsum2_le : (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => x i ≠ y₂ i), α i) ≤
            a₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin n => x' i ≠ Fin.tail y₂ i), α' i := by
          rw [Finset.sum_filter, Finset.sum_filter]
          rw [Fin.sum_univ_succ (f := fun i : Fin (n + 1) => if x i ≠ y₂ i then α i else 0)]
          have h0 : (if x 0 ≠ y₂ 0 then α 0 else 0) ≤ a₀ := by
            split_ifs <;> linarith [hα0 0]
          have htail : (∑ i : Fin n,
              if x i.succ ≠ y₂ i.succ then α i.succ else 0) =
              ∑ i : Fin n, if x' i ≠ Fin.tail y₂ i then α' i else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [x, α', Fin.tail]
          linarith
        have := htle y₂ hy₂A
        linarith
      have ht_sq : t ^ 2 ≤ R := by
        have hcs : (a₀ + s * dT x' B) ^ 2 ≤ (1 + (dT x' B) ^ 2) * (a₀ ^ 2 + s ^ 2) := by
          nlinarith [sq_nonneg (s - a₀ * dT x' B)]
        have htsq1 : t ^ 2 ≤ (a₀ + s * dT x' B) ^ 2 := by nlinarith [ht0.le, ht2]
        nlinarith [sq_nonneg (dT x' B)]
      exact Real.le_sqrt_of_sq_le ht_sq
  have hnn : 0 ≤ dT (Fin.cons ω x') A := dT_nonneg _ hA
  calc (dT (Fin.cons ω x') A) ^ 2 ≤ (Real.sqrt R) ^ 2 := by nlinarith
    _ = R := Real.sq_sqrt hR0

private lemma sum_fin_succ_equiv {Ω : Type*} [Fintype Ω] {n : ℕ} (f : (Fin (n + 1) → Ω) → ℝ) :
    ∑ x : Fin (n + 1) → Ω, f x = ∑ ω : Ω, ∑ x' : Fin n → Ω, f (Fin.cons ω x') := by
  let e : (Ω × (Fin n → Ω)) ≃ (Fin (n + 1) → Ω) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun x => (x 0, Fin.tail x)
      left_inv := fun ⟨ω, x'⟩ => Prod.ext (by simp) (by ext i; simp)
      right_inv := fun x => by
        ext i
        refine Fin.cases ?_ ?_ i <;> simp [Fin.tail] }
  rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl)]
  exact Fintype.sum_prod_type _

private lemma prob_succ_eq_sum_slices {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {w : Ω → ℝ} {n : ℕ} (A : Finset (Fin (n + 1) → Ω)) :
    prob w A = ∑ ω : Ω, w ω * prob w ((A.filter (fun y => y 0 = ω)).image Fin.tail) := by
  unfold prob
  conv_lhs =>
    rw [show A = Finset.univ.biUnion (fun ω : Ω => A.filter (fun y => y 0 = ω)) by
      ext y; simp]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun ω _ => ?_
    have hinj : Set.InjOn Fin.tail (A.filter (fun y => y 0 = ω) : Set (Fin (n + 1) → Ω)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      ext i
      refine Fin.cases ?_ ?_ i
      · rw [hx.2, hy.2]
      · intro j
        exact congrFun hxy j
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [Finset.mem_filter] at hy
    simp only [prodW, Fin.prod_univ_succ, hy.2, Fin.tail]
  · intro ω₁ _ ω₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [Finset.mem_filter] at hy₁ hy₂
    exact hne (hy₁.2.symm.trans hy₂.2)

private theorem talagrand_inequality {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw_pos : ∀ ω, 0 < w ω) (hw1 : ∑ ω : Ω, w ω = 1) :
    ∀ (n : ℕ) (A : Finset (Fin n → Ω)), A.Nonempty →
      ∑ x : Fin n → Ω, prodW w x * Real.exp ((dT x A) ^ 2 / 4) ≤ (prob w A)⁻¹ := by
  intro n
  induction n with
  | zero =>
    intro A hA
    have ⟨y₀, hy₀⟩ := hA
    have hA_univ : A = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true]
      have : x = y₀ := Subsingleton.elim x y₀
      rwa [this]
    have hprob : prob w A = 1 := by
      rw [hA_univ]
      simp [prob, prodW]
    have hdT0 : ∀ x : Fin 0 → Ω, dT x A = 0 := by
      intro x
      apply le_antisymm _ (dT_nonneg x hA)
      apply csSup_le ⟨0, zero_mem_dTSet x A⟩
      rintro t ⟨α, _, _, htle⟩
      simpa using htle y₀ hy₀
    simp [hprob, hdT0, prodW]
  | succ n ih =>
    intro A hA
    set B := A.image Fin.tail
    have hB : B.Nonempty := hA.image _
    have hprobB_pos : 0 < prob w B := prob_pos hw_pos hB
    have hprobA_pos : 0 < prob w A := prob_pos hw_pos hA
    rw [sum_fin_succ_equiv]
    have hrewrite :
        ∑ ω : Ω, ∑ x' : Fin n → Ω,
          prodW w (Fin.cons ω x') * Real.exp ((dT (Fin.cons ω x') A) ^ 2 / 4) =
        ∑ ω : Ω, w ω * ∑ x' : Fin n → Ω,
          prodW w x' * Real.exp ((dT (Fin.cons ω x') A) ^ 2 / 4) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => ?_
      simp only [prodW, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    rw [hrewrite]
    have hslice_bound : ∀ ω : Ω,
        ∑ x' : Fin n → Ω, prodW w x' * Real.exp ((dT (Fin.cons ω x') A) ^ 2 / 4) ≤
          (2 - prob w ((A.filter (fun y => y 0 = ω)).image Fin.tail) / prob w B) / prob w B := by
      intro ω
      set Aω := (A.filter (fun y => y 0 = ω)).image Fin.tail
      by_cases hAω : Aω.Nonempty
      · have hprobAω_pos : 0 < prob w Aω := prob_pos hw_pos hAω
        have hsub : Aω ⊆ B := Finset.image_subset_image (Finset.filter_subset _ _)
        have hleB : prob w Aω ≤ prob w B :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (prodW_pos hw_pos _).le
        set r := prob w Aω / prob w B
        have hr0 : 0 < r := div_pos hprobAω_pos hprobB_pos
        have hr1 : r ≤ 1 := (div_le_one hprobB_pos).mpr hleB
        obtain ⟨lam, hlam0, hlam1, h1d⟩ := talagrand_1d r hr0 hr1
        set P := (prob w Aω)⁻¹
        set Q := (prob w B)⁻¹
        have hP_pos : 0 < P := inv_pos.mpr hprobAω_pos
        have hQ_pos : 0 < Q := inv_pos.mpr hprobB_pos
        have hsum_Aω : ∑ x' : Fin n → Ω, prodW w x' * Real.exp ((dT x' Aω) ^ 2 / 4) ≤ P :=
          ih Aω hAω
        have hsum_B : ∑ x' : Fin n → Ω, prodW w x' * Real.exp ((dT x' B) ^ 2 / 4) ≤ Q :=
          ih B hB
        have hpt : ∀ x' : Fin n → Ω,
            Real.exp ((dT (Fin.cons ω x') A) ^ 2 / 4) ≤
              Real.exp ((1 - lam) ^ 2 / 4) * (P ^ lam * Q ^ (1 - lam)) *
                (lam * (Real.exp ((dT x' Aω) ^ 2 / 4) / P) +
                  (1 - lam) * (Real.exp ((dT x' B) ^ 2 / 4) / Q)) := by
          intro x'
          set u := Real.exp ((dT x' Aω) ^ 2 / 4)
          set v := Real.exp ((dT x' B) ^ 2 / 4)
          have hu_pos : 0 < u := Real.exp_pos _
          have hv_pos : 0 < v := Real.exp_pos _
          have hsq := dT_cons_sq_le_of_nonempty ω x' hA hlam0 hlam1 hAω
          have hexp_le : Real.exp ((dT (Fin.cons ω x') A) ^ 2 / 4) ≤
              Real.exp ((1 - lam) ^ 2 / 4) * (u ^ lam * v ^ (1 - lam)) := by
            have h1 : (dT (Fin.cons ω x') A) ^ 2 / 4 ≤
                (1 - lam) ^ 2 / 4 + (lam * ((dT x' Aω) ^ 2 / 4) +
                  (1 - lam) * ((dT x' B) ^ 2 / 4)) := by linarith
            calc Real.exp ((dT (Fin.cons ω x') A) ^ 2 / 4)
                ≤ Real.exp ((1 - lam) ^ 2 / 4 + (lam * ((dT x' Aω) ^ 2 / 4) +
                    (1 - lam) * ((dT x' B) ^ 2 / 4))) := Real.exp_le_exp.mpr h1
              _ = Real.exp ((1 - lam) ^ 2 / 4) * (u ^ lam * v ^ (1 - lam)) := by
                  rw [Real.exp_add, Real.exp_add]
                  simp only [u, v, ← Real.exp_mul]
                  ring_nf
          have hamgm := Real.geom_mean_le_arith_mean2_weighted hlam0 (sub_nonneg.mpr hlam1)
            (div_nonneg hu_pos.le hP_pos.le) (div_nonneg hv_pos.le hQ_pos.le) (by ring)
          have hmul_amgm : u ^ lam * v ^ (1 - lam) ≤
              (P ^ lam * Q ^ (1 - lam)) * (lam * (u / P) + (1 - lam) * (v / Q)) := by
            have hPQ_pos : 0 ≤ P ^ lam * Q ^ (1 - lam) := by positivity
            have := mul_le_mul_of_nonneg_left hamgm hPQ_pos
            have hlhs_eq : P ^ lam * Q ^ (1 - lam) * ((u / P) ^ lam * (v / Q) ^ (1 - lam)) =
                u ^ lam * v ^ (1 - lam) := by
              rw [Real.div_rpow hu_pos.le hP_pos.le, Real.div_rpow hv_pos.le hQ_pos.le]
              have hPne : P ^ lam ≠ 0 := (Real.rpow_pos_of_pos hP_pos _).ne'
              have hQne : Q ^ (1 - lam) ≠ 0 := (Real.rpow_pos_of_pos hQ_pos _).ne'
              field_simp
            linarith
          calc Real.exp ((dT (Fin.cons ω x') A) ^ 2 / 4)
              ≤ Real.exp ((1 - lam) ^ 2 / 4) * (u ^ lam * v ^ (1 - lam)) := hexp_le
            _ ≤ Real.exp ((1 - lam) ^ 2 / 4) *
                ((P ^ lam * Q ^ (1 - lam)) * (lam * (u / P) + (1 - lam) * (v / Q))) :=
                mul_le_mul_of_nonneg_left hmul_amgm (Real.exp_pos _).le
            _ = Real.exp ((1 - lam) ^ 2 / 4) * (P ^ lam * Q ^ (1 - lam)) *
                (lam * (u / P) + (1 - lam) * (v / Q)) := by ring
        have hsum_le :
            ∑ x' : Fin n → Ω, prodW w x' * Real.exp ((dT (Fin.cons ω x') A) ^ 2 / 4) ≤
              Real.exp ((1 - lam) ^ 2 / 4) * (P ^ lam * Q ^ (1 - lam)) := by
          calc ∑ x' : Fin n → Ω, prodW w x' * Real.exp ((dT (Fin.cons ω x') A) ^ 2 / 4)
              ≤ ∑ x' : Fin n → Ω, prodW w x' *
                  (Real.exp ((1 - lam) ^ 2 / 4) * (P ^ lam * Q ^ (1 - lam)) *
                    (lam * (Real.exp ((dT x' Aω) ^ 2 / 4) / P) +
                      (1 - lam) * (Real.exp ((dT x' B) ^ 2 / 4) / Q))) := by
                apply Finset.sum_le_sum
                intro x' _
                exact mul_le_mul_of_nonneg_left (hpt x') (prodW_pos hw_pos x').le
            _ = Real.exp ((1 - lam) ^ 2 / 4) * (P ^ lam * Q ^ (1 - lam)) *
                  (lam * ((∑ x' : Fin n → Ω, prodW w x' * Real.exp ((dT x' Aω) ^ 2 / 4)) / P) +
                   (1 - lam) * ((∑ x' : Fin n → Ω, prodW w x' * Real.exp ((dT x' B) ^ 2 / 4)) / Q)) := by
                simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun x' _ => by ring
            _ ≤ Real.exp ((1 - lam) ^ 2 / 4) * (P ^ lam * Q ^ (1 - lam)) * (lam * 1 + (1 - lam) * 1) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                have h1 : (∑ x', prodW w x' * Real.exp ((dT x' Aω) ^ 2 / 4)) / P ≤ 1 :=
                  (div_le_one hP_pos).mpr hsum_Aω
                have h2 : (∑ x', prodW w x' * Real.exp ((dT x' B) ^ 2 / 4)) / Q ≤ 1 :=
                  (div_le_one hQ_pos).mpr hsum_B
                have := mul_le_mul_of_nonneg_left h1 hlam0
                have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hlam1)
                linarith
            _ = Real.exp ((1 - lam) ^ 2 / 4) * (P ^ lam * Q ^ (1 - lam)) := by ring
        have hPQ_eq : P ^ lam * Q ^ (1 - lam) = r ^ (-lam) / prob w B := by
          have h1 : P ^ lam = (prob w Aω) ^ (-lam) := by
            simp only [P, Real.inv_rpow hprobAω_pos.le, Real.rpow_neg hprobAω_pos.le]
          have h2 : Q ^ (1 - lam) = (prob w B) ^ (lam - 1) := by
            rw [show Q = (prob w B)⁻¹ from rfl, Real.inv_rpow hprobB_pos.le,
              ← Real.rpow_neg hprobB_pos.le, neg_sub]
          rw [h1, h2, Real.div_rpow hprobAω_pos.le hprobB_pos.le,
            Real.rpow_neg hprobB_pos.le, Real.rpow_neg hprobAω_pos.le,
            Real.rpow_sub hprobB_pos, Real.rpow_one]
          have hBne : (prob w B) ^ lam ≠ 0 := (Real.rpow_pos_of_pos hprobB_pos _).ne'
          have hAne : (prob w Aω) ^ lam ≠ 0 := (Real.rpow_pos_of_pos hprobAω_pos _).ne'
          field_simp
        rw [hPQ_eq] at hsum_le
        calc ∑ x' : Fin n → Ω, prodW w x' * Real.exp ((dT (Fin.cons ω x') A) ^ 2 / 4)
            ≤ Real.exp ((1 - lam) ^ 2 / 4) * (r ^ (-lam) / prob w B) := hsum_le
          _ = (r ^ (-lam) * Real.exp ((1 - lam) ^ 2 / 4)) / prob w B := by ring
          _ ≤ (2 - r) / prob w B := div_le_div_of_nonneg_right h1d hprobB_pos.le
      · rw [Finset.not_nonempty_iff_eq_empty] at hAω
        have hprob0 : prob w Aω = 0 := by simp [prob, hAω]
        rw [hprob0, zero_div, sub_zero]
        have hsum_B := ih B hB
        calc ∑ x' : Fin n → Ω, prodW w x' * Real.exp ((dT (Fin.cons ω x') A) ^ 2 / 4)
            ≤ ∑ x' : Fin n → Ω, prodW w x' *
                (Real.exp (1 / 4 : ℝ) * Real.exp ((dT x' B) ^ 2 / 4)) := by
              apply Finset.sum_le_sum
              intro x' _
              apply mul_le_mul_of_nonneg_left _ (prodW_pos hw_pos x').le
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have := dT_cons_sq_le_empty ω x' hA
              linarith
          _ = Real.exp (1 / 4 : ℝ) *
                ∑ x' : Fin n → Ω, prodW w x' * Real.exp ((dT x' B) ^ 2 / 4) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x' _ => by ring
          _ ≤ Real.exp (1 / 4 : ℝ) * (prob w B)⁻¹ :=
              mul_le_mul_of_nonneg_left hsum_B (Real.exp_pos _).le
          _ ≤ 2 * (prob w B)⁻¹ :=
              mul_le_mul_of_nonneg_right (exp_quarter_le.trans (by norm_num))
                (inv_nonneg.mpr hprobB_pos.le)
          _ = 2 / prob w B := by ring
    calc ∑ ω : Ω, w ω * ∑ x' : Fin n → Ω,
            prodW w x' * Real.exp ((dT (Fin.cons ω x') A) ^ 2 / 4)
        ≤ ∑ ω : Ω, w ω *
            ((2 - prob w ((A.filter (fun y => y 0 = ω)).image Fin.tail) / prob w B) / prob w B) := by
          apply Finset.sum_le_sum
          intro ω _
          exact mul_le_mul_of_nonneg_left (hslice_bound ω) (hw_pos ω).le
      _ = (2 * (∑ ω : Ω, w ω) -
            (∑ ω : Ω, w ω * prob w ((A.filter (fun y => y 0 = ω)).image Fin.tail)) / prob w B) /
            prob w B := by
          rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun ω _ => by ring
      _ = (2 - prob w A / prob w B) / prob w B := by
          rw [hw1, mul_one, ← prob_succ_eq_sum_slices]
      _ ≤ (prob w A)⁻¹ := by
          rw [div_le_iff₀ hprobB_pos]
          have hneA : prob w A ≠ 0 := hprobA_pos.ne'
          have hneB : prob w B ≠ 0 := hprobB_pos.ne'
          have hquad : (2 - prob w A / prob w B) * prob w A ≤ prob w B := by
            have h1 : (2 - prob w A / prob w B) * prob w A * prob w B =
                2 * prob w A * prob w B - (prob w A) ^ 2 := by field_simp
            nlinarith [sq_nonneg (prob w B - prob w A)]
          calc 2 - prob w A / prob w B
              = ((2 - prob w A / prob w B) * prob w A) * (prob w A)⁻¹ := by field_simp
            _ ≤ prob w B * (prob w A)⁻¹ :=
                mul_le_mul_of_nonneg_right hquad (inv_nonneg.mpr hprobA_pos.le)
            _ = (prob w A)⁻¹ * prob w B := by ring

end Talagrand

/-! ### Step 2: Operator Norm, Frobenius Norm, and Dual Nuclear-Norm Lemmas -/

private noncomputable def opNormSet {d r : ℕ} (Z : Matrix (Fin d) (Fin r) ℝ) : Set ℝ :=
  { t : ℝ | ∃ (u : Fin d → ℝ) (v : Fin r → ℝ),
    (∑ i : Fin d, (u i) ^ 2 ≤ 1) ∧ (∑ j : Fin r, (v j) ^ 2 ≤ 1) ∧
    t = dotProduct u (Z.mulVec v) }

private noncomputable def opNorm {d r : ℕ} (Z : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  sSup (opNormSet Z)

private lemma zero_mem_opNormSet {d r : ℕ} (Z : Matrix (Fin d) (Fin r) ℝ) :
    (0 : ℝ) ∈ opNormSet Z :=
  ⟨0, 0, by simp, by simp, by simp⟩

private lemma bddAbove_opNormSet {d r : ℕ} (Z : Matrix (Fin d) (Fin r) ℝ) :
    BddAbove (opNormSet Z) := by
  refine ⟨∑ i : Fin d, ∑ j : Fin r, |Z i j|, ?_⟩
  rintro t ⟨u, v, hu, hv, rfl⟩
  simp only [dotProduct, Matrix.mulVec]
  calc ∑ i : Fin d, u i * ∑ j : Fin r, Z i j * v j
      = ∑ i : Fin d, ∑ j : Fin r, u i * (Z i j * v j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin r, |Z i j| := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        have hui : |u i| ≤ 1 := by
          have hsq : (u i) ^ 2 ≤ 1 :=
            (Finset.single_le_sum (f := fun k => (u k) ^ 2)
              (fun k _ => sq_nonneg (u k)) (Finset.mem_univ i)).trans hu
          nlinarith [sq_abs (u i), abs_nonneg (u i)]
        have hvj : |v j| ≤ 1 := by
          have hsq : (v j) ^ 2 ≤ 1 :=
            (Finset.single_le_sum (f := fun k => (v k) ^ 2)
              (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j)).trans hv
          nlinarith [sq_abs (v j), abs_nonneg (v j)]
        calc u i * (Z i j * v j) ≤ |u i * (Z i j * v j)| := le_abs_self _
          _ = |u i| * (|Z i j| * |v j|) := by rw [abs_mul, abs_mul]
          _ ≤ 1 * (|Z i j| * 1) := by
              have h1 : |Z i j| * |v j| ≤ |Z i j| * 1 :=
                mul_le_mul_of_nonneg_left hvj (abs_nonneg _)
              exact mul_le_mul hui h1 (by positivity) (by norm_num)
          _ = |Z i j| := by ring

private lemma opNorm_nonneg {d r : ℕ} (Z : Matrix (Fin d) (Fin r) ℝ) : 0 ≤ opNorm Z :=
  le_csSup (bddAbove_opNormSet Z) (zero_mem_opNormSet Z)

private lemma dotProduct_mulVec_le_opNorm {d r : ℕ} (Z : Matrix (Fin d) (Fin r) ℝ)
    (u : Fin d → ℝ) (v : Fin r → ℝ) :
    dotProduct u (Z.mulVec v) ≤
      Real.sqrt (∑ i : Fin d, (u i) ^ 2) * Real.sqrt (∑ j : Fin r, (v j) ^ 2) * opNorm Z := by
  by_cases hu : ∑ i : Fin d, (u i) ^ 2 = 0
  · have hu0 : u = 0 := by
      ext i
      have hsq : (u i) ^ 2 = 0 := le_antisymm
        ((Finset.single_le_sum (f := fun k => (u k) ^ 2)
          (fun k _ => sq_nonneg (u k)) (Finset.mem_univ i)).trans hu.le)
        (sq_nonneg (u i))
      exact sq_eq_zero_iff.mp hsq
    simp [hu0]
  · by_cases hv : ∑ j : Fin r, (v j) ^ 2 = 0
    · have hv0 : v = 0 := by
        ext j
        have hsq : (v j) ^ 2 = 0 := le_antisymm
          ((Finset.single_le_sum (f := fun k => (v k) ^ 2)
            (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j)).trans hv.le)
          (sq_nonneg (v j))
        exact sq_eq_zero_iff.mp hsq
      simp [hv0]
    · have hu_pos : 0 < ∑ i : Fin d, (u i) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (u i)) (Ne.symm hu)
      have hv_pos : 0 < ∑ j : Fin r, (v j) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg (v j)) (Ne.symm hv)
      set su := Real.sqrt (∑ i : Fin d, (u i) ^ 2)
      set sv := Real.sqrt (∑ j : Fin r, (v j) ^ 2)
      have hsu : 0 < su := Real.sqrt_pos.mpr hu_pos
      have hsv : 0 < sv := Real.sqrt_pos.mpr hv_pos
      let u' : Fin d → ℝ := fun i => u i / su
      let v' : Fin r → ℝ := fun j => v j / sv
      have hu' : ∑ i : Fin d, (u' i) ^ 2 ≤ 1 := by
        have : ∑ i : Fin d, (u' i) ^ 2 = (∑ i : Fin d, (u i) ^ 2) / su ^ 2 := by
          simp only [u', div_pow, ← Finset.sum_div]
        rw [this, Real.sq_sqrt hu_pos.le, div_self hu_pos.ne']
      have hv' : ∑ j : Fin r, (v' j) ^ 2 ≤ 1 := by
        have : ∑ j : Fin r, (v' j) ^ 2 = (∑ j : Fin r, (v j) ^ 2) / sv ^ 2 := by
          simp only [v', div_pow, ← Finset.sum_div]
        rw [this, Real.sq_sqrt hv_pos.le, div_self hv_pos.ne']
      have hle : dotProduct u' (Z.mulVec v') ≤ opNorm Z :=
        le_csSup (bddAbove_opNormSet Z) ⟨u', v', hu', hv', rfl⟩
      have heq : dotProduct u (Z.mulVec v) = su * sv * dotProduct u' (Z.mulVec v') := by
        simp only [dotProduct, Matrix.mulVec, u', v', Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp
      rw [heq]
      exact mul_le_mul_of_nonneg_left hle (by positivity)

private lemma sqrt_sum_sq_mulVec_le_opNorm {d r : ℕ} (Z : Matrix (Fin d) (Fin r) ℝ)
    (v : Fin r → ℝ) (hv : ∑ j : Fin r, (v j) ^ 2 ≤ 1) :
    Real.sqrt (∑ i : Fin d, (Z.mulVec v i) ^ 2) ≤ opNorm Z := by
  by_cases h0 : ∑ i : Fin d, (Z.mulVec v i) ^ 2 = 0
  · simp [h0, opNorm_nonneg Z]
  · have hpos : 0 < ∑ i : Fin d, (Z.mulVec v i) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm h0)
    set s := Real.sqrt (∑ i : Fin d, (Z.mulVec v i) ^ 2)
    have hs : 0 < s := Real.sqrt_pos.mpr hpos
    let u : Fin d → ℝ := fun i => Z.mulVec v i / s
    have hu : ∑ i : Fin d, (u i) ^ 2 ≤ 1 := by
      have : ∑ i : Fin d, (u i) ^ 2 = (∑ i : Fin d, (Z.mulVec v i) ^ 2) / s ^ 2 := by
        simp only [u, div_pow, ← Finset.sum_div]
      rw [this, Real.sq_sqrt hpos.le, div_self hpos.ne']
    have hdot : dotProduct u (Z.mulVec v) = s := by
      simp only [dotProduct, u, div_mul_eq_mul_div, ← sq, ← Finset.sum_div]
      rw [← Real.sq_sqrt hpos.le, sq, mul_div_cancel_right₀ _ hs.ne']
    rw [← hdot]
    exact le_csSup (bddAbove_opNormSet Z) ⟨u, v, hu, hv, rfl⟩

private lemma dotProduct_eigenvectorBasis {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsHermitian) (j k : Fin r) :
    dotProduct (⇑(hA.eigenvectorBasis j)) (⇑(hA.eigenvectorBasis k)) = if j = k then 1 else 0 := by
  have h := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal j k
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [dotProduct_comm] using h

private lemma dotProduct_mulVec_eigenvectorBasis {d r : ℕ} (Z : Matrix (Fin d) (Fin r) ℝ)
    (j k : Fin r) :
    dotProduct (Z.mulVec ⇑((Matrix.isHermitian_conjTranspose_mul_self Z).eigenvectorBasis j))
      (Z.mulVec ⇑((Matrix.isHermitian_conjTranspose_mul_self Z).eigenvectorBasis k)) =
      if j = k then (Matrix.isHermitian_conjTranspose_mul_self Z).eigenvalues k else 0 := by
  set hZ := Matrix.isHermitian_conjTranspose_mul_self Z
  have h1 : dotProduct (Z.mulVec ⇑(hZ.eigenvectorBasis j)) (Z.mulVec ⇑(hZ.eigenvectorBasis k)) =
      dotProduct (⇑(hZ.eigenvectorBasis j)) ((Zᴴ * Z).mulVec ⇑(hZ.eigenvectorBasis k)) := by
    conv_rhs => rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose]
    simp
  rw [h1, hZ.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul,
    dotProduct_eigenvectorBasis hZ j k]
  split_ifs <;> ring

private lemma frobenius_sq_le_opNorm_mul_traceNorm {d r : ℕ} (Z : Matrix (Fin d) (Fin r) ℝ) :
    ∑ i : Fin d, ∑ j : Fin r, (Z i j) ^ 2 ≤ opNorm Z * traceNorm Z := by
  set hZ := Matrix.isHermitian_conjTranspose_mul_self Z
  have htrace1 : (Zᴴ * Z).trace = ∑ i : Fin d, ∑ j : Fin r, (Z i j) ^ 2 := by
    rw [Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, sq]
  have htrace2 : (Zᴴ * Z).trace = ∑ j : Fin r, hZ.eigenvalues j := by
    simpa using hZ.trace_eq_sum_eigenvalues
  rw [← htrace1, htrace2, traceNorm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hlam0 : 0 ≤ hZ.eigenvalues j := Matrix.eigenvalues_conjTranspose_mul_self_nonneg Z j
  have hv1 : ∑ k : Fin r, (⇑(hZ.eigenvectorBasis j) k) ^ 2 ≤ 1 := by
    have := dotProduct_eigenvectorBasis hZ j j
    simp only [↓reduceIte, dotProduct, ← sq] at this
    exact this.le
  have hZv : ∑ i : Fin d, (Z.mulVec ⇑(hZ.eigenvectorBasis j) i) ^ 2 = hZ.eigenvalues j := by
    have := dotProduct_mulVec_eigenvectorBasis Z j j
    simpa [dotProduct, ← sq] using this
  have hsig_le : Real.sqrt (hZ.eigenvalues j) ≤ opNorm Z := by
    rw [← hZv]
    exact sqrt_sum_sq_mulVec_le_opNorm Z _ hv1
  calc hZ.eigenvalues j
      = Real.sqrt (hZ.eigenvalues j) * Real.sqrt (hZ.eigenvalues j) :=
        (Real.mul_self_sqrt hlam0).symm
    _ ≤ opNorm Z * Real.sqrt (hZ.eigenvalues j) :=
        mul_le_mul_of_nonneg_right hsig_le (Real.sqrt_nonneg _)

private lemma exists_dual_matrix {d r : ℕ} (Z : Matrix (Fin d) (Fin r) ℝ) :
    ∃ U : Matrix (Fin d) (Fin r) ℝ,
      (∑ i : Fin d, ∑ j : Fin r, (U i j) ^ 2 ≤ (r : ℝ)) ∧
      (∑ i : Fin d, ∑ j : Fin r, U i j * Z i j = traceNorm Z) ∧
      (∀ W : Matrix (Fin d) (Fin r) ℝ,
        ∑ i : Fin d, ∑ j : Fin r, U i j * W i j ≤ traceNorm W) := by
  set hZ := Matrix.isHermitian_conjTranspose_mul_self Z
  let v : Fin r → Fin r → ℝ := fun j => ⇑(hZ.eigenvectorBasis j)
  let σ : Fin r → ℝ := fun j => Real.sqrt (hZ.eigenvalues j)
  let u : Fin r → Fin d → ℝ := fun j i => if σ j = 0 then 0 else Z.mulVec (v j) i / σ j
  let U : Matrix (Fin d) (Fin r) ℝ := Matrix.of fun i k => ∑ j : Fin r, u j i * v j k
  have hu_orth : ∀ j₁ j₂ : Fin r,
      dotProduct (u j₁) (u j₂) = if j₁ = j₂ then (if σ j₁ = 0 then 0 else 1) else 0 := by
    intro j₁ j₂
    by_cases h1 : σ j₁ = 0
    · simp [u, h1, dotProduct]
    · by_cases h2 : σ j₂ = 0
      · by_cases heq : j₁ = j₂
        · subst heq; exact absurd h2 h1
        · simp [u, h2, heq, dotProduct]
      · have hdot : dotProduct (u j₁) (u j₂) =
            dotProduct (Z.mulVec (v j₁)) (Z.mulVec (v j₂)) / (σ j₁ * σ j₂) := by
          simp only [dotProduct, u, h1, h2, ↓reduceIte, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hdot, dotProduct_mulVec_eigenvectorBasis Z j₁ j₂]
        by_cases heq : j₁ = j₂
        · subst heq
          simp only [↓reduceIte, h1]
          have hlam0 : 0 ≤ hZ.eigenvalues j₁ := Matrix.eigenvalues_conjTranspose_mul_self_nonneg Z j₁
          rw [Real.mul_self_sqrt hlam0]
          have hlam_ne : hZ.eigenvalues j₁ ≠ 0 := by
            intro hz
            apply h1
            dsimp only [σ]
            rw [hz, Real.sqrt_zero]
          exact div_self hlam_ne
        · simp [heq]
  have hU_frob : ∑ i : Fin d, ∑ k : Fin r, (U i k) ^ 2 ≤ (r : ℝ) := by
    have hexpand : ∑ i : Fin d, ∑ k : Fin r, (U i k) ^ 2 =
        ∑ j₁ : Fin r, ∑ j₂ : Fin r, dotProduct (u j₁) (u j₂) * dotProduct (v j₁) (v j₂) := by
      have hlhs : ∑ i : Fin d, ∑ k : Fin r, (U i k) ^ 2 =
          ∑ i : Fin d, ∑ k : Fin r, ∑ j₁ : Fin r, ∑ j₂ : Fin r,
            u j₁ i * v j₁ k * (u j₂ i * v j₂ k) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        simp only [U, Matrix.of_apply, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.mul_sum _ _ _
      have hrhs : ∑ j₁ : Fin r, ∑ j₂ : Fin r, dotProduct (u j₁) (u j₂) * dotProduct (v j₁) (v j₂) =
          ∑ j₁ : Fin r, ∑ j₂ : Fin r, ∑ i : Fin d, ∑ k : Fin r,
            u j₁ i * u j₂ i * (v j₁ k * v j₂ k) := by
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
        simp only [dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hlhs, hrhs]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext k
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hexpand]
    calc ∑ j₁ : Fin r, ∑ j₂ : Fin r, dotProduct (u j₁) (u j₂) * dotProduct (v j₁) (v j₂)
        = ∑ j₁ : Fin r, if σ j₁ = 0 then (0 : ℝ) else 1 := by
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          have : ∀ j₂ : Fin r,
              dotProduct (u j₁) (u j₂) * dotProduct (v j₁) (v j₂) =
                if j₁ = j₂ then (if σ j₁ = 0 then (0 : ℝ) else 1) else 0 := by
            intro j₂
            rw [hu_orth j₁ j₂, dotProduct_eigenvectorBasis hZ j₁ j₂]
            split_ifs <;> ring
          simp [this]
      _ ≤ ∑ _j₁ : Fin r, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro j₁ _
          split_ifs <;> norm_num
      _ = (r : ℝ) := by simp
  have hU_Z : ∑ i : Fin d, ∑ k : Fin r, U i k * Z i k = traceNorm Z := by
    have h1 : ∑ i : Fin d, ∑ k : Fin r, U i k * Z i k =
        ∑ j : Fin r, dotProduct (u j) (Z.mulVec (v j)) := by
      have hlhs : ∑ i : Fin d, ∑ k : Fin r, U i k * Z i k =
          ∑ i : Fin d, ∑ k : Fin r, ∑ j : Fin r, u j i * v j k * Z i k := by
        simp only [U, Matrix.of_apply, Finset.sum_mul]
      have hrhs : ∑ j : Fin r, dotProduct (u j) (Z.mulVec (v j)) =
          ∑ j : Fin r, ∑ i : Fin d, ∑ k : Fin r, u j i * (Z i k * v j k) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [hlhs, hrhs]
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [h1, traceNorm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : σ j = 0
    · simp only [u, hj, ↓reduceIte, dotProduct, zero_mul, Finset.sum_const_zero]
      exact hj.symm
    · have hdot : dotProduct (u j) (Z.mulVec (v j)) =
          dotProduct (Z.mulVec (v j)) (Z.mulVec (v j)) / σ j := by
        simp only [dotProduct, u, hj, ↓reduceIte, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hdot, dotProduct_mulVec_eigenvectorBasis Z j j]
      simp only [↓reduceIte]
      have hlam0 : 0 ≤ hZ.eigenvalues j := Matrix.eigenvalues_conjTranspose_mul_self_nonneg Z j
      have hmul_self : hZ.eigenvalues j = σ j * σ j := (Real.mul_self_sqrt hlam0).symm
      rw [hmul_self, mul_div_cancel_right₀ _ hj]
      exact (Real.sqrt_mul_self (Real.sqrt_nonneg _)).symm
  have hU_contraction : ∀ x : Fin r → ℝ,
      ∑ i : Fin d, (U.mulVec x i) ^ 2 ≤ ∑ k : Fin r, (x k) ^ 2 := by
    intro x
    let c : Fin r → ℝ := fun j => dotProduct (v j) x
    have hUx : ∀ i : Fin d, U.mulVec x i = ∑ j : Fin r, u j i * c j := by
      intro i
      simp only [Matrix.mulVec, c, dotProduct, U, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hexp : ∑ i : Fin d, (U.mulVec x i) ^ 2 =
        ∑ j : Fin r, (if σ j = 0 then (0 : ℝ) else 1) * (c j) ^ 2 := by
      simp_rw [hUx, sq]
      calc ∑ i : Fin d, (∑ j₁ : Fin r, u j₁ i * c j₁) * (∑ j₂ : Fin r, u j₂ i * c j₂)
          = ∑ j₁ : Fin r, ∑ j₂ : Fin r, dotProduct (u j₁) (u j₂) * (c j₁ * c j₂) := by
            have hlhs : ∑ i : Fin d, (∑ j₁ : Fin r, u j₁ i * c j₁) * (∑ j₂ : Fin r, u j₂ i * c j₂) =
                ∑ i : Fin d, ∑ j₁ : Fin r, ∑ j₂ : Fin r, u j₁ i * c j₁ * (u j₂ i * c j₂) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j₁ _ => Finset.mul_sum _ _ _
            have hrhs : ∑ j₁ : Fin r, ∑ j₂ : Fin r, dotProduct (u j₁) (u j₂) * (c j₁ * c j₂) =
                ∑ j₁ : Fin r, ∑ j₂ : Fin r, ∑ i : Fin d, u j₁ i * u j₂ i * (c j₁ * c j₂) := by
              refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
              simp only [dotProduct, Finset.sum_mul]
            rw [hlhs, hrhs]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ j₁ : Fin r, (if σ j₁ = 0 then (0 : ℝ) else 1) * (c j₁ * c j₁) := by
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            simp_rw [hu_orth]
            simp
    rw [hexp]
    have hparseval : ∑ j : Fin r, (c j) ^ 2 = ∑ k : Fin r, (x k) ^ 2 := by
      let xE : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 x
      have hp := hZ.eigenvectorBasis.sum_sq_norm_inner_right xE
      have hnorm : ‖xE‖ ^ 2 = ∑ k : Fin r, (x k) ^ 2 := EuclideanSpace.real_norm_sq_eq xE
      rw [hnorm] at hp
      rw [← hp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_eq_star_dotProduct]
      simp [c, v, xE, dotProduct_comm]
    rw [← hparseval]
    apply Finset.sum_le_sum
    intro j _
    split_ifs <;> nlinarith [sq_nonneg (c j)]
  refine ⟨U, hU_frob, hU_Z, ?_⟩
  intro W
  set hW := Matrix.isHermitian_conjTranspose_mul_self W
  let Q : Matrix (Fin r) (Fin r) ℝ := hW.eigenvectorUnitary
  have hQ_unit : Q * Qᴴ = 1 := Unitary.coe_mul_star_self hW.eigenvectorUnitary
  have htr1 : ∑ i : Fin d, ∑ k : Fin r, U i k * W i k = (Uᴴ * W).trace := by
    rw [Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Matrix.diag_apply, Matrix.mul_apply]
  have htr2 : (Uᴴ * W).trace = (Qᴴ * (Uᴴ * W) * Q).trace := by
    rw [Matrix.trace_mul_cycle, hQ_unit, Matrix.one_mul]
  have htr3 : (Qᴴ * (Uᴴ * W) * Q).trace =
      ∑ l : Fin r, dotProduct (U.mulVec ⇑(hW.eigenvectorBasis l))
        (W.mulVec ⇑(hW.eigenvectorBasis l)) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hQl : ∀ k : Fin r, Q k l = ⇑(hW.eigenvectorBasis l) k := fun k =>
      hW.eigenvectorUnitary_apply k l
    have hlhs : (Qᴴ * (Uᴴ * W) * Q) l l =
        ∑ a : Fin r, ∑ b : Fin r, ∑ i : Fin d,
          ⇑(hW.eigenvectorBasis l) b * (U i b * W i a) * ⇑(hW.eigenvectorBasis l) a := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, hQl]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    have hrhs : dotProduct (U.mulVec ⇑(hW.eigenvectorBasis l))
          (W.mulVec ⇑(hW.eigenvectorBasis l)) =
        ∑ i : Fin d, ∑ b : Fin r, ∑ a : Fin r,
          U i b * ⇑(hW.eigenvectorBasis l) b * (W i a * ⇑(hW.eigenvectorBasis l) a) := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
    rw [Matrix.diag_apply, hlhs, hrhs]
    conv_lhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  rw [htr1, htr2, htr3, traceNorm]
  apply Finset.sum_le_sum
  intro l _
  let a := U.mulVec ⇑(hW.eigenvectorBasis l)
  let b := W.mulVec ⇑(hW.eigenvectorBasis l)
  have hcs : dotProduct a b ≤ Real.sqrt (∑ i : Fin d, (a i) ^ 2) * Real.sqrt (∑ i : Fin d, (b i) ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have hab : (dotProduct a b) ^ 2 ≤ (∑ i : Fin d, (a i) ^ 2) * (∑ i : Fin d, (b i) ^ 2) := by
      simpa [dotProduct] using hsq
    calc dotProduct a b ≤ Real.sqrt ((dotProduct a b) ^ 2) := by
            rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
      _ ≤ Real.sqrt ((∑ i : Fin d, (a i) ^ 2) * (∑ i : Fin d, (b i) ^ 2)) :=
            Real.sqrt_le_sqrt hab
      _ = Real.sqrt (∑ i : Fin d, (a i) ^ 2) * Real.sqrt (∑ i : Fin d, (b i) ^ 2) :=
            Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _) _
  have ha_le : ∑ i : Fin d, (a i) ^ 2 ≤ 1 := by
    calc ∑ i : Fin d, (a i) ^ 2 ≤ ∑ k : Fin r, (⇑(hW.eigenvectorBasis l) k) ^ 2 :=
          hU_contraction _
      _ = 1 := by
          have := dotProduct_eigenvectorBasis hW l l
          simpa [dotProduct, ← sq] using this
  have hb_eq : ∑ i : Fin d, (b i) ^ 2 = hW.eigenvalues l := by
    have := dotProduct_mulVec_eigenvectorBasis W l l
    simpa [b, dotProduct, ← sq] using this
  calc dotProduct a b
      ≤ Real.sqrt (∑ i : Fin d, (a i) ^ 2) * Real.sqrt (∑ i : Fin d, (b i) ^ 2) := hcs
    _ ≤ Real.sqrt 1 * Real.sqrt (hW.eigenvalues l) := by
        rw [hb_eq]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ha_le) (Real.sqrt_nonneg _)
    _ = Real.sqrt (hW.eigenvalues l) := by simp

/-! ### Step 3: 1/4-Net Packing and Operator-Norm Tail Bound -/

private lemma exists_quarter_net (m : ℕ) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin m)),
      (∀ u ∈ N, ‖u‖ ≤ 1) ∧
      N.card ≤ 9 ^ m ∧
      ∀ u : EuclideanSpace ℝ (Fin m), ‖u‖ ≤ 1 → ∃ v ∈ N, ‖u - v‖ ≤ 1 / 4 := by
  classical
  let good (S : Finset (EuclideanSpace ℝ (Fin m))) : Prop :=
    (∀ u ∈ S, ‖u‖ ≤ 1) ∧ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (1 / 4 : ℝ) < ‖u - v‖)
  have hcard_bound : ∀ S : Finset (EuclideanSpace ℝ (Fin m)), good S → S.card ≤ 9 ^ m := by
    intro S ⟨hS_norm, hS_sep⟩
    have hdisj : Set.PairwiseDisjoint (S : Set (EuclideanSpace ℝ (Fin m)))
        (fun u => Metric.ball u (1 / 8 : ℝ)) := by
      intro u hu v hv huv
      rw [Function.onFun, Set.disjoint_left]
      intro z hzu hzv
      rw [Metric.mem_ball] at hzu hzv
      have h1 : (1 / 4 : ℝ) < ‖u - v‖ := hS_sep u hu v hv huv
      have h2 : ‖u - v‖ = dist u v := (dist_eq_norm u v).symm
      have h3 : dist u v ≤ dist u z + dist z v := dist_triangle u z v
      rw [dist_comm u z] at h3
      linarith
    have hsub : (⋃ u ∈ (S : Set (EuclideanSpace ℝ (Fin m))), Metric.ball u (1 / 8 : ℝ)) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (9 / 8 : ℝ) := by
      intro z hz
      simp only [Set.mem_iUnion, Finset.mem_coe, Metric.mem_ball] at hz ⊢
      obtain ⟨u, huS, hzu⟩ := hz
      have hu1 : dist u 0 ≤ 1 := by simpa [dist_zero_right] using hS_norm u huS
      have := dist_triangle z u 0
      linarith
    have hmeas_le :
        ∑ u ∈ S, MeasureTheory.volume (Metric.ball u (1 / 8 : ℝ)) ≤
          MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (9 / 8 : ℝ)) := by
      rw [← MeasureTheory.measure_biUnion_finset hdisj (fun u _ => Metric.isOpen_ball.measurableSet)]
      exact MeasureTheory.measure_mono hsub
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
    have hball_eq : ∀ u : EuclideanSpace ℝ (Fin m),
        MeasureTheory.volume (Metric.ball u (1 / 8 : ℝ)) =
          ENNReal.ofReal ((1 / 8 : ℝ) ^ m) *
            MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
      intro u
      rw [MeasureTheory.Measure.addHaar_ball_of_pos _ u (by norm_num), hdim]
    have hball_big :
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (9 / 8 : ℝ)) =
          ENNReal.ofReal ((9 / 8 : ℝ) ^ m) *
            MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
      rw [MeasureTheory.Measure.addHaar_ball_of_pos _ 0 (by norm_num), hdim]
    simp_rw [hball_eq] at hmeas_le
    rw [hball_big, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hmeas_le
    have hvol_pos : (0 : ENNReal) <
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) :=
      Metric.measure_ball_pos _ 0 zero_lt_one
    have hvol_lt_top :
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) < ⊤ :=
      MeasureTheory.measure_ball_lt_top
    have hmul_le : (S.card : ENNReal) * ENNReal.ofReal ((1 / 8 : ℝ) ^ m) ≤
        ENNReal.ofReal ((9 / 8 : ℝ) ^ m) :=
      (ENNReal.mul_le_mul_iff_left hvol_pos.ne' hvol_lt_top.ne).mp hmeas_le
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hmul_le
    have hreal_le : (S.card : ℝ) * (1 / 8 : ℝ) ^ m ≤ (9 / 8 : ℝ) ^ m :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmul_le
    have hreal_card : (S.card : ℝ) ≤ (9 : ℝ) ^ m := by
      have hpos : (0 : ℝ) < (1 / 8 : ℝ) ^ m := by positivity
      have h9 : (9 / 8 : ℝ) ^ m = (9 : ℝ) ^ m * (1 / 8 : ℝ) ^ m := by
        rw [← mul_pow]; ring
      rw [h9] at hreal_le
      exact le_of_mul_le_mul_right hreal_le hpos
    exact_mod_cast hreal_card
  let P : ℕ → Prop := fun k => ∃ S : Finset (EuclideanSpace ℝ (Fin m)), good S ∧ S.card = k
  have hP0 : P 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  let k_max := Nat.findGreatest P (9 ^ m)
  have hk_max_le : k_max ≤ 9 ^ m := Nat.findGreatest_le (9 ^ m)
  have hk_max_P : P k_max := Nat.findGreatest_spec (Nat.zero_le _) hP0
  obtain ⟨N, hN_good, hN_card⟩ := hk_max_P
  refine ⟨N, hN_good.1, hN_card ▸ hk_max_le, ?_⟩
  intro u hu
  by_contra hno
  push Not at hno
  have hu_not_mem : u ∉ N := by
    intro hmem
    have := hno u hmem
    simp at this
    linarith
  have hN'_good : good (insert u N) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxN
      · exact hu
      · exact hN_good.1 x hxN
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxN <;>
        rcases Finset.mem_insert.mp hy with rfl | hyN
      · exact absurd rfl hxy
      · exact hno y hyN
      · rw [norm_sub_rev]; exact hno x hxN
      · exact hN_good.2 x hxN y hyN hxy
  have hN'_card : (insert u N).card = k_max + 1 := by
    rw [Finset.card_insert_of_notMem hu_not_mem, hN_card]
  have hle_bound : k_max + 1 ≤ 9 ^ m := hN'_card ▸ hcard_bound (insert u N) hN'_good
  have hP_succ : P (k_max + 1) := ⟨insert u N, hN'_good, hN'_card⟩
  have hcontra := Nat.le_findGreatest hle_bound hP_succ
  omega

private lemma opNorm_le_two_mul_of_net {d r : ℕ} (Z : Matrix (Fin d) (Fin r) ℝ)
    (Nd : Finset (EuclideanSpace ℝ (Fin d)))
    (Nr : Finset (EuclideanSpace ℝ (Fin r)))
    (hNd_norm : ∀ u ∈ Nd, ‖u‖ ≤ 1)
    (hNd_cov : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 → ∃ u₀ ∈ Nd, ‖u - u₀‖ ≤ 1 / 4)
    (hNr_cov : ∀ v : EuclideanSpace ℝ (Fin r), ‖v‖ ≤ 1 → ∃ v₀ ∈ Nr, ‖v - v₀‖ ≤ 1 / 4)
    {M : ℝ} (hM : ∀ u ∈ Nd, ∀ v ∈ Nr, dotProduct (⇑u) (Z.mulVec (⇑v)) ≤ M) :
    opNorm Z ≤ 2 * M := by
  have hstep : opNorm Z ≤ M + (1 / 2 : ℝ) * opNorm Z := by
    apply csSup_le ⟨0, zero_mem_opNormSet Z⟩
    rintro t ⟨u, v, hu, hv, rfl⟩
    let uE : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 u
    let vE : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 v
    have huE : ‖uE‖ ≤ 1 := by
      have hsq : ‖uE‖ ^ 2 ≤ 1 := by simpa [EuclideanSpace.real_norm_sq_eq, uE] using hu
      nlinarith [norm_nonneg uE]
    have hvE : ‖vE‖ ≤ 1 := by
      have hsq : ‖vE‖ ^ 2 ≤ 1 := by simpa [EuclideanSpace.real_norm_sq_eq, vE] using hv
      nlinarith [norm_nonneg vE]
    obtain ⟨u₀, hu₀Nd, hu_diff⟩ := hNd_cov uE huE
    obtain ⟨v₀, hv₀Nr, hv_diff⟩ := hNr_cov vE hvE
    have hsplit : dotProduct u (Z.mulVec v) =
        dotProduct (⇑u₀) (Z.mulVec (⇑v₀)) +
        dotProduct (u - ⇑u₀) (Z.mulVec v) +
        dotProduct (⇑u₀) (Z.mulVec (v - ⇑v₀)) := by
      simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
      ring
    have hterm1 : dotProduct (⇑u₀) (Z.mulVec (⇑v₀)) ≤ M := hM u₀ hu₀Nd v₀ hv₀Nr
    have hdu : Real.sqrt (∑ i : Fin d, ((u - ⇑u₀) i) ^ 2) ≤ 1 / 4 := by
      have h1 : ∑ i : Fin d, ((u - ⇑u₀) i) ^ 2 = ‖uE - u₀‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; rfl
      rw [h1, Real.sqrt_sq (norm_nonneg _)]
      exact hu_diff
    have hdv : Real.sqrt (∑ j : Fin r, ((v - ⇑v₀) j) ^ 2) ≤ 1 / 4 := by
      have h1 : ∑ j : Fin r, ((v - ⇑v₀) j) ^ 2 = ‖vE - v₀‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; rfl
      rw [h1, Real.sqrt_sq (norm_nonneg _)]
      exact hv_diff
    have hu₀_sqrt : Real.sqrt (∑ i : Fin d, (⇑u₀ i) ^ 2) ≤ 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq u₀, Real.sqrt_sq (norm_nonneg _)]
      exact hNd_norm u₀ hu₀Nd
    have hv_sqrt : Real.sqrt (∑ j : Fin r, (v j) ^ 2) ≤ 1 := by
      calc Real.sqrt (∑ j : Fin r, (v j) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hv
        _ = 1 := Real.sqrt_one
    have hterm2 : dotProduct (u - ⇑u₀) (Z.mulVec v) ≤ (1 / 4 : ℝ) * opNorm Z := by
      calc dotProduct (u - ⇑u₀) (Z.mulVec v)
          ≤ Real.sqrt (∑ i : Fin d, ((u - ⇑u₀) i) ^ 2) *
              Real.sqrt (∑ j : Fin r, (v j) ^ 2) * opNorm Z :=
            dotProduct_mulVec_le_opNorm Z _ _
        _ ≤ (1 / 4 : ℝ) * 1 * opNorm Z := by
            apply mul_le_mul_of_nonneg_right _ (opNorm_nonneg Z)
            exact mul_le_mul hdu hv_sqrt (Real.sqrt_nonneg _) (by norm_num)
        _ = (1 / 4 : ℝ) * opNorm Z := by ring
    have hterm3 : dotProduct (⇑u₀) (Z.mulVec (v - ⇑v₀)) ≤ (1 / 4 : ℝ) * opNorm Z := by
      calc dotProduct (⇑u₀) (Z.mulVec (v - ⇑v₀))
          ≤ Real.sqrt (∑ i : Fin d, (⇑u₀ i) ^ 2) *
              Real.sqrt (∑ j : Fin r, ((v - ⇑v₀) j) ^ 2) * opNorm Z :=
            dotProduct_mulVec_le_opNorm Z _ _
        _ ≤ 1 * (1 / 4 : ℝ) * opNorm Z := by
            apply mul_le_mul_of_nonneg_right _ (opNorm_nonneg Z)
            exact mul_le_mul hu₀_sqrt hdv (Real.sqrt_nonneg _) (by norm_num)
        _ = (1 / 4 : ℝ) * opNorm Z := by ring
    linarith
  linarith

private lemma cosh_le_exp_half_sq (a : ℝ) : Real.cosh a ≤ Real.exp (a ^ 2 / 2) := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
    intro x hx
    have hsinh : ∀ t : ℝ, 0 ≤ t → Real.sinh t ≤ t * Real.cosh t := by
      intro t ht
      let h : ℝ → ℝ := fun y => y * Real.cosh y - Real.sinh y
      have hh_deriv : ∀ y : ℝ, HasDerivAt h (y * Real.sinh y) y := by
        intro y
        have hid : HasDerivAt (fun z : ℝ => z) 1 y := hasDerivAt_id y
        have h1 : HasDerivAt (fun z : ℝ => z * Real.cosh z)
            (1 * Real.cosh y + y * Real.sinh y) y :=
          hid.mul (Real.hasDerivAt_cosh y)
        have h2 : HasDerivAt (fun z : ℝ => Real.sinh z) (Real.cosh y) y := Real.hasDerivAt_sinh y
        have h3 : HasDerivAt h (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) y := h1.sub h2
        convert h3 using 1
        ring
      have hh_diff : Differentiable ℝ h := fun y => (hh_deriv y).differentiableAt
      have hh_mono : MonotoneOn h (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact hh_diff.continuous.continuousOn
        · exact hh_diff.differentiableOn
        · intro y hy
          rw [interior_Ici] at hy
          rw [(hh_deriv y).deriv]
          exact mul_nonneg hy.le (Real.sinh_nonneg_iff.mpr hy.le)
      have := hh_mono (Set.mem_Ici.mpr le_rfl) ht ht
      simp only [h, zero_mul, Real.sinh_zero, sub_zero] at this
      linarith
    let g : ℝ → ℝ := fun y => Real.exp (-(y ^ 2 / 2)) * Real.cosh y
    have hg_deriv : ∀ y : ℝ, HasDerivAt g
        (Real.exp (-(y ^ 2 / 2)) * (Real.sinh y - y * Real.cosh y)) y := by
      intro y
      have hpow : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      have hdiv : HasDerivAt (fun z : ℝ => z ^ 2 / 2) (2 * y / 2) y := hpow.div_const (2 : ℝ)
      have h1 : HasDerivAt (fun z : ℝ => -(z ^ 2 / 2)) (-y) y := by
        have hneg : HasDerivAt (fun z : ℝ => -(z ^ 2 / 2)) (-(2 * y / 2)) y := hdiv.neg
        convert hneg using 1
        ring
      have h2 : HasDerivAt g
          (Real.exp (-(y ^ 2 / 2)) * (-y) * Real.cosh y +
            Real.exp (-(y ^ 2 / 2)) * Real.sinh y) y :=
        h1.exp.mul (Real.hasDerivAt_cosh y)
      convert h2 using 1
      ring
    have hg_diff : Differentiable ℝ g := fun y => (hg_deriv y).differentiableAt
    have hg_anti : AntitoneOn g (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact hg_diff.continuous.continuousOn
      · exact hg_diff.differentiableOn
      · intro y hy
        rw [interior_Ici] at hy
        rw [(hg_deriv y).deriv]
        have := hsinh y hy.le
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    have hle := hg_anti (Set.mem_Ici.mpr le_rfl) hx hx
    simp only [g, zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero,
      Real.cosh_zero, mul_one] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (x ^ 2 / 2)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
    exact hmul
  rcases le_total 0 a with ha | ha
  · exact hnonneg a ha
  · have := hnonneg (-a) (neg_nonneg.mpr ha)
    simpa [Real.cosh_neg] using this

private def signVal (b : Bool) : ℝ := if b then 1 else -1

private def pairVal (ω : Bool × Bool) : ℝ := signVal ω.1 + signVal ω.2

private noncomputable def wUnif (_ : Bool × Bool) : ℝ := 1 / 4

private lemma wUnif_pos (ω : Bool × Bool) : 0 < wUnif ω := by
  simp [wUnif]

private lemma sum_wUnif : ∑ ω : Bool × Bool, wUnif ω = 1 := by
  simp [wUnif]

private def pairEquiv (d r : ℕ) :
    (SignMatrix d r × SignMatrix d r) ≃ (Fin (d * r) → Bool × Bool) where
  toFun p m :=
    let idx := finProdFinEquiv.symm m
    (p.1 idx.1 idx.2, p.2 idx.1 idx.2)
  invFun x :=
    (fun i j => (x (finProdFinEquiv (i, j))).1, fun i j => (x (finProdFinEquiv (i, j))).2)
  left_inv p := Prod.ext (by ext i j; simp) (by ext i j; simp)
  right_inv x := by
    funext m
    dsimp only
    rw [Equiv.apply_symm_apply]

private def matOfConfig {d r : ℕ} (x : Fin (d * r) → Bool × Bool) : Matrix (Fin d) (Fin r) ℝ :=
  Matrix.of fun i j => pairVal (x (finProdFinEquiv (i, j)))

private lemma matOfConfig_pairEquiv {d r : ℕ} (p : SignMatrix d r × SignMatrix d r) :
    matOfConfig (pairEquiv d r p) = rademacherMatrix p.1 + rademacherMatrix p.2 := by
  ext i j
  simp only [matOfConfig, pairEquiv, pairVal, signVal, rademacherMatrix, Matrix.of_apply,
    Matrix.add_apply, Equiv.coe_fn_mk, Equiv.symm_apply_apply]

private lemma card_pair_space (d r : ℕ) :
    (Fintype.card (SignMatrix d r × SignMatrix d r) : ℝ) = (4 : ℝ) ^ (d * r) := by
  simp only [SignMatrix, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rw [← mul_pow, ← mul_pow]
  norm_num
  rw [← pow_mul, mul_comm]

private lemma prodW_wUnif_eq {n : ℕ} (x : Fin n → Bool × Bool) :
    prodW wUnif x = ((4 : ℝ) ^ n)⁻¹ := by
  simp [prodW, wUnif, one_div]

private lemma uniformProb_eq_prob {d r : ℕ} (P : (SignMatrix d r × SignMatrix d r) → Prop) :
    open Classical in
    uniformProb P =
      prob wUnif (Finset.univ.filter fun x : Fin (d * r) → Bool × Bool =>
        P ((pairEquiv d r).symm x)) := by
  classical
  unfold uniformProb prob
  rw [card_pair_space]
  simp_rw [prodW_wUnif_eq]
  rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  congr 1
  norm_cast
  refine Finset.card_bij (fun p _ => pairEquiv d r p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    exact (pairEquiv d r).injective h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨(pairEquiv d r).symm x, by simp [hx], (pairEquiv d r).apply_symm_apply x⟩

private lemma mgf_bilinear_le {d r : ℕ} (u : Fin d → ℝ) (v : Fin r → ℝ)
    (hu : ∑ i : Fin d, (u i) ^ 2 ≤ 1) (hv : ∑ j : Fin r, (v j) ^ 2 ≤ 1) (t : ℝ) :
    ∑ x : Fin (d * r) → Bool × Bool,
      prodW wUnif x * Real.exp (t * dotProduct u ((matOfConfig x).mulVec v)) ≤
        Real.exp (t ^ 2) := by
  have hdot : ∀ x : Fin (d * r) → Bool × Bool,
      t * dotProduct u ((matOfConfig x).mulVec v) =
        ∑ m : Fin (d * r),
          t * u (finProdFinEquiv.symm m).1 * v (finProdFinEquiv.symm m).2 * pairVal (x m) := by
    intro x
    rw [← Fintype.sum_equiv finProdFinEquiv
      (fun p : Fin d × Fin r => t * u p.1 * v p.2 * pairVal (x (finProdFinEquiv p)))
      (fun m => t * u (finProdFinEquiv.symm m).1 * v (finProdFinEquiv.symm m).2 * pairVal (x m))
      (fun p => by simp)]
    rw [Fintype.sum_prod_type]
    simp only [dotProduct, Matrix.mulVec, matOfConfig, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => by ring
  have hprod_sum :
      ∑ x : Fin (d * r) → Bool × Bool,
        prodW wUnif x * Real.exp (t * dotProduct u ((matOfConfig x).mulVec v)) =
      ∏ m : Fin (d * r),
        ∑ ω : Bool × Bool,
          wUnif ω * Real.exp (t * u (finProdFinEquiv.symm m).1 *
            v (finProdFinEquiv.symm m).2 * pairVal ω) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hdot x, Real.exp_sum, prodW, ← Finset.prod_mul_distrib]
  rw [hprod_sum]
  have hfactor : ∀ a : ℝ,
      ∑ ω : Bool × Bool, wUnif ω * Real.exp (a * pairVal ω) ≤ Real.exp (a ^ 2) := by
    intro a
    have hsum_eq : ∑ ω : Bool × Bool, wUnif ω * Real.exp (a * pairVal ω) = (Real.cosh a) ^ 2 := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, wUnif, pairVal, signVal,
        ↓reduceIte, Bool.false_eq_true, Real.cosh_eq]
      have h1 : Real.exp (a * (1 + 1)) = Real.exp a * Real.exp a := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (a * (1 + -1)) = 1 := by simp
      have h3 : Real.exp (a * (-1 + 1)) = 1 := by simp
      have h4 : Real.exp (a * (-1 + -1)) = Real.exp (-a) * Real.exp (-a) := by
        rw [← Real.exp_add]; congr 1; ring
      have h5 : Real.exp a * Real.exp (-a) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [h1, h2, h3, h4]
      linear_combination -(1 / 2 : ℝ) * h5
    rw [hsum_eq]
    have hc := cosh_le_exp_half_sq a
    have hnn : 0 ≤ Real.cosh a := (Real.cosh_pos a).le
    calc (Real.cosh a) ^ 2 ≤ (Real.exp (a ^ 2 / 2)) ^ 2 := by nlinarith
      _ = Real.exp (a ^ 2) := by rw [sq, ← Real.exp_add]; congr 1; ring
  calc ∏ m : Fin (d * r),
          ∑ ω : Bool × Bool,
            wUnif ω * Real.exp (t * u (finProdFinEquiv.symm m).1 *
              v (finProdFinEquiv.symm m).2 * pairVal ω)
      ≤ ∏ m : Fin (d * r),
          Real.exp ((t * u (finProdFinEquiv.symm m).1 * v (finProdFinEquiv.symm m).2) ^ 2) := by
        apply Finset.prod_le_prod
        · intro m _
          exact Finset.sum_nonneg fun ω _ => mul_nonneg (wUnif_pos ω).le (Real.exp_pos _).le
        · intro m _
          exact hfactor _
    _ = Real.exp (∑ m : Fin (d * r),
          (t * u (finProdFinEquiv.symm m).1 * v (finProdFinEquiv.symm m).2) ^ 2) := by
        rw [Real.exp_sum]
    _ ≤ Real.exp (t ^ 2) := by
        apply Real.exp_le_exp.mpr
        rw [← Fintype.sum_equiv finProdFinEquiv
          (fun p : Fin d × Fin r => (t * u p.1 * v p.2) ^ 2)
          (fun m => (t * u (finProdFinEquiv.symm m).1 * v (finProdFinEquiv.symm m).2) ^ 2)
          (fun p => by simp)]
        rw [Fintype.sum_prod_type]
        have hfact : ∑ i : Fin d, ∑ j : Fin r, (t * u i * v j) ^ 2 =
            t ^ 2 * ((∑ i : Fin d, (u i) ^ 2) * (∑ j : Fin r, (v j) ^ 2)) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hfact]
        have hprod_le : (∑ i : Fin d, (u i) ^ 2) * (∑ j : Fin r, (v j) ^ 2) ≤ 1 := by
          have hu0 : 0 ≤ ∑ i : Fin d, (u i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
          have hv0 : 0 ≤ ∑ j : Fin r, (v j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
          nlinarith
        nlinarith [sq_nonneg t]

private lemma prob_opNorm_gt_le_quarter {d r : ℕ} (hr : 0 < r) (hrd : r ≤ d) :
    open Classical in
    prob wUnif (Finset.univ.filter fun x : Fin (d * r) → Bool × Bool =>
      12 * Real.sqrt (d : ℝ) < opNorm (matOfConfig x)) ≤ 1 / 4 := by
  classical
  obtain ⟨Nd, hNd_norm, hNd_card, hNd_cov⟩ := exists_quarter_net d
  obtain ⟨Nr, hNr_norm, hNr_card, hNr_cov⟩ := exists_quarter_net r
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hr hrd)
  have hsingle : ∀ u ∈ Nd, ∀ v ∈ Nr,
      prob wUnif (Finset.univ.filter fun x : Fin (d * r) → Bool × Bool =>
        6 * Real.sqrt (d : ℝ) < dotProduct (⇑u) ((matOfConfig x).mulVec (⇑v))) ≤
        Real.exp (-9 * (d : ℝ)) := by
    intro u hu v hv
    set t := 3 * Real.sqrt (d : ℝ)
    have ht0 : 0 ≤ t := by positivity
    have hu2 : ∑ i : Fin d, (⇑u i) ^ 2 ≤ 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq u]
      have := hNd_norm u hu
      nlinarith [norm_nonneg u]
    have hv2 : ∑ j : Fin r, (⇑v j) ^ 2 ≤ 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq v]
      have := hNr_norm v hv
      nlinarith [norm_nonneg v]
    have hmgf := mgf_bilinear_le (⇑u) (⇑v) hu2 hv2 t
    set S := Finset.univ.filter fun x : Fin (d * r) → Bool × Bool =>
      6 * Real.sqrt (d : ℝ) < dotProduct (⇑u) ((matOfConfig x).mulVec (⇑v))
    have hmarkov : Real.exp (18 * (d : ℝ)) * prob wUnif S ≤ Real.exp (9 * (d : ℝ)) := by
      have ht_sq : t ^ 2 = 9 * (d : ℝ) := by
        simp only [t, mul_pow, Real.sq_sqrt hd_pos.le]
        ring
      rw [← ht_sq]
      calc Real.exp (18 * (d : ℝ)) * prob wUnif S
          = ∑ x ∈ S, prodW wUnif x * Real.exp (18 * (d : ℝ)) := by
            rw [prob, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
        _ ≤ ∑ x ∈ S, prodW wUnif x * Real.exp (t * dotProduct (⇑u) ((matOfConfig x).mulVec (⇑v))) := by
            apply Finset.sum_le_sum
            intro x hx
            apply mul_le_mul_of_nonneg_left _ (prodW_pos wUnif_pos x).le
            apply Real.exp_le_exp.mpr
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            have h18 : 18 * (d : ℝ) = t * (6 * Real.sqrt (d : ℝ)) := by
              simp only [t]
              have := Real.mul_self_sqrt hd_pos.le
              nlinarith
            rw [h18]
            exact mul_le_mul_of_nonneg_left hx.le ht0
        _ ≤ ∑ x : Fin (d * r) → Bool × Bool,
              prodW wUnif x * Real.exp (t * dotProduct (⇑u) ((matOfConfig x).mulVec (⇑v))) := by
            apply Finset.sum_le_univ_sum_of_nonneg
            intro x
            exact mul_nonneg (prodW_pos wUnif_pos x).le (Real.exp_pos _).le
        _ ≤ Real.exp (t ^ 2) := hmgf
    calc prob wUnif S
        = Real.exp (-18 * (d : ℝ)) * (Real.exp (18 * (d : ℝ)) * prob wUnif S) := by
          rw [← mul_assoc, ← Real.exp_add]
          ring_nf
          simp
      _ ≤ Real.exp (-18 * (d : ℝ)) * Real.exp (9 * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos _).le
      _ = Real.exp (-9 * (d : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  set E := Finset.univ.filter fun x : Fin (d * r) → Bool × Bool =>
    12 * Real.sqrt (d : ℝ) < opNorm (matOfConfig x)
  have hsub : E ⊆ (Nd ×ˢ Nr).biUnion (fun uv =>
      Finset.univ.filter fun x : Fin (d * r) → Bool × Bool =>
        6 * Real.sqrt (d : ℝ) < dotProduct (⇑uv.1) ((matOfConfig x).mulVec (⇑uv.2))) := by
    intro x hx
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hno
    push Not at hno
    have hop := opNorm_le_two_mul_of_net (matOfConfig x) Nd Nr hNd_norm hNd_cov hNr_cov
      (fun u hu v hv => hno (u, v) ⟨hu, hv⟩)
    linarith
  have hunion : prob wUnif E ≤ ((Nd.card * Nr.card : ℕ) : ℝ) * Real.exp (-9 * (d : ℝ)) := by
    calc prob wUnif E
        ≤ prob wUnif ((Nd ×ˢ Nr).biUnion (fun uv =>
            Finset.univ.filter fun x : Fin (d * r) → Bool × Bool =>
              6 * Real.sqrt (d : ℝ) < dotProduct (⇑uv.1) ((matOfConfig x).mulVec (⇑uv.2)))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (prodW_pos wUnif_pos _).le)
      _ ≤ ∑ uv ∈ Nd ×ˢ Nr,
            prob wUnif (Finset.univ.filter fun x : Fin (d * r) → Bool × Bool =>
              6 * Real.sqrt (d : ℝ) < dotProduct (⇑uv.1) ((matOfConfig x).mulVec (⇑uv.2))) :=
          prob_biUnion_le wUnif_pos _ _
      _ ≤ ∑ _uv ∈ Nd ×ˢ Nr, Real.exp (-9 * (d : ℝ)) := by
          apply Finset.sum_le_sum
          intro uv huv
          rw [Finset.mem_product] at huv
          exact hsingle uv.1 huv.1 uv.2 huv.2
      _ = ((Nd.card * Nr.card : ℕ) : ℝ) * Real.exp (-9 * (d : ℝ)) := by
          simp [Finset.sum_const, Finset.card_product]
  have hcard_le : ((Nd.card * Nr.card : ℕ) : ℝ) ≤ (81 : ℝ) ^ d := by
    have h1 : Nd.card * Nr.card ≤ 9 ^ d * 9 ^ r := Nat.mul_le_mul hNd_card hNr_card
    have h2 : 9 ^ r ≤ 9 ^ d := Nat.pow_le_pow_right (by norm_num) hrd
    have h3 : 9 ^ d * 9 ^ r ≤ 9 ^ d * 9 ^ d := Nat.mul_le_mul_left _ h2
    have h4 : 9 ^ d * 9 ^ d = 81 ^ d := by rw [← mul_pow]; norm_num
    have h5 : Nd.card * Nr.card ≤ 81 ^ d := h1.trans (h3.trans_eq h4)
    exact_mod_cast h5
  have hexp9 : (81 : ℝ) * Real.exp (-9 : ℝ) ≤ 1 / 4 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have he9 : (512 : ℝ) ≤ Real.exp 9 := by
      have hpow : (2 : ℝ) ^ 9 ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) he1 9
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      exact hpow
    rw [Real.exp_neg]
    have hpos : (0 : ℝ) < Real.exp 9 := Real.exp_pos 9
    rw [show (81 : ℝ) * (Real.exp 9)⁻¹ = 81 / Real.exp 9 by ring]
    rw [div_le_iff₀ hpos]
    linarith
  have hd_ge1 : 1 ≤ d := lt_of_lt_of_le hr hrd
  have hpow_le : ((81 : ℝ) * Real.exp (-9 : ℝ)) ^ d ≤ 1 / 4 := by
    calc ((81 : ℝ) * Real.exp (-9 : ℝ)) ^ d
        ≤ (1 / 4 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hexp9 d
      _ ≤ (1 / 4 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd_ge1
      _ = 1 / 4 := pow_one _
  calc prob wUnif E
      ≤ ((Nd.card * Nr.card : ℕ) : ℝ) * Real.exp (-9 * (d : ℝ)) := hunion
    _ ≤ (81 : ℝ) ^ d * Real.exp (-9 * (d : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
    _ = ((81 : ℝ) * Real.exp (-9 : ℝ)) ^ d := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring
    _ ≤ 1 / 4 := hpow_le

/-! ### Step 4: Chebyshev Lower Bound on the Squared Frobenius Norm -/

private lemma sum_centered_sq {N : ℕ} (f : Bool × Bool → ℝ)
    (hmean : ∑ ω : Bool × Bool, wUnif ω * f ω = 0)
    (hvar : ∑ ω : Bool × Bool, wUnif ω * (f ω) ^ 2 = 4) :
    ∑ x : Fin N → Bool × Bool, prodW wUnif x * (∑ m : Fin N, f (x m)) ^ 2 = 4 * (N : ℝ) := by
  have hcoord : ∀ (m : Fin N) (g : Bool × Bool → ℝ),
      ∑ x : Fin N → Bool × Bool, prodW wUnif x * g (x m) =
        ∑ ω : Bool × Bool, wUnif ω * g ω := by
    intro m g
    let F : Fin N → Bool × Bool → ℝ := fun k ω => if k = m then wUnif ω * g ω else wUnif ω
    have hprod_sum : ∑ x : Fin N → Bool × Bool, ∏ k : Fin N, F k (x k) =
        ∏ k : Fin N, ∑ ω : Bool × Bool, F k ω := (Fintype.prod_sum F).symm
    have hlhs : ∀ x : Fin N → Bool × Bool, ∏ k : Fin N, F k (x k) = prodW wUnif x * g (x m) := by
      intro x
      simp only [F, prodW]
      rw [← Finset.mul_prod_erase Finset.univ (fun k => if k = m then wUnif (x k) * g (x k) else wUnif (x k)) (Finset.mem_univ m)]
      rw [← Finset.mul_prod_erase Finset.univ (fun k => wUnif (x k)) (Finset.mem_univ m)]
      simp only [↓reduceIte]
      have hcongr : ∏ k ∈ Finset.univ.erase m,
          (if k = m then wUnif (x k) * g (x k) else wUnif (x k)) =
          ∏ k ∈ Finset.univ.erase m, wUnif (x k) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        simp [(Finset.mem_erase.mp hk).1]
      rw [hcongr]
      ring
    have hrhs : ∏ k : Fin N, ∑ ω : Bool × Bool, F k ω = ∑ ω : Bool × Bool, wUnif ω * g ω := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k => ∑ ω : Bool × Bool, F k ω) (Finset.mem_univ m)]
      have hm : ∑ ω : Bool × Bool, F m ω = ∑ ω : Bool × Bool, wUnif ω * g ω := by simp [F]
      have hrest : ∏ k ∈ Finset.univ.erase m, ∑ ω : Bool × Bool, F k ω = 1 := by
        apply Finset.prod_eq_one
        intro k hk
        have hne : k ≠ m := (Finset.mem_erase.mp hk).1
        simp [F, hne, sum_wUnif]
      rw [hm, hrest, mul_one]
    simp_rw [hlhs] at hprod_sum
    rw [hprod_sum, hrhs]
  have hpair : ∀ (m₁ m₂ : Fin N), m₁ ≠ m₂ →
      ∑ x : Fin N → Bool × Bool, prodW wUnif x * (f (x m₁) * f (x m₂)) = 0 := by
    intro m₁ m₂ hne
    let F : Fin N → Bool × Bool → ℝ := fun k ω =>
      if k = m₁ then wUnif ω * f ω else if k = m₂ then wUnif ω * f ω else wUnif ω
    have hprod_sum : ∑ x : Fin N → Bool × Bool, ∏ k : Fin N, F k (x k) =
        ∏ k : Fin N, ∑ ω : Bool × Bool, F k ω := (Fintype.prod_sum F).symm
    have hlhs : ∀ x : Fin N → Bool × Bool,
        ∏ k : Fin N, F k (x k) = prodW wUnif x * (f (x m₁) * f (x m₂)) := by
      intro x
      simp only [F, prodW]
      rw [← Finset.mul_prod_erase Finset.univ (fun k => if k = m₁ then wUnif (x k) * f (x k) else if k = m₂ then wUnif (x k) * f (x k) else wUnif (x k)) (Finset.mem_univ m₁)]
      rw [← Finset.mul_prod_erase Finset.univ (fun k => wUnif (x k)) (Finset.mem_univ m₁)]
      have hm₂_mem : m₂ ∈ Finset.univ.erase m₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m₂⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase m₁) (fun k => if k = m₁ then wUnif (x k) * f (x k) else if k = m₂ then wUnif (x k) * f (x k) else wUnif (x k)) hm₂_mem]
      rw [← Finset.mul_prod_erase (Finset.univ.erase m₁) (fun k => wUnif (x k)) hm₂_mem]
      simp only [↓reduceIte, hne.symm]
      have hcongr : ∏ k ∈ (Finset.univ.erase m₁).erase m₂,
          (if k = m₁ then wUnif (x k) * f (x k) else if k = m₂ then wUnif (x k) * f (x k) else wUnif (x k)) =
          ∏ k ∈ (Finset.univ.erase m₁).erase m₂, wUnif (x k) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hk2 : k ≠ m₂ := (Finset.mem_erase.mp hk).1
        have hk1 : k ≠ m₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hk1, hk2]
      rw [hcongr]
      ring
    have hrhs : ∏ k : Fin N, ∑ ω : Bool × Bool, F k ω = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ m₁)
      simp [F, hmean]
    simp_rw [hlhs] at hprod_sum
    rw [hprod_sum, hrhs]
  have hexp : ∑ x : Fin N → Bool × Bool, prodW wUnif x * (∑ m : Fin N, f (x m)) ^ 2 =
      ∑ m₁ : Fin N, ∑ m₂ : Fin N,
        ∑ x : Fin N → Bool × Bool, prodW wUnif x * (f (x m₁) * f (x m₂)) := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun x _ => by ring
  rw [hexp]
  calc ∑ m₁ : Fin N, ∑ m₂ : Fin N,
          ∑ x : Fin N → Bool × Bool, prodW wUnif x * (f (x m₁) * f (x m₂))
      = ∑ m₁ : Fin N, (4 : ℝ) := by
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.sum_eq_single m₁]
        · simpa [sq] using (hcoord m₁ (fun ω => (f ω) ^ 2)).trans hvar
        · intro m₂ _ hne
          exact hpair m₁ m₂ hne.symm
        · intro h; exact absurd (Finset.mem_univ m₁) h
    _ = 4 * (N : ℝ) := by simp [mul_comm]

private lemma prob_frobenius_sq_le_quarter {d r : ℕ} (h16 : 16 ≤ d * r) :
    open Classical in
    prob wUnif (Finset.univ.filter fun x : Fin (d * r) → Bool × Bool =>
      ∑ i : Fin d, ∑ j : Fin r, (matOfConfig x i j) ^ 2 ≤ ((d * r : ℕ) : ℝ)) ≤ 1 / 4 := by
  classical
  let f : Bool × Bool → ℝ := fun ω => (pairVal ω) ^ 2 - 2
  have hmean : ∑ ω : Bool × Bool, wUnif ω * f ω = 0 := by
    simp [Fintype.sum_prod_type, wUnif, f, pairVal, signVal]
    norm_num
  have hvar : ∑ ω : Bool × Bool, wUnif ω * (f ω) ^ 2 = 4 := by
    simp [Fintype.sum_prod_type, wUnif, f, pairVal, signVal]
    norm_num
  have hsum_var := sum_centered_sq (N := d * r) f hmean hvar
  set S := Finset.univ.filter fun x : Fin (d * r) → Bool × Bool =>
    ∑ i : Fin d, ∑ j : Fin r, (matOfConfig x i j) ^ 2 ≤ ((d * r : ℕ) : ℝ)
  have hfrob_eq : ∀ x : Fin (d * r) → Bool × Bool,
      ∑ m : Fin (d * r), f (x m) =
        (∑ i : Fin d, ∑ j : Fin r, (matOfConfig x i j) ^ 2) - 2 * ((d * r : ℕ) : ℝ) := by
    intro x
    rw [← Fintype.sum_equiv finProdFinEquiv
      (fun p : Fin d × Fin r => f (x (finProdFinEquiv p)))
      (fun m => f (x m)) (fun p => by simp)]
    rw [Fintype.sum_prod_type]
    simp only [f, matOfConfig, Matrix.of_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hN_pos : (0 : ℝ) < ((d * r : ℕ) : ℝ) := by
    have : (0 : ℕ) < d * r := by omega
    exact Nat.cast_pos.mpr this
  have hmarkov : ((d * r : ℕ) : ℝ) ^ 2 * prob wUnif S ≤ 4 * ((d * r : ℕ) : ℝ) := by
    calc ((d * r : ℕ) : ℝ) ^ 2 * prob wUnif S
        = ∑ x ∈ S, prodW wUnif x * ((d * r : ℕ) : ℝ) ^ 2 := by
          rw [prob, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ x ∈ S, prodW wUnif x * (∑ m : Fin (d * r), f (x m)) ^ 2 := by
          apply Finset.sum_le_sum
          intro x hx
          apply mul_le_mul_of_nonneg_left _ (prodW_pos wUnif_pos x).le
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rw [hfrob_eq x]
          nlinarith
      _ ≤ ∑ x : Fin (d * r) → Bool × Bool, prodW wUnif x * (∑ m : Fin (d * r), f (x m)) ^ 2 := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro x
          exact mul_nonneg (prodW_pos wUnif_pos x).le (sq_nonneg _)
      _ = 4 * ((d * r : ℕ) : ℝ) := hsum_var
  have hN16 : (16 : ℝ) ≤ ((d * r : ℕ) : ℝ) := by exact_mod_cast h16
  have hstep : ((d * r : ℕ) : ℝ) * prob wUnif S ≤ 4 := by
    have : ((d * r : ℕ) : ℝ) * (((d * r : ℕ) : ℝ) * prob wUnif S) ≤ ((d * r : ℕ) : ℝ) * 4 := by
      linarith
    exact le_of_mul_le_mul_left this hN_pos
  have hprob_nn : 0 ≤ prob wUnif S := Finset.sum_nonneg fun x _ => (prodW_pos wUnif_pos x).le
  nlinarith

/-! ### Step 5: Putting Everything Together -/

private lemma main_proof : type_of% @OMA.S_mo_428252.main := by
  classical
  refine ⟨1 / 36864, 3, 24, by norm_num, by norm_num, by norm_num, ?_⟩
  intro d r hr hrd
  by_cases h16 : d * r < 16
  · have hprob_le1 :
        uniformProb (fun p : SignMatrix d r × SignMatrix d r =>
          traceNorm (rademacherMatrix p.1 + rademacherMatrix p.2) ≤
            (r : ℝ) * Real.sqrt (d : ℝ) / 24) ≤ 1 := by
      unfold uniformProb
      have hcard_pos : (0 : ℝ) < (Fintype.card (SignMatrix d r × SignMatrix d r) : ℝ) := by
        rw [card_pair_space]; positivity
      rw [div_le_one hcard_pos]
      exact_mod_cast Finset.card_le_univ _
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 36864 : ℝ) * (r : ℝ) * (d : ℝ)) := by
      have hrd_le : (r : ℝ) * (d : ℝ) ≤ 15 := by
        have : r * d ≤ 15 := by nlinarith
        exact_mod_cast this
      have harg : -(1 / 2 : ℝ) ≤ -(1 / 36864 : ℝ) * (r : ℝ) * (d : ℝ) := by linarith
      have hlin := Real.add_one_le_exp (-(1 / 2 : ℝ))
      have hmono := Real.exp_le_exp.mpr harg
      linarith
    linarith
  · push Not at h16
    rw [uniformProb_eq_prob]
    set A : Finset (Fin (d * r) → Bool × Bool) :=
      Finset.univ.filter fun x =>
        traceNorm (matOfConfig x) ≤ (r : ℝ) * Real.sqrt (d : ℝ) / 24
    have hA_eq :
        (Finset.univ.filter fun x : Fin (d * r) → Bool × Bool =>
          traceNorm (rademacherMatrix ((pairEquiv d r).symm x).1 +
            rademacherMatrix ((pairEquiv d r).symm x).2) ≤
              (r : ℝ) * Real.sqrt (d : ℝ) / 24) = A := by
      ext x
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      have h := matOfConfig_pairEquiv ((pairEquiv d r).symm x)
      rw [(pairEquiv d r).apply_symm_apply x] at h
      rw [h]
    rw [hA_eq]
    by_cases hA_empty : A = ∅
    · simp only [hA_empty, prob, Finset.sum_empty]
      positivity
    · have hA_nonempty : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA_empty
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hr hrd)
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
      set E1 := Finset.univ.filter fun x : Fin (d * r) → Bool × Bool =>
        12 * Real.sqrt (d : ℝ) < opNorm (matOfConfig x)
      set E2 := Finset.univ.filter fun x : Fin (d * r) → Bool × Bool =>
        ∑ i : Fin d, ∑ j : Fin r, (matOfConfig x i j) ^ 2 ≤ ((d * r : ℕ) : ℝ)
      set B := Finset.univ.filter fun x : Fin (d * r) → Bool × Bool =>
        (r : ℝ) * Real.sqrt (d : ℝ) / 12 < traceNorm (matOfConfig x)
      have hE1 : prob wUnif E1 ≤ 1 / 4 := prob_opNorm_gt_le_quarter hr hrd
      have hE2 : prob wUnif E2 ≤ 1 / 4 := prob_frobenius_sq_le_quarter h16
      have hcover : Finset.univ ⊆ B ∪ E1 ∪ E2 := by
        intro x _
        by_contra hnot
        simp only [Finset.mem_union, not_or, B, E1, E2, Finset.mem_filter, Finset.mem_univ,
          true_and, not_lt, not_le] at hnot
        obtain ⟨⟨hB_le, hE1_le⟩, hE2_gt⟩ := hnot
        have hfrob := frobenius_sq_le_opNorm_mul_traceNorm (matOfConfig x)
        have htr0 : 0 ≤ traceNorm (matOfConfig x) :=
          Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _
        have h1 : ((d * r : ℕ) : ℝ) < 12 * Real.sqrt (d : ℝ) * traceNorm (matOfConfig x) := by
          calc ((d * r : ℕ) : ℝ)
              < ∑ i : Fin d, ∑ j : Fin r, (matOfConfig x i j) ^ 2 := hE2_gt
            _ ≤ opNorm (matOfConfig x) * traceNorm (matOfConfig x) := hfrob
            _ ≤ 12 * Real.sqrt (d : ℝ) * traceNorm (matOfConfig x) :=
                mul_le_mul_of_nonneg_right hE1_le htr0
        have h2 : 12 * Real.sqrt (d : ℝ) * traceNorm (matOfConfig x) ≤
            12 * Real.sqrt (d : ℝ) * ((r : ℝ) * Real.sqrt (d : ℝ) / 12) :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
        have h3 : 12 * Real.sqrt (d : ℝ) * ((r : ℝ) * Real.sqrt (d : ℝ) / 12) =
            ((d * r : ℕ) : ℝ) := by
          push_cast
          have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
            Real.mul_self_sqrt hd_pos.le
          nlinarith
        linarith
      have hB_prob : (1 / 2 : ℝ) ≤ prob wUnif B := by
        have h1 : (1 : ℝ) ≤ prob wUnif (B ∪ E1 ∪ E2) := by
          rw [← sum_prodW sum_wUnif (d * r)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hcover
            (fun _ _ _ => (prodW_pos wUnif_pos _).le)
        have h2 : prob wUnif (B ∪ E1 ∪ E2) ≤ prob wUnif B + prob wUnif E1 + prob wUnif E2 := by
          have ha := prob_union_le wUnif_pos (B ∪ E1) E2
          have hb := prob_union_le wUnif_pos B E1
          linarith
        linarith
      have hdT_B : ∀ x ∈ B, Real.sqrt ((r : ℝ) * (d : ℝ)) / 96 ≤ dT x A := by
        intro x hxB
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hxB
        obtain ⟨U, hU_frob, hU_Z, hU_W⟩ := exists_dual_matrix (matOfConfig x)
        let α : Fin (d * r) → ℝ := fun m =>
          let idx := finProdFinEquiv.symm m
          |U idx.1 idx.2| / Real.sqrt (r : ℝ)
        have hα0 : ∀ m, 0 ≤ α m := fun m => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
        have hα2 : ∑ m : Fin (d * r), (α m) ^ 2 ≤ 1 := by
          have hsum : ∑ m : Fin (d * r), (α m) ^ 2 =
              (∑ i : Fin d, ∑ j : Fin r, (U i j) ^ 2) / (r : ℝ) := by
            rw [← Fintype.sum_equiv finProdFinEquiv
              (fun p : Fin d × Fin r => (|U p.1 p.2| / Real.sqrt (r : ℝ)) ^ 2)
              (fun m => (α m) ^ 2)
              (fun p => by dsimp only [α]; rw [Equiv.symm_apply_apply])]
            rw [Fintype.sum_prod_type]
            simp only [div_pow, sq_abs, Real.sq_sqrt hr_pos.le, ← Finset.sum_div]
          rw [hsum]
          exact (div_le_one hr_pos).mpr hU_frob
        have hmem : Real.sqrt ((r : ℝ) * (d : ℝ)) / 96 ∈ dTSet x A := by
          refine ⟨α, hα0, hα2, ?_⟩
          intro y hyA
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hyA
          have hdiff : (r : ℝ) * Real.sqrt (d : ℝ) / 24 ≤
              ∑ i : Fin d, ∑ j : Fin r, U i j * (matOfConfig x i j - matOfConfig y i j) := by
            have hW := hU_W (matOfConfig y)
            have hsub_sum : ∑ i : Fin d, ∑ j : Fin r,
                U i j * (matOfConfig x i j - matOfConfig y i j) =
                (∑ i : Fin d, ∑ j : Fin r, U i j * matOfConfig x i j) -
                (∑ i : Fin d, ∑ j : Fin r, U i j * matOfConfig y i j) := by
              simp only [mul_sub, Finset.sum_sub_distrib]
            rw [hsub_sum, hU_Z]
            linarith
          have hbound_sum : ∑ i : Fin d, ∑ j : Fin r,
              U i j * (matOfConfig x i j - matOfConfig y i j) ≤
              4 * Real.sqrt (r : ℝ) *
                ∑ m ∈ Finset.univ.filter (fun m => x m ≠ y m), α m := by
            have h1 : ∑ i : Fin d, ∑ j : Fin r,
                U i j * (matOfConfig x i j - matOfConfig y i j) =
                ∑ m : Fin (d * r),
                  U (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2 *
                    (pairVal (x m) - pairVal (y m)) := by
              rw [← Fintype.sum_equiv finProdFinEquiv
                (fun p : Fin d × Fin r => U p.1 p.2 * (matOfConfig x p.1 p.2 - matOfConfig y p.1 p.2))
                (fun m => U (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2 *
                  (pairVal (x m) - pairVal (y m)))
                (fun p => by simp only [matOfConfig, Matrix.of_apply, Equiv.symm_apply_apply])]
              exact (Fintype.sum_prod_type
                (fun p : Fin d × Fin r => U p.1 p.2 * (matOfConfig x p.1 p.2 - matOfConfig y p.1 p.2))).symm
            rw [h1, Finset.mul_sum, Finset.sum_filter]
            apply Finset.sum_le_sum
            intro m _
            by_cases hm : x m = y m
            · simp [hm]
            · simp only [hm, ne_eq, not_false_eq_true, ↓reduceIte, α]
              have hpair_diff : |pairVal (x m) - pairVal (y m)| ≤ 4 := by
                have hle2 : ∀ ω : Bool × Bool, |pairVal ω| ≤ 2 := by
                  intro ⟨b1, b2⟩
                  cases b1 <;> cases b2 <;> norm_num [pairVal, signVal]
                calc |pairVal (x m) - pairVal (y m)|
                    ≤ |pairVal (x m)| + |pairVal (y m)| := abs_sub _ _
                  _ ≤ 2 + 2 := add_le_add (hle2 _) (hle2 _)
                  _ = 4 := by norm_num
              have hsqr : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
              calc U (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2 *
                    (pairVal (x m) - pairVal (y m))
                  ≤ |U (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2 *
                      (pairVal (x m) - pairVal (y m))| := le_abs_self _
                _ = |U (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2| *
                      |pairVal (x m) - pairVal (y m)| := abs_mul _ _
                _ ≤ |U (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2| * 4 :=
                    mul_le_mul_of_nonneg_left hpair_diff (abs_nonneg _)
                _ = 4 * Real.sqrt (r : ℝ) *
                      (|U (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2| /
                        Real.sqrt (r : ℝ)) := by field_simp
          have h4r_pos : (0 : ℝ) < 4 * Real.sqrt (r : ℝ) := by positivity
          have hdiv : (r : ℝ) * Real.sqrt (d : ℝ) / 24 / (4 * Real.sqrt (r : ℝ)) =
              Real.sqrt ((r : ℝ) * (d : ℝ)) / 96 := by
            rw [Real.sqrt_mul hr_pos.le]
            have hsr : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) :=
              Real.mul_self_sqrt hr_pos.le
            have hne : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
            field_simp
            nlinarith
          rw [← hdiv, div_le_iff₀ h4r_pos]
          linarith
        exact le_dT_of_mem hA_nonempty hmem
      have htal := talagrand_inequality wUnif wUnif_pos sum_wUnif (d * r) A hA_nonempty
      have hlower : (1 / 2 : ℝ) * Real.exp ((r : ℝ) * (d : ℝ) / 36864) ≤ (prob wUnif A)⁻¹ := by
        calc (1 / 2 : ℝ) * Real.exp ((r : ℝ) * (d : ℝ) / 36864)
            ≤ prob wUnif B * Real.exp ((r : ℝ) * (d : ℝ) / 36864) :=
              mul_le_mul_of_nonneg_right hB_prob (Real.exp_pos _).le
          _ = ∑ x ∈ B, prodW wUnif x * Real.exp ((r : ℝ) * (d : ℝ) / 36864) := by
              rw [prob, Finset.sum_mul]
          _ ≤ ∑ x ∈ B, prodW wUnif x * Real.exp ((dT x A) ^ 2 / 4) := by
              apply Finset.sum_le_sum
              intro x hxB
              apply mul_le_mul_of_nonneg_left _ (prodW_pos wUnif_pos x).le
              apply Real.exp_le_exp.mpr
              have hdt := hdT_B x hxB
              have hsq : (Real.sqrt ((r : ℝ) * (d : ℝ)) / 96) ^ 2 ≤ (dT x A) ^ 2 := by
                nlinarith [Real.sqrt_nonneg ((r : ℝ) * (d : ℝ))]
              rw [div_pow, Real.sq_sqrt (by positivity)] at hsq
              linarith
          _ ≤ ∑ x : Fin (d * r) → Bool × Bool, prodW wUnif x * Real.exp ((dT x A) ^ 2 / 4) := by
              apply Finset.sum_le_univ_sum_of_nonneg
              intro x
              exact mul_nonneg (prodW_pos wUnif_pos x).le (Real.exp_pos _).le
          _ ≤ (prob wUnif A)⁻¹ := htal
      have hprobA_pos : 0 < prob wUnif A := prob_pos wUnif_pos hA_nonempty
      have h1 : prob wUnif A * ((1 / 2 : ℝ) * Real.exp ((r : ℝ) * (d : ℝ) / 36864)) ≤ 1 := by
        calc prob wUnif A * ((1 / 2 : ℝ) * Real.exp ((r : ℝ) * (d : ℝ) / 36864))
            ≤ prob wUnif A * (prob wUnif A)⁻¹ :=
              mul_le_mul_of_nonneg_left hlower hprobA_pos.le
          _ = 1 := mul_inv_cancel₀ hprobA_pos.ne'
      have h2 : prob wUnif A ≤ 2 * Real.exp (-(1 / 36864 : ℝ) * (r : ℝ) * (d : ℝ)) := by
        have hexp_pos : (0 : ℝ) < Real.exp ((r : ℝ) * (d : ℝ) / 36864) := Real.exp_pos _
        have hneg : Real.exp (-(1 / 36864 : ℝ) * (r : ℝ) * (d : ℝ)) =
            (Real.exp ((r : ℝ) * (d : ℝ) / 36864))⁻¹ := by
          rw [← Real.exp_neg]
          congr 1
          ring
        rw [hneg]
        have hmul := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hexp_pos.le)
        have hne : Real.exp ((r : ℝ) * (d : ℝ) / 36864) ≠ 0 := hexp_pos.ne'
        have hlhs : prob wUnif A * ((1 / 2 : ℝ) * Real.exp ((r : ℝ) * (d : ℝ) / 36864)) *
            (Real.exp ((r : ℝ) * (d : ℝ) / 36864))⁻¹ = prob wUnif A / 2 := by
          field_simp
        rw [hlhs, one_mul] at hmul
        linarith
      linarith [Real.exp_pos (-(1 / 36864 : ℝ) * (r : ℝ) * (d : ℝ))]

end Proof_mo_428252

theorem OMA.solution : type_of% @OMA.S_mo_428252.main :=
  Proof_mo_428252.main_proof
