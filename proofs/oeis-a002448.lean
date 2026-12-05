import OMAStatements.S_oeis_a002448
import Mathlib

namespace OMA.Proof_oeis_a002448

open OMA.S_oeis_a002448 MeasureTheory Filter Topology Real

private def sgn (n : ℤ) : ℝ := if Even n then 1 else -1

private lemma sgn_add (m n : ℤ) : sgn (m + n) = sgn m * sgn n := by
  by_cases hm : Even m <;> by_cases hn : Even n <;> simp [sgn, Int.even_add, hm, hn]

private lemma sgn_sub (m n : ℤ) : sgn (m - n) = sgn m * sgn n := by
  by_cases hm : Even m <;> by_cases hn : Even n <;> simp [sgn, Int.even_sub, hm, hn]

private lemma sgn_neg (n : ℤ) : sgn (-n) = sgn n := by
  simp [sgn]

private lemma sgn_natCast (n : ℕ) : sgn (n : ℤ) = (-1 : ℝ) ^ n := by
  by_cases h : Even n
  · rw [sgn, if_pos (by exact_mod_cast h), h.neg_one_pow]
  · have ho : Odd n := Nat.not_even_iff_odd.mp h
    rw [sgn, if_neg (by exact_mod_cast h), ho.neg_one_pow]

private lemma abs_sgn (n : ℤ) : |sgn n| = 1 := by
  by_cases h : Even n <;> simp [sgn, h]

private lemma tsum_int_even_split {f : ℤ → ℝ} (hf : Summable f) (heven : ∀ n : ℤ, f (-n) = f n) :
    (∑' n : ℤ, f n) = f 0 + 2 * ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
  rw [tsum_int_eq_zero_add_tsum_pnat hf]
  let e : ℕ ≃ ℕ+ :=
    { toFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
      invFun := fun p => p.1 - 1
      left_inv := fun n => by simp
      right_inv := fun p => Subtype.ext (Nat.sub_add_cancel p.2) }
  have h1 : (∑' p : ℕ+, f (p : ℤ)) = ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) :=
    (e.tsum_eq (fun p : ℕ+ => f (p : ℤ))).symm
  have h2 : (∑' p : ℕ+, f (-(p : ℤ))) = ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
    have : (fun p : ℕ+ => f (-(p : ℤ))) = fun p : ℕ+ => f (p : ℤ) := funext fun p => heven p
    rw [this, h1]
  rw [h1, h2]
  ring

private noncomputable def T3 (t : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-t * (n : ℝ) ^ 2)

private noncomputable def T4 (t : ℝ) : ℝ := ∑' n : ℤ, sgn n * Real.exp (-t * (n : ℝ) ^ 2)

private noncomputable def T2 (t : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-t * ((n : ℝ) + 1 / 2) ^ 2)

private lemma summable_exp_neg_nat_sq {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => Real.exp (-t * (n : ℝ) ^ 2)) := by
  have hgeom : Summable (fun n : ℕ => (Real.exp (-t)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun n => ?_) hgeom
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases n with _ | m
    · simp
    · have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
  nlinarith

private lemma summable_T3 {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => Real.exp (-t * (n : ℝ) ^ 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa using summable_exp_neg_nat_sq ht
  · simpa using summable_exp_neg_nat_sq ht

private lemma summable_T4 {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => sgn n * Real.exp (-t * (n : ℝ) ^ 2)) := by
  refine Summable.of_norm_bounded (summable_T3 ht) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_sgn, one_mul, abs_of_pos (Real.exp_pos _)]

private lemma summable_T2 {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => Real.exp (-t * ((n : ℝ) + 1 / 2) ^ 2)) := by
  have hgeom : Summable (fun n : ℕ => Real.exp (t / 4) * (Real.exp (-t / 2)) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun n => ?_) hgeom
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast
    nlinarith [mul_nonneg ht.le (sq_nonneg (n : ℝ)), mul_nonneg ht.le hn]
  · refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun n => ?_) hgeom
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    rcases n with _ | m
    · push_cast; linarith
    · have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      push_cast
      nlinarith [mul_nonneg ht.le (sq_nonneg (m : ℝ)), mul_nonneg ht.le hm]

private lemma T3_pos {t : ℝ} (ht : 0 < t) : 0 < T3 t := by
  have h0 : (0 : ℝ) < Real.exp (-t * ((0 : ℤ) : ℝ) ^ 2) := Real.exp_pos _
  have hle : Real.exp (-t * ((0 : ℤ) : ℝ) ^ 2) ≤ T3 t :=
    (summable_T3 ht).le_tsum 0 (fun _ _ => Real.exp_nonneg _)
  linarith

private lemma T2_pos {t : ℝ} (ht : 0 < t) : 0 < T2 t := by
  have h0 : (0 : ℝ) < Real.exp (-t * (((0 : ℤ) : ℝ) + 1 / 2) ^ 2) := Real.exp_pos _
  have hle : Real.exp (-t * (((0 : ℤ) : ℝ) + 1 / 2) ^ 2) ≤ T2 t :=
    (summable_T2 ht).le_tsum 0 (fun _ _ => Real.exp_nonneg _)
  linarith

private lemma T4_le_T3 {t : ℝ} (ht : 0 < t) : T4 t ≤ T3 t := by
  refine (summable_T4 ht).tsum_le_tsum (fun n => ?_) (summable_T3 ht)
  have h1 : sgn n ≤ 1 := by by_cases h : Even n <;> simp [sgn, h]
  nlinarith [Real.exp_pos (-t * (n : ℝ) ^ 2)]

private lemma T4_eq_jacobi_T2 {t : ℝ} (ht : 0 < t) :
    T4 t = Real.sqrt (Real.pi / t) * T2 (Real.pi ^ 2 / t) := by
  have hfe := jacobiTheta₂_functional_equation (1 / 2 : ℂ) (Complex.I * ((t / Real.pi : ℝ) : ℂ))
  have hlhs : jacobiTheta₂ (1 / 2 : ℂ) (Complex.I * ((t / Real.pi : ℝ) : ℂ)) = (T4 t : ℂ) := by
    unfold T4
    rw [jacobiTheta₂, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    unfold jacobiTheta₂_term
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 / 2 : ℂ) +
        (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (Complex.I * ((t / Real.pi : ℝ) : ℂ)) =
        (n : ℂ) * (Real.pi * Complex.I) + ((-t * (n : ℝ) ^ 2 : ℝ) : ℂ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hpi]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    have hs : (-1 : ℂ) ^ n = (sgn n : ℂ) := by
      by_cases h : Even n
      · obtain ⟨k, rfl⟩ := h
        rw [sgn, if_pos ⟨k, rfl⟩, Complex.ofReal_one]
        rw [show k + k = 2 * k by ring, zpow_mul]
        norm_num
      · obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.mp h
        rw [sgn, if_neg (Int.not_even_iff_odd.mpr ⟨k, rfl⟩), Complex.ofReal_neg, Complex.ofReal_one]
        rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
        norm_num
    rw [hs, Complex.ofReal_mul]
  have hcoeff :
      (1 : ℂ) / (-Complex.I * (Complex.I * ((t / Real.pi : ℝ) : ℂ))) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (Real.pi / t) : ℝ) : ℂ) := by
    have hmul : -Complex.I * (Complex.I * ((t / Real.pi : ℝ) : ℂ)) = ((t / Real.pi : ℝ) : ℂ) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hmul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (le_of_lt (div_pos ht Real.pi_pos)),
      ← Complex.ofReal_one, ← Complex.ofReal_div]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (le_of_lt Real.pi_pos), Real.sqrt_div (le_of_lt ht)]
    field_simp
  have hrhs :
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) ^ 2 / (Complex.I * ((t / Real.pi : ℝ) : ℂ))) *
        jacobiTheta₂ ((1 / 2 : ℂ) / (Complex.I * ((t / Real.pi : ℝ) : ℂ)))
          (-1 / (Complex.I * ((t / Real.pi : ℝ) : ℂ))) =
        (T2 (Real.pi ^ 2 / t) : ℂ) := by
    rw [jacobiTheta₂, ← tsum_mul_left]
    have hshift : T2 (Real.pi ^ 2 / t) =
        ∑' n : ℤ, Real.exp (-(Real.pi ^ 2 / t) * (-(n : ℝ) + 1 / 2) ^ 2) := by
      unfold T2
      exact (Equiv.neg ℤ).tsum_eq (fun m => Real.exp (-(Real.pi ^ 2 / t) * ((m : ℝ) + 1 / 2) ^ 2))
        |>.symm.trans (tsum_congr fun m => by simp)
    rw [hshift, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    unfold jacobiTheta₂_term
    rw [← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    push_cast
    field_simp [hpi, htC, hI]
    ring_nf
  rw [hlhs, hcoeff, mul_assoc, hrhs, ← Complex.ofReal_mul] at hfe
  exact Complex.ofReal_injective hfe

private lemma T4_pos {t : ℝ} (ht : 0 < t) : 0 < T4 t := by
  rw [T4_eq_jacobi_T2 ht]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos ht))
    (T2_pos (div_pos (sq_pos_of_pos Real.pi_pos) ht))

private lemma T4_pi_eq_T2_pi : T4 Real.pi = T2 Real.pi := by
  have h := T4_eq_jacobi_T2 Real.pi_pos
  rw [div_self Real.pi_ne_zero, Real.sqrt_one, one_mul,
    show Real.pi ^ 2 / Real.pi = Real.pi by field_simp] at h
  exact h

private lemma tsum_sum_split {α β : Type*} {g : α ⊕ β → ℝ} (hg : Summable g) :
    (∑' x : α ⊕ β, g x) = (∑' a : α, g (Sum.inl a)) + (∑' b : β, g (Sum.inr b)) := by
  let f₁ : α ⊕ β → ℝ := Sum.elim (fun a => g (Sum.inl a)) (fun _ => 0)
  let f₂ : α ⊕ β → ℝ := Sum.elim (fun _ => 0) (fun b => g (Sum.inr b))
  have hsum_eq : g = fun x => f₁ x + f₂ x := by
    ext x; cases x <;> simp [f₁, f₂]
  have hf₁ : Summable f₁ := by
    refine Summable.of_norm_bounded hg.norm fun x => ?_
    cases x <;> simp [f₁]
  have hf₂ : Summable f₂ := by
    refine Summable.of_norm_bounded hg.norm fun x => ?_
    cases x <;> simp [f₂]
  have h1 : (∑' x : α ⊕ β, f₁ x) = ∑' a : α, g (Sum.inl a) := by
    refine tsum_eq_tsum_of_ne_zero_bij (i := fun a : Function.support (fun a => g (Sum.inl a)) => Sum.inl a.1)
      ?_ ?_ ?_
    · intro a b hab; exact Subtype.ext (Sum.inl.inj hab)
    · rintro (a | b) hx
      · exact ⟨⟨a, hx⟩, rfl⟩
      · exact absurd rfl hx
    · intro a; rfl
  have h2 : (∑' x : α ⊕ β, f₂ x) = ∑' b : β, g (Sum.inr b) := by
    refine tsum_eq_tsum_of_ne_zero_bij (i := fun b : Function.support (fun b => g (Sum.inr b)) => Sum.inr b.1)
      ?_ ?_ ?_
    · intro a b hab; exact Subtype.ext (Sum.inr.inj hab)
    · rintro (a | b) hx
      · exact absurd rfl hx
      · exact ⟨⟨b, hx⟩, rfl⟩
    · intro b; rfl
  conv_lhs => rw [hsum_eq]
  rw [hf₁.tsum_add hf₂, h1, h2]

private lemma tsum_int_prod_even_odd {f : ℤ × ℤ → ℝ} (hf : Summable f) :
    (∑' p : ℤ × ℤ, f p) =
      (∑' q : ℤ × ℤ, f (q.1 + q.2, q.1 - q.2)) +
      (∑' q : ℤ × ℤ, f (q.1 + q.2 + 1, q.1 - q.2)) := by
  let e : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ :=
    { toFun := Sum.elim (fun q => (q.1 + q.2, q.1 - q.2)) (fun q => (q.1 + q.2 + 1, q.1 - q.2))
      invFun := fun p =>
        if Even (p.1 + p.2) then
          Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
        else
          Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
      left_inv := by
        rintro (⟨u, v⟩ | ⟨u, v⟩)
        · have hev : Even ((u + v) + (u - v)) := ⟨u, by ring⟩
          dsimp only [Sum.elim_inl]
          rw [if_pos hev]
          congr 1; exact Prod.ext (by omega) (by omega)
        · have hodd : ¬ Even ((u + v + 1) + (u - v)) := by
            intro ⟨k, hk⟩; omega
          dsimp only [Sum.elim_inr]
          rw [if_neg hodd]
          congr 1; exact Prod.ext (by omega) (by omega)
      right_inv := by
        rintro ⟨m, n⟩
        by_cases h : Even (m + n)
        · simp only [if_pos h, Sum.elim_inl]
          obtain ⟨k, hk⟩ := h
          exact Prod.ext (by omega) (by omega)
        · simp only [if_neg h, Sum.elim_inr]
          obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp h
          exact Prod.ext (by omega) (by omega) }
  have h1 : (∑' p : ℤ × ℤ, f p) = ∑' x : (ℤ × ℤ) ⊕ (ℤ × ℤ), f (e x) :=
    (e.tsum_eq f).symm
  have hsum : Summable (fun x => f (e x)) := hf.comp_injective e.injective
  rw [h1, tsum_sum_split hsum]
  rfl

private lemma T3_sq_add_T4_sq {t : ℝ} (ht : 0 < t) :
    T3 t ^ 2 + T4 t ^ 2 = 2 * T3 (2 * t) ^ 2 := by
  have h3 := summable_T3 ht
  have h4 := summable_T4 ht
  have h3p : Summable (fun p : ℤ × ℤ => Real.exp (-t * (p.1 : ℝ) ^ 2) * Real.exp (-t * (p.2 : ℝ) ^ 2)) :=
    h3.mul_of_nonneg h3 (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  have h4p : Summable (fun p : ℤ × ℤ =>
      (sgn p.1 * Real.exp (-t * (p.1 : ℝ) ^ 2)) * (sgn p.2 * Real.exp (-t * (p.2 : ℝ) ^ 2))) := by
    refine Summable.of_norm_bounded h3p (fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_sgn, abs_sgn, one_mul, one_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  unfold T3 T4
  rw [sq, sq, h3.tsum_mul_tsum h3 h3p, h4.tsum_mul_tsum h4 h4p, ← h3p.tsum_add h4p]
  have hcomb : (fun p : ℤ × ℤ =>
      Real.exp (-t * (p.1 : ℝ) ^ 2) * Real.exp (-t * (p.2 : ℝ) ^ 2) +
      (sgn p.1 * Real.exp (-t * (p.1 : ℝ) ^ 2)) * (sgn p.2 * Real.exp (-t * (p.2 : ℝ) ^ 2))) =
      fun p : ℤ × ℤ => (1 + sgn (p.1 + p.2)) * Real.exp (-t * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
    ext p
    rw [sgn_add, mul_add, Real.exp_add]
    ring
  have hf : Summable (fun p : ℤ × ℤ =>
      (1 + sgn (p.1 + p.2)) * Real.exp (-t * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) := by
    rw [← hcomb]; exact h3p.add h4p
  rw [hcomb, tsum_int_prod_even_odd hf]
  have hodd_zero : (∑' q : ℤ × ℤ,
      (1 + sgn ((q.1 + q.2 + 1) + (q.1 - q.2))) *
        Real.exp (-t * (((q.1 + q.2 + 1 : ℤ) : ℝ) ^ 2 + ((q.1 - q.2 : ℤ) : ℝ) ^ 2))) = 0 := by
    have hfun : (fun q : ℤ × ℤ =>
        (1 + sgn ((q.1 + q.2 + 1) + (q.1 - q.2))) *
          Real.exp (-t * (((q.1 + q.2 + 1 : ℤ) : ℝ) ^ 2 + ((q.1 - q.2 : ℤ) : ℝ) ^ 2))) =
        fun _ => (0 : ℝ) := by
      ext q
      have hno : ¬ Even ((q.1 + q.2 + 1) + (q.1 - q.2)) := by intro ⟨k, hk⟩; omega
      simp [sgn, hno]
    rw [hfun, tsum_zero]
  rw [hodd_zero, add_zero]
  have h2t : 0 < 2 * t := by linarith
  have h3_2 := summable_T3 h2t
  have h3_2p : Summable (fun q : ℤ × ℤ =>
      Real.exp (-(2 * t) * (q.1 : ℝ) ^ 2) * Real.exp (-(2 * t) * (q.2 : ℝ) ^ 2)) :=
    h3_2.mul_of_nonneg h3_2 (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  rw [sq, h3_2.tsum_mul_tsum h3_2 h3_2p, ← tsum_mul_left]
  refine tsum_congr fun q => ?_
  have hev : Even ((q.1 + q.2) + (q.1 - q.2)) := ⟨q.1, by ring⟩
  rw [sgn, if_pos hev, ← Real.exp_add]
  norm_num
  congr 2
  push_cast; ring

private lemma T3_sq_sub_T4_sq {t : ℝ} (ht : 0 < t) :
    T3 t ^ 2 - T4 t ^ 2 = 2 * T2 (2 * t) ^ 2 := by
  have h3 := summable_T3 ht
  have h4 := summable_T4 ht
  have h3p : Summable (fun p : ℤ × ℤ => Real.exp (-t * (p.1 : ℝ) ^ 2) * Real.exp (-t * (p.2 : ℝ) ^ 2)) :=
    h3.mul_of_nonneg h3 (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  have h4p : Summable (fun p : ℤ × ℤ =>
      (sgn p.1 * Real.exp (-t * (p.1 : ℝ) ^ 2)) * (sgn p.2 * Real.exp (-t * (p.2 : ℝ) ^ 2))) := by
    refine Summable.of_norm_bounded h3p (fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_sgn, abs_sgn, one_mul, one_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  unfold T3 T4 T2
  rw [sq, sq, h3.tsum_mul_tsum h3 h3p, h4.tsum_mul_tsum h4 h4p, ← h3p.tsum_sub h4p]
  have hcomb : (fun p : ℤ × ℤ =>
      Real.exp (-t * (p.1 : ℝ) ^ 2) * Real.exp (-t * (p.2 : ℝ) ^ 2) -
      (sgn p.1 * Real.exp (-t * (p.1 : ℝ) ^ 2)) * (sgn p.2 * Real.exp (-t * (p.2 : ℝ) ^ 2))) =
      fun p : ℤ × ℤ => (1 - sgn (p.1 + p.2)) * Real.exp (-t * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
    ext p
    rw [sgn_add, mul_add, Real.exp_add]
    ring
  have hf : Summable (fun p : ℤ × ℤ =>
      (1 - sgn (p.1 + p.2)) * Real.exp (-t * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) := by
    rw [← hcomb]; exact h3p.sub h4p
  rw [hcomb, tsum_int_prod_even_odd hf]
  have hev_zero : (∑' q : ℤ × ℤ,
      (1 - sgn ((q.1 + q.2) + (q.1 - q.2))) *
        Real.exp (-t * (((q.1 + q.2 : ℤ) : ℝ) ^ 2 + ((q.1 - q.2 : ℤ) : ℝ) ^ 2))) = 0 := by
    have hfun : (fun q : ℤ × ℤ =>
        (1 - sgn ((q.1 + q.2) + (q.1 - q.2))) *
          Real.exp (-t * (((q.1 + q.2 : ℤ) : ℝ) ^ 2 + ((q.1 - q.2 : ℤ) : ℝ) ^ 2))) =
        fun _ => (0 : ℝ) := by
      ext q
      have hev : Even ((q.1 + q.2) + (q.1 - q.2)) := ⟨q.1, by ring⟩
      simp [sgn, hev]
    rw [hfun, tsum_zero]
  rw [hev_zero, zero_add]
  have h2t : 0 < 2 * t := by linarith
  have h2_2 := summable_T2 h2t
  have h2_2p : Summable (fun q : ℤ × ℤ =>
      Real.exp (-(2 * t) * ((q.1 : ℝ) + 1 / 2) ^ 2) * Real.exp (-(2 * t) * ((q.2 : ℝ) + 1 / 2) ^ 2)) :=
    h2_2.mul_of_nonneg h2_2 (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  rw [sq, h2_2.tsum_mul_tsum h2_2 h2_2p, ← tsum_mul_left]
  refine tsum_congr fun q => ?_
  have hno : ¬ Even ((q.1 + q.2 + 1) + (q.1 - q.2)) := by intro ⟨k, hk⟩; omega
  rw [sgn, if_neg hno, ← Real.exp_add]
  norm_num
  congr 2
  push_cast; ring

private lemma T3_mul_T4 {t : ℝ} (ht : 0 < t) :
    T3 t * T4 t = T4 (2 * t) ^ 2 := by
  have h3 := summable_T3 ht
  have h4 := summable_T4 ht
  have h3p : Summable (fun p : ℤ × ℤ => Real.exp (-t * (p.1 : ℝ) ^ 2) * Real.exp (-t * (p.2 : ℝ) ^ 2)) :=
    h3.mul_of_nonneg h3 (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  have h34 : Summable (fun p : ℤ × ℤ =>
      Real.exp (-t * (p.1 : ℝ) ^ 2) * (sgn p.2 * Real.exp (-t * (p.2 : ℝ) ^ 2))) := by
    refine Summable.of_norm_bounded h3p (fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_sgn, one_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have h43 : Summable (fun p : ℤ × ℤ =>
      (sgn p.1 * Real.exp (-t * (p.1 : ℝ) ^ 2)) * Real.exp (-t * (p.2 : ℝ) ^ 2)) := by
    refine Summable.of_norm_bounded h3p (fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_sgn, one_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have h1 : T3 t * T4 t = ∑' p : ℤ × ℤ,
      Real.exp (-t * (p.1 : ℝ) ^ 2) * (sgn p.2 * Real.exp (-t * (p.2 : ℝ) ^ 2)) :=
    h3.tsum_mul_tsum h4 h34
  have h2 : T4 t * T3 t = ∑' p : ℤ × ℤ,
      (sgn p.1 * Real.exp (-t * (p.1 : ℝ) ^ 2)) * Real.exp (-t * (p.2 : ℝ) ^ 2) :=
    h4.tsum_mul_tsum h3 h43
  have hsum : T3 t * T4 t + T4 t * T3 t = ∑' p : ℤ × ℤ,
      (sgn p.1 + sgn p.2) * Real.exp (-t * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
    rw [h1, h2, ← h34.tsum_add h43]
    refine tsum_congr fun p => ?_
    rw [mul_add, Real.exp_add]; ring
  have havg : 2 * (T3 t * T4 t) = ∑' p : ℤ × ℤ,
      (sgn p.1 + sgn p.2) * Real.exp (-t * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
    linarith
  have hf : Summable (fun p : ℤ × ℤ =>
      (sgn p.1 + sgn p.2) * Real.exp (-t * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) := by
    have heq : (fun p : ℤ × ℤ =>
        Real.exp (-t * (p.1 : ℝ) ^ 2) * (sgn p.2 * Real.exp (-t * (p.2 : ℝ) ^ 2)) +
        (sgn p.1 * Real.exp (-t * (p.1 : ℝ) ^ 2)) * Real.exp (-t * (p.2 : ℝ) ^ 2)) =
        fun p : ℤ × ℤ => (sgn p.1 + sgn p.2) * Real.exp (-t * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
      ext p; rw [mul_add, Real.exp_add]; ring
    rw [← heq]; exact h34.add h43
  rw [tsum_int_prod_even_odd hf] at havg
  have hodd_zero : (∑' q : ℤ × ℤ,
      (sgn (q.1 + q.2 + 1) + sgn (q.1 - q.2)) *
        Real.exp (-t * (((q.1 + q.2 + 1 : ℤ) : ℝ) ^ 2 + ((q.1 - q.2 : ℤ) : ℝ) ^ 2))) = 0 := by
    have hfun : (fun q : ℤ × ℤ =>
        (sgn (q.1 + q.2 + 1) + sgn (q.1 - q.2)) *
          Real.exp (-t * (((q.1 + q.2 + 1 : ℤ) : ℝ) ^ 2 + ((q.1 - q.2 : ℤ) : ℝ) ^ 2))) =
        fun _ => (0 : ℝ) := by
      ext q
      have hs : sgn (q.1 + q.2 + 1) = -sgn (q.1 - q.2) := by
        rw [show q.1 + q.2 + 1 = (q.1 - q.2) + (2 * q.2 + 1) by ring, sgn_add]
        have h1 : sgn (2 * q.2 + 1) = -1 := by
          rw [sgn, if_neg (by intro ⟨k, hk⟩; omega)]
        rw [h1]; ring
      simp [hs]
    rw [hfun, tsum_zero]
  rw [hodd_zero, add_zero] at havg
  have h2t : 0 < 2 * t := by linarith
  have h4_2 := summable_T4 h2t
  have h3_2 := summable_T3 h2t
  have h3_2p : Summable (fun q : ℤ × ℤ =>
      Real.exp (-(2 * t) * (q.1 : ℝ) ^ 2) * Real.exp (-(2 * t) * (q.2 : ℝ) ^ 2)) :=
    h3_2.mul_of_nonneg h3_2 (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  have h4_2p : Summable (fun q : ℤ × ℤ =>
      (sgn q.1 * Real.exp (-(2 * t) * (q.1 : ℝ) ^ 2)) *
      (sgn q.2 * Real.exp (-(2 * t) * (q.2 : ℝ) ^ 2))) := by
    refine Summable.of_norm_bounded h3_2p (fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_sgn, abs_sgn, one_mul, one_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have hrhs : 2 * T4 (2 * t) ^ 2 = ∑' q : ℤ × ℤ,
      (sgn (q.1 + q.2) + sgn (q.1 - q.2)) *
        Real.exp (-t * (((q.1 + q.2 : ℤ) : ℝ) ^ 2 + ((q.1 - q.2 : ℤ) : ℝ) ^ 2)) := by
    unfold T4
    rw [sq, h4_2.tsum_mul_tsum h4_2 h4_2p, ← tsum_mul_left]
    refine tsum_congr fun q => ?_
    rw [sgn_add, sgn_sub]
    have hmul : (sgn q.1 * Real.exp (-(2 * t) * (q.1 : ℝ) ^ 2)) *
        (sgn q.2 * Real.exp (-(2 * t) * (q.2 : ℝ) ^ 2)) =
        (sgn q.1 * sgn q.2) * Real.exp (-(2 * t) * (q.1 : ℝ) ^ 2 + -(2 * t) * (q.2 : ℝ) ^ 2) := by
      rw [Real.exp_add]; ring
    rw [hmul]
    have hsq : -t * (((q.1 + q.2 : ℤ) : ℝ) ^ 2 + ((q.1 - q.2 : ℤ) : ℝ) ^ 2) =
        -(2 * t) * (q.1 : ℝ) ^ 2 + -(2 * t) * (q.2 : ℝ) ^ 2 := by
      push_cast; ring
    rw [hsq]; ring
  linarith

private lemma T2_sq_eq {t : ℝ} (ht : 0 < t) :
    T2 t ^ 2 = 2 * T3 (2 * t) * T2 (2 * t) := by
  have h2 := summable_T2 ht
  have h2p : Summable (fun p : ℤ × ℤ =>
      Real.exp (-t * ((p.1 : ℝ) + 1 / 2) ^ 2) * Real.exp (-t * ((p.2 : ℝ) + 1 / 2) ^ 2)) :=
    h2.mul_of_nonneg h2 (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  have hsq2 : T2 t ^ 2 = ∑' p : ℤ × ℤ,
      Real.exp (-t * ((p.1 : ℝ) + 1 / 2) ^ 2) * Real.exp (-t * ((p.2 : ℝ) + 1 / 2) ^ 2) := by
    unfold T2; rw [sq, h2.tsum_mul_tsum h2 h2p]
  rw [hsq2, tsum_int_prod_even_odd h2p]
  have h2t : 0 < 2 * t := by linarith
  have h3_2 := summable_T3 h2t
  have h2_2 := summable_T2 h2t
  have h23 : Summable (fun q : ℤ × ℤ =>
      Real.exp (-(2 * t) * ((q.1 : ℝ) + 1 / 2) ^ 2) * Real.exp (-(2 * t) * (q.2 : ℝ) ^ 2)) :=
    h2_2.mul_of_nonneg h3_2 (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  have h32 : Summable (fun q : ℤ × ℤ =>
      Real.exp (-(2 * t) * (q.1 : ℝ) ^ 2) * Real.exp (-(2 * t) * ((q.2 : ℝ) + 1 / 2) ^ 2)) :=
    h3_2.mul_of_nonneg h2_2 (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  have hev : (∑' q : ℤ × ℤ,
      Real.exp (-t * (((q.1 + q.2 : ℤ) : ℝ) + 1 / 2) ^ 2) *
      Real.exp (-t * (((q.1 - q.2 : ℤ) : ℝ) + 1 / 2) ^ 2)) = T2 (2 * t) * T3 (2 * t) := by
    unfold T2 T3
    rw [h2_2.tsum_mul_tsum h3_2 h23]
    refine tsum_congr fun q => ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; ring
  have hodd : (∑' q : ℤ × ℤ,
      Real.exp (-t * (((q.1 + q.2 + 1 : ℤ) : ℝ) + 1 / 2) ^ 2) *
      Real.exp (-t * (((q.1 - q.2 : ℤ) : ℝ) + 1 / 2) ^ 2)) = T3 (2 * t) * T2 (2 * t) := by
    unfold T3 T2
    rw [h3_2.tsum_mul_tsum h2_2 h32]
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun q => (q.1 - 1, q.2)
        invFun := fun q => (q.1 + 1, q.2)
        left_inv := fun ⟨u, v⟩ => Prod.ext (by dsimp; omega) rfl
        right_inv := fun ⟨u, v⟩ => Prod.ext (by dsimp; omega) rfl }
    rw [← e.tsum_eq]
    refine tsum_congr fun q => ?_
    simp only [e, Equiv.coe_fn_mk]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hev, hodd]; ring

private lemma T3_pi_sq_eq_sqrt_two_mul_T4_pi_sq :
    T3 Real.pi ^ 2 = Real.sqrt 2 * T4 Real.pi ^ 2 := by
  have hpi := Real.pi_pos
  have hq : T3 Real.pi ^ 4 - T4 Real.pi ^ 4 = T2 Real.pi ^ 4 := by
    have hadd := T3_sq_add_T4_sq hpi
    have hsub := T3_sq_sub_T4_sq hpi
    have h2 := T2_sq_eq hpi
    calc T3 Real.pi ^ 4 - T4 Real.pi ^ 4
        = (T3 Real.pi ^ 2 + T4 Real.pi ^ 2) * (T3 Real.pi ^ 2 - T4 Real.pi ^ 2) := by ring
      _ = (2 * T3 (2 * Real.pi) ^ 2) * (2 * T2 (2 * Real.pi) ^ 2) := by rw [hadd, hsub]
      _ = (2 * T3 (2 * Real.pi) * T2 (2 * Real.pi)) ^ 2 := by ring
      _ = (T2 Real.pi ^ 2) ^ 2 := by rw [← h2]
      _ = T2 Real.pi ^ 4 := by ring
  rw [← T4_pi_eq_T2_pi] at hq
  have hsq : (T3 Real.pi ^ 2) ^ 2 = (Real.sqrt 2 * T4 Real.pi ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have h1 : 0 ≤ T3 Real.pi ^ 2 := sq_nonneg _
  have h2 : 0 ≤ Real.sqrt 2 * T4 Real.pi ^ 2 := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  nlinarith

private noncomputable def J (a b : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), 1 / Real.sqrt ((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2))

private lemma J_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => 1 / Real.sqrt ((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2)))
      (Set.Ioi 0) volume := by
  let c := min a b
  have hc : 0 < c := lt_min ha hb
  have hdom : IntegrableOn (fun t : ℝ => 1 / (c ^ 2 + t ^ 2)) (Set.Ioi 0) volume := by
    have h1 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
    have h2 : Integrable (fun t : ℝ => (1 + (t / c) ^ 2)⁻¹) volume := by
      simpa [div_eq_mul_inv, mul_comm] using h1.comp_div hc.ne'
    have h3 : Integrable (fun t : ℝ => c ^ 2 * (c ^ 2 + t ^ 2)⁻¹) volume := by
      refine h2.congr (Filter.Eventually.of_forall fun t => ?_)
      field_simp [hc.ne']
    have h4 : Integrable (fun t : ℝ => 1 / (c ^ 2 + t ^ 2)) volume := by
      have := h3.const_mul (c ^ 2)⁻¹
      refine this.congr (Filter.Eventually.of_forall fun t => ?_)
      field_simp [hc.ne']
    exact h4.integrableOn
  refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    refine Continuous.div continuous_const ?_ (fun t => (Real.sqrt_pos.mpr (by positivity)).ne')
    exact Continuous.sqrt ((continuous_const.add (continuous_pow 2)).mul
      (continuous_const.add (continuous_pow 2)))
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hca : c ≤ a := min_le_left a b
    have hcb : c ≤ b := min_le_right a b
    have hle : (c ^ 2 + t ^ 2) ^ 2 ≤ (a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2) := by
      have ha' : c ^ 2 + t ^ 2 ≤ a ^ 2 + t ^ 2 := by nlinarith
      have hb' : c ^ 2 + t ^ 2 ≤ b ^ 2 + t ^ 2 := by nlinarith
      nlinarith
    have hsq : c ^ 2 + t ^ 2 ≤ Real.sqrt ((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ c ^ 2 + t ^ 2)]
      exact Real.sqrt_le_sqrt hle
    exact one_div_le_one_div_of_le (by positivity) hsq

private lemma J_diag {a : ℝ} (ha : 0 < a) : J a a = Real.pi / (2 * a) := by
  unfold J
  have heq : Set.EqOn (fun t : ℝ => 1 / Real.sqrt ((a ^ 2 + t ^ 2) * (a ^ 2 + t ^ 2)))
      (fun t : ℝ => 1 / (a ^ 2 + t ^ 2)) (Set.Ioi 0) := by
    intro t _
    dsimp only
    rw [Real.sqrt_mul_self (by positivity)]
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => Real.arctan (x / a) / a) (1 / (a ^ 2 + t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x / a) (1 / a) t := (hasDerivAt_id t).div_const a
    have h2 := (Real.hasDerivAt_arctan (t / a)).comp t h1
    have h3 := h2.div_const a
    have hd : 1 / (a ^ 2 + t ^ 2) = 1 / (1 + (t / a) ^ 2) * (1 / a) / a := by
      field_simp [ha.ne']
    rw [hd]
    exact h3
  have hcont : ContinuousWithinAt (fun x : ℝ => Real.arctan (x / a) / a) (Set.Ici 0) 0 :=
    (Continuous.continuousAt (by fun_prop)).continuousWithinAt
  have hlim : Tendsto (fun x : ℝ => Real.arctan (x / a) / a) atTop (𝓝 (Real.pi / (2 * a))) := by
    have hdiv : Tendsto (fun x : ℝ => x / a) atTop atTop :=
      Filter.Tendsto.atTop_div_const ha tendsto_id
    have harc := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
    simpa [div_div, mul_comm] using harc.div_const a
  have hint : IntegrableOn (fun t : ℝ => 1 / (a ^ 2 + t ^ 2)) (Set.Ioi 0) volume :=
    (J_integrable ha ha).congr_fun heq measurableSet_Ioi
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont
    (fun t ht => hderiv t (Set.mem_Ici.mpr (le_of_lt ht))) hint hlim
  simp only [zero_div, Real.arctan_zero, sub_zero] at hftc
  exact hftc

private lemma J_mono {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : J a₂ b₂ ≤ J a₁ b₁ := by
  have ha₂ : 0 < a₂ := lt_of_lt_of_le ha₁ ha
  have hb₂ : 0 < b₂ := lt_of_lt_of_le hb₁ hb
  refine setIntegral_mono_on (J_integrable ha₂ hb₂) (J_integrable ha₁ hb₁) measurableSet_Ioi ?_
  intro t _
  apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
  apply Real.sqrt_le_sqrt
  have h1 : a₁ ^ 2 + t ^ 2 ≤ a₂ ^ 2 + t ^ 2 := by nlinarith
  have h2 : b₁ ^ 2 + t ^ 2 ≤ b₂ ^ 2 + t ^ 2 := by nlinarith
  nlinarith

private lemma J_scale {c a b : ℝ} (hc : 0 < c) : J (c * a) (c * b) = (1 / c) * J a b := by
  unfold J
  have himg : (fun t : ℝ => c * t) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact mul_pos hc ht
    · intro hx; exact ⟨x / c, div_pos hx hc, mul_div_cancel₀ x hc.ne'⟩
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => c * x) c (Set.Ioi 0) t := by
    intro t _
    simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt
  have hcv := integral_image_eq_integral_abs_deriv_smul (f := fun t : ℝ => c * t)
    (f' := fun _ => c) measurableSet_Ioi hderiv
    (fun x _ y _ h => mul_left_cancel₀ hc.ne' h)
    (fun t => 1 / Real.sqrt (((c * a) ^ 2 + t ^ 2) * ((c * b) ^ 2 + t ^ 2)))
  rw [himg] at hcv
  rw [hcv, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [smul_eq_mul, abs_of_pos hc]
  have hfac : ((c * a) ^ 2 + (c * t) ^ 2) * ((c * b) ^ 2 + (c * t) ^ 2) =
      (c ^ 2) ^ 2 * ((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2)) := by ring
  rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  field_simp [hc.ne']

private lemma J_landen {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    J ((a + b) / 2) (Real.sqrt (a * b)) = J a b := by
  let a' := (a + b) / 2
  let b' := Real.sqrt (a * b)
  have ha' : 0 < a' := by positivity
  have hb' : 0 < b' := Real.sqrt_pos.mpr (mul_pos ha hb)
  let g : ℝ → ℝ := fun s => 1 / Real.sqrt ((a' ^ 2 + s ^ 2) * (b' ^ 2 + s ^ 2))
  let φ : ℝ → ℝ := fun t => (t - a * b / t) / 2
  let φ' : ℝ → ℝ := fun t => (1 + a * b / t ^ 2) / 2
  have hφ_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Set.Ioi 0) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hinv : HasDerivAt (fun x : ℝ => a * b / x) (-(a * b) / t ^ 2) t := by
      have h1 := (hasDerivAt_inv ht0).const_mul (a * b)
      have hfn : (fun x : ℝ => a * b / x) = fun x : ℝ => a * b * x⁻¹ :=
        funext fun x => div_eq_mul_inv (a * b) x
      have hd : -(a * b) / t ^ 2 = a * b * -(t ^ 2)⁻¹ := by ring
      rw [hfn, hd]
      exact h1
    have hsub := ((hasDerivAt_id t).sub hinv).div_const 2
    have hd2 : φ' t = (1 - -(a * b) / t ^ 2) / 2 := by dsimp [φ']; ring
    rw [hd2]
    exact hsub.hasDerivWithinAt
  have hφ_inj : Set.InjOn φ (Set.Ioi 0) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 : 0 < t₁ := ht₁
    have h2 : 0 < t₂ := ht₂
    dsimp [φ] at heq
    have hmul : (t₁ - t₂) * (t₁ * t₂ + a * b) = 0 := by
      have h3 : t₁ - a * b / t₁ = t₂ - a * b / t₂ := by linarith
      field_simp [h1.ne', h2.ne'] at h3
      nlinarith
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · nlinarith [mul_pos h1 h2, mul_pos ha hb]
  have hφ_img : φ '' Set.Ioi 0 = Set.univ := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_univ, iff_true]
    refine ⟨s + Real.sqrt (s ^ 2 + a * b), ?_, ?_⟩
    · have hgt : |s| < Real.sqrt (s ^ 2 + a * b) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith [mul_pos ha hb])
      have := neg_abs_le s
      linarith
    · set r := Real.sqrt (s ^ 2 + a * b)
      have hr2 : r ^ 2 = s ^ 2 + a * b := Real.sq_sqrt (by positivity)
      have hpos : 0 < s + r := by
        have hgt : |s| < r := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith [mul_pos ha hb])
        have := neg_abs_le s
        linarith
      dsimp [φ]
      field_simp [hpos.ne']
      nlinarith
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj g
  rw [hφ_img, Measure.restrict_univ] at hcv
  have hrhs_eq : (∫ t in Set.Ioi (0 : ℝ), |φ' t| • g (φ t)) = 2 * J a b := by
    unfold J
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    simp only [smul_eq_mul, abs_of_pos (by dsimp [φ']; positivity : 0 < φ' t)]
    dsimp only [φ, φ', g, a', b']
    have hb'2 : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (by positivity)
    rw [hb'2]
    have h1 : ((a + b) / 2) ^ 2 + ((t - a * b / t) / 2) ^ 2 =
        (a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2) / (4 * t ^ 2) := by
      field_simp [ht0.ne']; ring
    have h2 : a * b + ((t - a * b / t) / 2) ^ 2 = ((t ^ 2 + a * b) / (2 * t)) ^ 2 := by
      field_simp [ht0.ne']; ring
    rw [h1, h2, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity : 0 ≤ (t ^ 2 + a * b) / (2 * t)),
      Real.sqrt_div (by positivity),
      show 4 * t ^ 2 = (2 * t) ^ 2 by ring,
      Real.sqrt_sq (by positivity : 0 ≤ 2 * t)]
    have hnum : 0 < t ^ 2 + a * b := by positivity
    have hsq_pos : 0 < Real.sqrt ((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2)) :=
      Real.sqrt_pos.mpr (by positivity)
    field_simp [ht0.ne', hnum.ne', hsq_pos.ne']
  have hlhs_eq : (∫ s : ℝ, g s) = 2 * J a' b' := by
    have hg_int : Integrable g volume := by
      have hpos : IntegrableOn g (Set.Ioi 0) volume := J_integrable ha' hb'
      have hneg : IntegrableOn g (Set.Iio 0) volume := by
        have h1 := hpos.comp_neg
        have hpre : -Set.Ioi (0 : ℝ) = Set.Iio 0 := by
          ext x; simp
        rw [hpre] at h1
        exact h1.congr_fun (fun x _ => by simp [g]) measurableSet_Iio
      have hzero : IntegrableOn g {0} volume := by
        rw [IntegrableOn, Measure.restrict_eq_zero.mpr (by simp)]
        exact integrable_zero_measure
      have hunion : (Set.Iio (0 : ℝ) ∪ {0} ∪ Set.Ioi (0 : ℝ)) = Set.univ := by
        ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi,
          Set.mem_univ, iff_true]
        rcases lt_trichotomy x 0 with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      rw [← integrableOn_univ, ← hunion]
      exact (hneg.union hzero).union hpos
    have hsplit : (∫ s : ℝ, g s) = (∫ s in Set.Iic (0 : ℝ), g s) + (∫ s in Set.Ioi (0 : ℝ), g s) := by
      have := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hg_int
      simpa [Set.compl_Iic] using this.symm
    have hneg_eq : (∫ s in Set.Iic (0 : ℝ), g s) = ∫ s in Set.Ioi (0 : ℝ), g s := by
      rw [integral_Iic_eq_integral_Iio]
      have hcv2 := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ))
        (f := fun x : ℝ => -x) (f' := fun _ => -1) measurableSet_Ioi
        (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt)
        (fun _ _ _ _ h => neg_injective h) g
      have himg2 : (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
        ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        exact ⟨fun ⟨y, hy, hyx⟩ => by linarith, fun hx => ⟨-x, by linarith, by ring⟩⟩
      rw [himg2] at hcv2
      rw [hcv2]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp [g]
    rw [hsplit, hneg_eq]
    unfold J
    ring
  linarith

private lemma tendsto_T3_atTop : Tendsto T3 atTop (𝓝 1) := by
  have hbound : ∀ᶠ t : ℝ in atTop, |T3 t - 1| ≤ 2 * Real.exp (-t) / (1 - Real.exp (-t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hsum := summable_exp_neg_nat_sq ht
    have hsplit : T3 t = 1 + 2 * ∑' n : ℕ, Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      unfold T3
      rw [tsum_int_even_split (summable_T3 ht) (fun n => by simp)]
      simp only [Int.cast_zero, sq, mul_zero, Real.exp_zero, Int.cast_natCast]
    rw [hsplit, add_sub_cancel_left]
    have hnonneg : 0 ≤ ∑' n : ℕ, Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2) :=
      tsum_nonneg fun _ => Real.exp_nonneg _
    rw [abs_of_nonneg (by linarith)]
    have hge : Summable (fun n : ℕ => Real.exp (-t) * (Real.exp (-t)) ^ n) :=
      (summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
    have hle : (∑' n : ℕ, Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2)) ≤
        ∑' n : ℕ, Real.exp (-t) * (Real.exp (-t)) ^ n := by
      refine (hsum.comp_injective Nat.succ_injective).tsum_le_tsum (fun n => ?_) hge
      change Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ Real.exp (-t) * Real.exp (-t) ^ n
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast; nlinarith [mul_nonneg ht.le (sq_nonneg (n : ℝ)), mul_nonneg ht.le hn]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith))] at hle
    have h2le : 2 * (∑' n : ℕ, Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2)) ≤
        2 * (Real.exp (-t) * (1 - Real.exp (-t))⁻¹) := by linarith
    simpa [div_eq_mul_inv, mul_assoc] using h2le
  have hlim0 : Tendsto (fun t : ℝ => 2 * Real.exp (-t) / (1 - Real.exp (-t))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h1 := (hexp.const_mul 2).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp) (by norm_num)
    simpa [Pi.div_def] using h1
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hbound, hlim0.eventually (gt_mem_nhds hε)] with t ht1 ht2
  rw [Real.dist_eq]
  linarith

private lemma tendsto_T4_atTop : Tendsto T4 atTop (𝓝 1) := by
  have hbound : ∀ᶠ t : ℝ in atTop, |T4 t - 1| ≤ T3 t - 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hsum := summable_exp_neg_nat_sq ht
    have hsplit3 : T3 t - 1 = 2 * ∑' n : ℕ, Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      unfold T3
      rw [tsum_int_even_split (summable_T3 ht) (fun n => by simp)]
      simp only [Int.cast_zero, sq, mul_zero, Real.exp_zero, Int.cast_natCast, add_sub_cancel_left]
    have hsplit4 : T4 t - 1 = 2 * ∑' n : ℕ, sgn (n + 1 : ℕ) * Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      unfold T4
      rw [tsum_int_even_split (summable_T4 ht) (fun n => by simp [sgn_neg])]
      simp only [Int.cast_zero, sq, mul_zero, Real.exp_zero, sgn, Even.zero, ↓reduceIte,
        mul_one, Int.cast_natCast, add_sub_cancel_left]
    rw [hsplit3, hsplit4, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hnorm : Summable (fun n : ℕ => ‖sgn (n + 1 : ℕ) * Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2)‖) := by
      have hcomp : Summable (fun n : ℕ => Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
        hsum.comp_injective Nat.succ_injective
      refine hcomp.congr fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_sgn, one_mul, abs_of_pos (Real.exp_pos _)]
    calc |∑' n : ℕ, sgn (n + 1 : ℕ) * Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2)|
        = ‖∑' n : ℕ, sgn (n + 1 : ℕ) * Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n : ℕ, ‖sgn (n + 1 : ℕ) * Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2)‖ := norm_tsum_le_tsum_norm hnorm
      _ = ∑' n : ℕ, Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2) := by
          refine tsum_congr fun n => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_sgn, one_mul, abs_of_pos (Real.exp_pos _)]
  have hlim0 : Tendsto (fun t : ℝ => T3 t - 1) atTop (𝓝 0) := by
    simpa using tendsto_T3_atTop.sub (tendsto_const_nhds (x := (1 : ℝ)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hbound, hlim0.eventually (gt_mem_nhds hε)] with t ht1 ht2
  rw [Real.dist_eq]
  linarith

private lemma J_theta_pi : J (T3 Real.pi ^ 2) (T4 Real.pi ^ 2) = Real.pi / 2 := by
  have hconst : ∀ k : ℕ, J (T3 ((2 : ℝ) ^ k * Real.pi) ^ 2) (T4 ((2 : ℝ) ^ k * Real.pi) ^ 2) =
      J (T3 Real.pi ^ 2) (T4 Real.pi ^ 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have ht : 0 < (2 : ℝ) ^ k * Real.pi := by positivity
      have h3p : 0 < T3 ((2 : ℝ) ^ k * Real.pi) := T3_pos ht
      have h4p : 0 < T4 ((2 : ℝ) ^ k * Real.pi) := T4_pos ht
      have ha : T3 ((2 : ℝ) ^ (k + 1) * Real.pi) ^ 2 =
          (T3 ((2 : ℝ) ^ k * Real.pi) ^ 2 + T4 ((2 : ℝ) ^ k * Real.pi) ^ 2) / 2 := by
        rw [show (2 : ℝ) ^ (k + 1) * Real.pi = 2 * ((2 : ℝ) ^ k * Real.pi) by ring]
        linarith [T3_sq_add_T4_sq ht]
      have hb : T4 ((2 : ℝ) ^ (k + 1) * Real.pi) ^ 2 =
          Real.sqrt (T3 ((2 : ℝ) ^ k * Real.pi) ^ 2 * T4 ((2 : ℝ) ^ k * Real.pi) ^ 2) := by
        rw [show (2 : ℝ) ^ (k + 1) * Real.pi = 2 * ((2 : ℝ) ^ k * Real.pi) by ring,
          ← mul_pow, Real.sqrt_sq (mul_nonneg h3p.le h4p.le)]
        exact (T3_mul_T4 ht).symm
      rw [ha, hb, J_landen (sq_pos_of_pos h3p) (sq_pos_of_pos h4p), ih]
  have hlow : ∀ k : ℕ, Real.pi / (2 * T3 ((2 : ℝ) ^ k * Real.pi) ^ 2) ≤
      J (T3 Real.pi ^ 2) (T4 Real.pi ^ 2) := by
    intro k
    have ht : 0 < (2 : ℝ) ^ k * Real.pi := by positivity
    have h3p : 0 < T3 ((2 : ℝ) ^ k * Real.pi) := T3_pos ht
    have h4p : 0 < T4 ((2 : ℝ) ^ k * Real.pi) := T4_pos ht
    have hle : T4 ((2 : ℝ) ^ k * Real.pi) ^ 2 ≤ T3 ((2 : ℝ) ^ k * Real.pi) ^ 2 :=
      pow_le_pow_left₀ h4p.le (T4_le_T3 ht) 2
    rw [← J_diag (sq_pos_of_pos h3p), ← hconst k]
    exact J_mono (sq_pos_of_pos h3p) (sq_pos_of_pos h4p) le_rfl hle
  have hhigh : ∀ k : ℕ, J (T3 Real.pi ^ 2) (T4 Real.pi ^ 2) ≤
      Real.pi / (2 * T4 ((2 : ℝ) ^ k * Real.pi) ^ 2) := by
    intro k
    have ht : 0 < (2 : ℝ) ^ k * Real.pi := by positivity
    have h3p : 0 < T3 ((2 : ℝ) ^ k * Real.pi) := T3_pos ht
    have h4p : 0 < T4 ((2 : ℝ) ^ k * Real.pi) := T4_pos ht
    have hle : T4 ((2 : ℝ) ^ k * Real.pi) ^ 2 ≤ T3 ((2 : ℝ) ^ k * Real.pi) ^ 2 :=
      pow_le_pow_left₀ h4p.le (T4_le_T3 ht) 2
    rw [← J_diag (sq_pos_of_pos h4p), ← hconst k]
    exact J_mono (sq_pos_of_pos h4p) (sq_pos_of_pos h4p) hle le_rfl
  have hseq : Tendsto (fun k : ℕ => (2 : ℝ) ^ k * Real.pi) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const Real.pi_pos
  have hlim3 : Tendsto (fun k : ℕ => Real.pi / (2 * T3 ((2 : ℝ) ^ k * Real.pi) ^ 2))
      atTop (𝓝 (Real.pi / 2)) := by
    have h1 := ((tendsto_T3_atTop.comp hseq).pow 2).const_mul (2 : ℝ)
    have h2 := (tendsto_const_nhds (x := Real.pi)).div h1 (by norm_num)
    simpa [Pi.div_def] using h2
  have hlim4 : Tendsto (fun k : ℕ => Real.pi / (2 * T4 ((2 : ℝ) ^ k * Real.pi) ^ 2))
      atTop (𝓝 (Real.pi / 2)) := by
    have h1 := ((tendsto_T4_atTop.comp hseq).pow 2).const_mul (2 : ℝ)
    have h2 := (tendsto_const_nhds (x := Real.pi)).div h1 (by norm_num)
    simpa [Pi.div_def] using h2
  exact le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim4 hhigh)
    (le_of_tendsto_of_tendsto' hlim3 tendsto_const_nhds hlow)

private lemma J_sqrt_two_one :
    J (Real.sqrt 2) 1 = Real.sqrt 2 * Real.pi ^ ((3 : ℝ) / 2) / (4 * Real.Gamma (3 / 4) ^ 2) := by
  let f : ℝ → ℝ := fun t => ((1 + t ^ 2) ^ 2)⁻¹
  let f' : ℝ → ℝ := fun t => -4 * t / (1 + t ^ 2) ^ 3
  have hf_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ioi 0) t := by
    intro t _
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hinner : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
      have h1 := (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).pow 2)
      have hd : 2 * t = 0 + 2 * t ^ (2 - 1) * 1 := by ring
      rw [hd]; exact h1
    have h1 : HasDerivAt (fun x : ℝ => (1 + x ^ 2) ^ 2) (2 * (1 + t ^ 2) ^ 1 * (2 * t)) t :=
      hinner.pow 2
    have h2 := h1.inv (pow_ne_zero 2 hpos.ne')
    have hd2 : f' t = -(2 * (1 + t ^ 2) ^ 1 * (2 * t)) / ((1 + t ^ 2) ^ 2) ^ 2 := by
      dsimp [f']; field_simp [hpos.ne']; ring
    rw [hd2]
    exact h2.hasDerivWithinAt
  have hf_inj : Set.InjOn f (Set.Ioi 0) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 : 0 < t₁ := ht₁
    have h2 : 0 < t₂ := ht₂
    dsimp [f] at heq
    have hsq : (1 + t₁ ^ 2) ^ 2 = (1 + t₂ ^ 2) ^ 2 := inv_injective heq
    have h12 : 1 + t₁ ^ 2 = 1 + t₂ ^ 2 := by nlinarith
    nlinarith
  have hf_img : f '' Set.Ioi 0 = Set.Ioo 0 1 := by
    ext w
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ht, rfl⟩
      dsimp [f]
      refine ⟨by positivity, ?_⟩
      rw [inv_lt_one_iff₀]
      right; nlinarith
    · rintro ⟨hw0, hw1⟩
      have hsw_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw0
      have hsw_lt : Real.sqrt w < 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hw0.le hw1
      have hrad : 0 < (Real.sqrt w)⁻¹ - 1 := by
        rw [sub_pos, one_lt_inv₀ hsw_pos]; exact hsw_lt
      refine ⟨Real.sqrt ((Real.sqrt w)⁻¹ - 1), Real.sqrt_pos.mpr hrad, ?_⟩
      dsimp [f]
      rw [Real.sq_sqrt hrad.le, add_sub_cancel, inv_pow, Real.sq_sqrt hw0.le, inv_inv]
  let g : ℝ → ℝ := fun w => w ^ (-(3 / 4 : ℝ)) * (1 - w) ^ (-(1 / 2 : ℝ))
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf_deriv hf_inj g
  rw [hf_img] at hcv
  have h4J : (∫ w in Set.Ioo (0 : ℝ) 1, g w) = 4 * J (Real.sqrt 2) 1 := by
    rw [hcv]
    unfold J
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    have h1p : 0 < 1 + t ^ 2 := by positivity
    have h2p : 0 < 2 + t ^ 2 := by positivity
    simp only [smul_eq_mul, f', abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos ht0, abs_of_pos (pow_pos h1p 3)]
    dsimp only [g, f]
    have hpow1 : (((1 + t ^ 2) ^ 2)⁻¹) ^ (-(3 / 4 : ℝ)) = (1 + t ^ 2) ^ ((3 / 2 : ℝ)) := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (1 + t ^ 2) 2,
        ← Real.rpow_mul h1p.le]
      norm_num
      rw [Real.rpow_neg h1p.le, inv_inv]
    have h1sub : 1 - ((1 + t ^ 2) ^ 2)⁻¹ = (t ^ 2 * (2 + t ^ 2)) / (1 + t ^ 2) ^ 2 := by
      field_simp [h1p.ne']; ring
    have hpow2 : (1 - ((1 + t ^ 2) ^ 2)⁻¹) ^ (-(1 / 2 : ℝ)) =
        (1 + t ^ 2) / (t * Real.sqrt (2 + t ^ 2)) := by
      rw [h1sub, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq ht0.le, Real.sqrt_sq h1p.le, inv_div]
    rw [hpow1, hpow2, Real.sq_sqrt (by norm_num), one_pow]
    have h32 : (1 + t ^ 2) ^ ((3 / 2 : ℝ)) = (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h1p, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [h32, Real.sqrt_mul h2p.le]
    have hs1 : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr h1p
    have hs2 : 0 < Real.sqrt (2 + t ^ 2) := Real.sqrt_pos.mpr h2p
    field_simp [ht0.ne', h1p.ne', hs1.ne', hs2.ne']
    rw [Real.sq_sqrt h1p.le]
  have hbeta_real : (∫ w in Set.Ioo (0 : ℝ) 1, g w) =
      (Complex.betaIntegral (1 / 4 : ℂ) (1 / 2 : ℂ)).re := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcongr : Complex.betaIntegral (1 / 4 : ℂ) (1 / 2 : ℂ) =
        ∫ w : ℝ in (0 : ℝ)..1, ((g w : ℝ) : ℂ) := by
      unfold Complex.betaIntegral
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ w : ℝ ∂volume, w ≠ 0 ∧ w ≠ 1 := by
        refine (ae_iff.mpr ?_).and (ae_iff.mpr ?_)
        · simp
        · simp
      filter_upwards [hae] with w ⟨_, hw1⟩ hmem
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
      have hw_pos : 0 < w := hmem.1
      have hw_lt : w < 1 := lt_of_le_of_ne hmem.2 hw1
      dsimp only [g]
      rw [Complex.ofReal_mul,
        show (1 / 4 : ℂ) - 1 = ((-(3 / 4 : ℝ) : ℝ) : ℂ) by norm_num,
        show (1 / 2 : ℂ) - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow hw_pos.le, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow (by linarith : 0 ≤ 1 - w)]
    rw [hcongr, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  have hbeta_val : (Complex.betaIntegral (1 / 4 : ℂ) (1 / 2 : ℂ)).re =
      Real.Gamma (1 / 4) * Real.Gamma (1 / 2) / Real.Gamma (3 / 4) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div (1 / 4 : ℂ) (1 / 2 : ℂ) (by norm_num) (by norm_num)]
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      show ((1 / 4 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  have hrefl : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
      show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h
    rw [h]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs2]
    rw [Real.sq_sqrt (by norm_num)]
  have hg34 : Real.Gamma (3 / 4) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)).ne'
  have hg12 : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hpi32 : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hg14 : Real.Gamma (1 / 4) = Real.pi * Real.sqrt 2 / Real.Gamma (3 / 4) := by
    field_simp [hg34]; linarith
  rw [hbeta_real, hbeta_val, hg14, hg12] at h4J
  rw [hpi32]
  field_simp [hg34] at h4J ⊢
  linarith

private lemma lhs_eq_T4_pi :
    (∑' k : ℕ, (theta4Coeff k : ℝ) / Real.exp ((k : ℝ) * Real.pi)) = T4 Real.pi := by
  have hsum_nat : Summable (fun m : ℕ =>
      (theta4Coeff (m ^ 2) : ℝ) / Real.exp (((m ^ 2 : ℕ) : ℝ) * Real.pi)) := by
    have hbase := (summable_exp_neg_nat_sq Real.pi_pos).mul_left (2 : ℝ)
    refine Summable.of_norm_bounded hbase (fun m => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg,
      show -(((m ^ 2 : ℕ) : ℝ) * Real.pi) = -Real.pi * (m : ℝ) ^ 2 by push_cast; ring]
    have hcoef : |(theta4Coeff (m ^ 2) : ℝ)| ≤ 2 := by
      unfold theta4Coeff
      by_cases hm : m = 0
      · subst hm; norm_num
      · have hne : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
        rw [if_neg hne, show m ^ 2 = m * m by ring, Nat.sqrt_eq, if_pos (by ring)]
        push_cast
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_neg, abs_one, one_pow,
          mul_one]
    nlinarith [Real.exp_pos (-Real.pi * (m : ℝ) ^ 2)]
  have hbij : (∑' k : ℕ, (theta4Coeff k : ℝ) / Real.exp ((k : ℝ) * Real.pi)) =
      ∑' m : ℕ, (theta4Coeff (m ^ 2) : ℝ) / Real.exp (((m ^ 2 : ℕ) : ℝ) * Real.pi) := by
    refine tsum_eq_tsum_of_ne_zero_bij
      (i := fun m : Function.support (fun m : ℕ =>
        (theta4Coeff (m ^ 2) : ℝ) / Real.exp (((m ^ 2 : ℕ) : ℝ) * Real.pi)) => m.1 ^ 2) ?_ ?_ ?_
    · intro a b hab
      exact Subtype.ext (Nat.pow_left_injective (by norm_num : 2 ≠ 0) hab)
    · intro k hk
      simp only [Function.mem_support, ne_eq] at hk
      have hne : theta4Coeff k ≠ 0 := by
        intro h0; apply hk; simp [h0]
      unfold theta4Coeff at hne
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨⟨0, by simp [Function.mem_support, theta4Coeff]⟩, by simp⟩
      · rw [if_neg hk0] at hne
        split_ifs at hne with hsq
        · refine ⟨⟨Nat.sqrt k, ?_⟩, hsq⟩
          simp only [Function.mem_support, ne_eq, hsq]
          exact hk
        · exact absurd rfl hne
    · intro m; rfl
  rw [hbij, hsum_nat.tsum_eq_zero_add]
  unfold T4
  rw [tsum_int_even_split (summable_T4 Real.pi_pos) (fun n => by simp [sgn_neg])]
  simp only [Nat.cast_zero, zero_mul, Real.exp_zero, div_one, theta4Coeff, ↓reduceIte,
    Int.cast_one, Int.cast_zero, sq, mul_zero, sgn, Even.zero, mul_one, Int.cast_natCast]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hne : (n + 1) * (n + 1) ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero n) (Nat.succ_ne_zero n)
  rw [if_neg hne, Nat.sqrt_eq, if_pos rfl, div_eq_mul_inv, ← Real.exp_neg]
  have hsgn : (if Even ((n + 1 : ℕ) : ℤ) then (1 : ℝ) else -1) = (-1 : ℝ) ^ (n + 1) :=
    sgn_natCast (n + 1)
  rw [hsgn]
  push_cast
  have hexp : -(((n : ℝ) + 1) * ((n : ℝ) + 1) * Real.pi) = -Real.pi * (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by
    ring
  rw [hexp]
  ring

private theorem main_proof : type_of% @OMA.S_oeis_a002448.main := by
  rw [lhs_eq_T4_pi]
  have hb0_pos : 0 < T4 Real.pi ^ 2 := sq_pos_of_pos (T4_pos Real.pi_pos)
  have hscale : J (T3 Real.pi ^ 2) (T4 Real.pi ^ 2) =
      (1 / T4 Real.pi ^ 2) * J (Real.sqrt 2) 1 := by
    have h1 := J_scale (c := T4 Real.pi ^ 2) (a := Real.sqrt 2) (b := 1) hb0_pos
    rw [mul_one, mul_comm (T4 Real.pi ^ 2) (Real.sqrt 2),
      ← T3_pi_sq_eq_sqrt_two_mul_T4_pi_sq] at h1
    exact h1
  have hT4_sq : T4 Real.pi ^ 2 =
      Real.sqrt 2 * Real.pi ^ ((1 : ℝ) / 2) / (2 * Real.Gamma (3 / 4) ^ 2) := by
    have hJ := J_theta_pi
    rw [hscale, J_sqrt_two_one] at hJ
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hg34 : Real.Gamma (3 / 4) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)).ne'
    have hpi_pow : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.pi ^ ((1 : ℝ) / 2) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one]
    rw [hpi_pow] at hJ
    have hJ' : Real.sqrt 2 * Real.pi ^ ((1 : ℝ) / 2) =
        2 * Real.Gamma (3 / 4) ^ 2 * T4 Real.pi ^ 2 := by
      field_simp [hb0_pos.ne', hpi_ne, hg34] at hJ
      rw [div_eq_iff hb0_pos.ne'] at hJ
      linarith
    rw [eq_div_iff (by positivity)]
    linarith
  set R : ℝ := (1 / 2 : ℝ) * Real.pi ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((3 : ℝ) / 4) / Real.Gamma (3 / 4)
  have hR_pos : 0 < R := by
    dsimp [R]
    exact div_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _))
      (Real.rpow_pos_of_pos (by norm_num) _)) (Real.Gamma_pos_of_pos (by norm_num))
  have hR_sq : R ^ 2 = Real.sqrt 2 * Real.pi ^ ((1 : ℝ) / 2) / (2 * Real.Gamma (3 / 4) ^ 2) := by
    dsimp [R]
    have hg34 : Real.Gamma (3 / 4) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)).ne'
    have hp1 : (Real.pi ^ ((1 : ℝ) / 4)) ^ 2 = Real.pi ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; norm_num
    have hp2 : ((2 : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = 2 * Real.sqrt 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [div_pow, mul_pow, mul_pow, hp1, hp2]
    field_simp [hg34]
  have hT4_pos : 0 < T4 Real.pi := T4_pos Real.pi_pos
  nlinarith

end OMA.Proof_oeis_a002448

theorem OMA.solution : type_of% @OMA.S_oeis_a002448.main :=
  OMA.Proof_oeis_a002448.main_proof
