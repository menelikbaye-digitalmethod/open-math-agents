import OMAStatements.S_mo_258040
import Mathlib

namespace OMA.P258040

open scoped ComplexConjugate
open Polynomial OMA.S_mo_258040

lemma key (a z : ℂ) :
    ‖1 - conj a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

lemma prod_lt {n : ℕ} (hn : 0 < n) (f g : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hfg : ∀ j, f j < g j) : ∏ j, f j < ∏ j, g j := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_cases h : ∃ j, f j = 0
  · obtain ⟨j, hj⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj]
    exact Finset.prod_pos (fun i _ => lt_of_le_of_lt (hf i) (hfg i))
  · push Not at h
    exact Finset.prod_lt_prod_of_nonempty (fun i _ => lt_of_le_of_ne (hf i) (Ne.symm (h i)))
      (fun i _ => hfg i) Finset.univ_nonempty

lemma loc {n : ℕ} (a : Fin n → ℂ) (hn : 0 < n) (ha : ∀ j, 1 < ‖a j‖) (z : ℂ)
    (h : ∏ j, ‖1 - conj (a j) * z‖ = ∏ j, ‖z - a j‖) : ‖z‖ = 1 := by
  rcases lt_trichotomy ‖z‖ 1 with hz | hz | hz
  · exfalso
    have : ∏ j, ‖1 - conj (a j) * z‖ < ∏ j, ‖z - a j‖ := by
      apply prod_lt hn _ _ (fun j => norm_nonneg _)
      intro j
      apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
      have := key (a j) z
      have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have h2 : 1 - ‖a j‖ ^ 2 < 0 := by nlinarith [ha j]
      nlinarith [mul_neg_of_pos_of_neg h1 h2]
    exact absurd h this.ne
  · exact hz
  · exfalso
    have : ∏ j, ‖z - a j‖ < ∏ j, ‖1 - conj (a j) * z‖ := by
      apply prod_lt hn _ _ (fun j => norm_nonneg _)
      intro j
      apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
      have := key (a j) z
      have h1 : 1 - ‖z‖ ^ 2 < 0 := by nlinarith [norm_nonneg z]
      have h2 : 1 - ‖a j‖ ^ 2 < 0 := by nlinarith [ha j]
      nlinarith [mul_pos_of_neg_of_neg h1 h2]
    exact absurd h this.ne'

lemma eval_deriv_prod {n : ℕ} (f : Fin n → ℂ[X]) (z : ℂ) (hf : ∀ j, (f j).eval z ≠ 0) :
    (derivative (∏ j, f j)).eval z =
      (∏ j, (f j).eval z) * ∑ j, (derivative (f j)).eval z / (f j).eval z := by
  rw [derivative_prod_finset, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_prod,
    ← Finset.prod_erase_mul Finset.univ (fun i => (f i).eval z) (Finset.mem_univ j)]
  have := hf j
  field_simp

lemma natDeg_le {n : ℕ} (f : Fin n → ℂ[X]) (h : ∀ j, (f j).natDegree ≤ 1) :
    (∏ j, f j).natDegree ≤ n := by
  calc (∏ j, f j).natDegree ≤ ∑ j : Fin n, (f j).natDegree := natDegree_prod_le Finset.univ f
    _ ≤ ∑ j : Fin n, 1 := Finset.sum_le_sum (fun j _ => h j)
    _ = n := by simp

lemma term (a z : ℂ) (hz : ‖z‖ = 1) (ha : 1 < ‖a‖) :
    (-conj a) / (1 - conj a * z) - 1 / (z - a) =
      conj z * (((‖a‖ ^ 2 - 1) / ‖z - a‖ ^ 2 : ℝ) : ℂ) := by
  have hzz : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have haa : conj a * a = ((‖a‖ : ℝ) : ℂ) ^ 2 := Complex.conj_mul' a
  have hs : ((‖z - a‖ : ℝ) : ℂ) ^ 2 = (z - a) * (conj z - conj a) := by
    rw [← map_sub, Complex.mul_conj']
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hz; simp at hz
  have hza : z - a ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [← h, hz] at ha; exact lt_irrefl _ ha
  have h1 : 1 - conj a * z ≠ 0 := by
    intro h
    have h' : conj a * z = 1 := (sub_eq_zero.mp h).symm
    have := congrArg norm h'
    rw [norm_mul, RCLike.norm_conj, hz, mul_one, norm_one] at this
    linarith
  have hcz : conj z = z⁻¹ := eq_inv_of_mul_eq_one_right hzz
  have hcz2 : z⁻¹ - conj a ≠ 0 := by
    intro h
    apply h1
    have : conj a = z⁻¹ := (sub_eq_zero.mp h).symm
    rw [this]; field_simp; ring
  push_cast
  rw [hs, ← haa, hcz]
  field_simp
  ring

end OMA.P258040

open scoped ComplexConjugate in
open Polynomial OMA.S_mo_258040 OMA.P258040 in
theorem OMA.solution : type_of% @OMA.S_mo_258040.main := by
  intro n a hn ha c hc
  have hc1 : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp
  have hc0 : c ≠ 0 := by intro h; rw [h] at hc1; simp at hc1
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set N : ℂ[X] := ∏ j, (C 1 - C (conj (a j)) * X) with hN
  set D : ℂ[X] := ∏ j, (X - C (a j)) with hD
  set P : ℂ[X] := N - C c * D with hP
  have evN : ∀ z, N.eval z = ∏ j, (1 - conj (a j) * z) := by
    intro z; simp [N, eval_prod]
  have evD : ∀ z, D.eval z = ∏ j, (z - a j) := by
    intro z; simp [D, eval_prod]
  have evP : ∀ z, P.eval z = 0 ↔ N.eval z = c * D.eval z := by
    intro z; simp [P, sub_eq_zero]
  have hP_loc : ∀ z, P.eval z = 0 → ‖z‖ = 1 := by
    intro z hz
    have := (evP z).mp hz
    apply loc a hn ha z
    rw [← norm_prod, ← norm_prod, ← evN, ← evD, this, norm_mul, hc1, one_mul]
  have hne1 : ∀ z, ‖z‖ = 1 → ∀ j, z - a j ≠ 0 := by
    intro z hz j h
    have := ha j
    rw [sub_eq_zero] at h
    rw [← h, hz] at this
    exact lt_irrefl _ this
  have hne2 : ∀ z, ‖z‖ = 1 → ∀ j, 1 - conj (a j) * z ≠ 0 := by
    intro z hz j h
    have h' : conj (a j) * z = 1 := (sub_eq_zero.mp h).symm
    have := congrArg norm h'
    rw [norm_mul, RCLike.norm_conj, hz, mul_one, norm_one] at this
    linarith [ha j]
  have hBdiv : ∀ z, B a z = N.eval z / D.eval z := by
    intro z; rw [evN, evD, ← Finset.prod_div_distrib]; rfl
  have hiff : ∀ z, B a z = c ↔ P.eval z = 0 := by
    intro z
    constructor
    · intro h
      by_cases hD' : ∃ j, z - a j = 0
      · exfalso
        obtain ⟨j, hj⟩ := hD'
        have h0 : B a z = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, div_zero])
        exact hc0 (h ▸ h0)
      · push Not at hD'
        have hD0 : D.eval z ≠ 0 := by
          rw [evD]; exact Finset.prod_ne_zero_iff.mpr (fun j _ => hD' j)
        rw [hBdiv, div_eq_iff hD0] at h
        exact (evP z).mpr h
    · intro h
      have hz := hP_loc z h
      have hD0 : D.eval z ≠ 0 := by
        rw [evD]; exact Finset.prod_ne_zero_iff.mpr (fun j _ => hne1 z hz j)
      rw [hBdiv, div_eq_iff hD0]
      exact (evP z).mp h
  refine ⟨fun z hz => hP_loc z ((hiff z).mp hz), ?_⟩
  have hP0 : P ≠ 0 := by
    intro h
    have := hP_loc 0 (by rw [h]; simp)
    simp at this
  -- degree
  have hNle : N.natDegree ≤ n :=
    natDeg_le (fun j : Fin n => C 1 - C (conj (a j)) * X) (fun j => by compute_degree)
  have hDle : D.natDegree ≤ n :=
    natDeg_le (fun j : Fin n => X - C (a j)) (fun j => by compute_degree)
  have cN : N.coeff n = ∏ j, (-conj (a j)) := by
    have := coeff_prod_of_natDegree_le (s := Finset.univ)
      (fun j : Fin n => C 1 - C (conj (a j)) * X) 1 (fun j _ => by compute_degree)
    rw [hN]
    simpa [coeff_X, coeff_C, coeff_one] using this
  have cD : D.coeff n = 1 := by
    have := coeff_prod_of_natDegree_le (s := Finset.univ)
      (fun j : Fin n => X - C (a j)) 1 (fun j _ => by compute_degree)
    simpa [coeff_X, coeff_C] using this
  have hprod : 1 < ∏ j, ‖a j‖ := by
    have := prod_lt hn (fun _ => (1 : ℝ)) (fun j => ‖a j‖) (fun _ => zero_le_one) ha
    simpa using this
  have cP : P.coeff n ≠ 0 := by
    rw [hP, coeff_sub, coeff_C_mul, cN, cD, mul_one, sub_ne_zero]
    intro h
    have := congrArg norm h
    rw [norm_prod, hc1] at this
    simp only [norm_neg, RCLike.norm_conj] at this
    linarith
  have hPle : P.natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le hNle ((natDegree_C_mul_le _ _).trans hDle))
  have hdeg : P.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero hPle cP
  -- simple roots
  have hnodup : P.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [count_roots]
    by_contra hlt
    push Not at hlt
    obtain ⟨h0, h1⟩ := (one_lt_rootMultiplicity_iff_isRoot hP0).mp hlt
    have hz := hP_loc z h0
    have hNz := (evP z).mp h0
    have hD0 : D.eval z ≠ 0 := by
      rw [evD]; exact Finset.prod_ne_zero_iff.mpr (fun j _ => hne1 z hz j)
    have dN := eval_deriv_prod (fun j : Fin n => C 1 - C (conj (a j)) * X) z
      (fun j => by simpa using hne2 z hz j)
    have dD := eval_deriv_prod (fun j : Fin n => X - C (a j)) z
      (fun j => by simpa using hne1 z hz j)
    have hz0 : z ≠ 0 := by
      intro h; rw [h] at hz; simp at hz
    have hsum : 0 < ∑ j, (‖a j‖ ^ 2 - 1) / ‖z - a j‖ ^ 2 := by
      apply Finset.sum_pos _ Finset.univ_nonempty
      intro j _
      apply div_pos
      · nlinarith [ha j]
      · exact pow_pos (norm_pos_iff.mpr (hne1 z hz j)) 2
    have dN' : (derivative N).eval z =
        c * D.eval z * ∑ j, (-conj (a j)) / (1 - conj (a j) * z) := by
      rw [← hNz, evN, hN, dN]; simp
    have dD' : (derivative D).eval z = D.eval z * ∑ j, 1 / (z - a j) := by
      rw [evD, hD, dD]; simp
    have hs : (∑ j, (-conj (a j)) / (1 - conj (a j) * z)) - ∑ j, 1 / (z - a j) =
        conj z * ((∑ j, (‖a j‖ ^ 2 - 1) / ‖z - a j‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := term (a j) z hz (ha j)
      push_cast at this
      exact this
    have hder : (derivative P).eval z =
        c * D.eval z * (conj z * ((∑ j, (‖a j‖ ^ 2 - 1) / ‖z - a j‖ ^ 2 : ℝ) : ℂ)) := by
      have e1 : (derivative P).eval z =
          (derivative N).eval z - c * (derivative D).eval z := by
        simp [P]
      rw [e1, dN', dD', ← hs]
      ring
    have : (derivative P).eval z ≠ 0 := by
      rw [hder]
      refine mul_ne_zero (mul_ne_zero hc0 hD0) (mul_ne_zero ?_ ?_)
      · simpa using hz0
      · exact_mod_cast hsum.ne'
    exact this h1
  have hset : {z : ℂ | B a z = c} = ↑P.roots.toFinset := by
    ext z
    simp [hiff, hP0]
  rw [hset, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hnodup,
    IsAlgClosed.card_roots_eq_natDegree, hdeg]
