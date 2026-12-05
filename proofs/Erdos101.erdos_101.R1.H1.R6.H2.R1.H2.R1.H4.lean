import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1
import Mathlib

namespace OMA.ProofHomog

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

private lemma fin2_decompose (p : ℝ²) :
    p = p 0 • WithLp.toLp 2 ![1, 0] + p 1 • WithLp.toLp 2 ![0, 1] := by
  ext i
  fin_cases i <;> simp

private lemma affine_coord (g : ℝ² ≃ᵃ[ℝ] ℝ²) (p : ℝ²) (k : Fin 2) :
    g p k = g 0 k + p 0 * g.linear (WithLp.toLp 2 ![1, 0]) k +
      p 1 * g.linear (WithLp.toLp 2 ![0, 1]) k := by
  have hg : g p = g.linear p +ᵥ g 0 := by
    have h0 := g.map_vadd 0 p
    rwa [vadd_eq_add, add_zero] at h0
  have hp := fin2_decompose p
  have hlin : g.linear p =
      p 0 • g.linear (WithLp.toLp 2 ![1, 0]) + p 1 • g.linear (WithLp.toLp 2 ![0, 1]) := by
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul]
  rw [hg, vadd_eq_add, hlin]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma finsupp_sum_fin2 (m : Fin 2 →₀ ℕ) :
    (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_of_support_subset m (Finset.subset_univ _) (fun _ e => e) (fun _ _ => rfl)]
  exact Fin.sum_univ_two fun i => m i

private lemma finsupp_prod_fin2 (m : Fin 2 →₀ ℕ) (w : Fin 2 → ℝ) :
    (m.prod fun i e => w i ^ e) = w 0 ^ m 0 * w 1 ^ m 1 := by
  rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) (fun i e => w i ^ e)
    (fun _ _ => pow_zero _)]
  exact Fin.prod_univ_two fun i => w i ^ m i

private lemma homog_aux : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1.H4 := by
  intro g d G hG hdeg
  let e0 : ℝ² := WithLp.toLp 2 ![1, 0]
  let e1 : ℝ² := WithLp.toLp 2 ![0, 1]
  let L0 : MvPolynomial (Fin 2) ℝ := C (g 0 0) + C (g.linear e0 0) * X 0 + C (g.linear e1 0) * X 1
  let L1 : MvPolynomial (Fin 2) ℝ := C (g 0 1) + C (g.linear e0 1) * X 0 + C (g.linear e1 1) * X 1
  let L2 : MvPolynomial (Fin 2) ℝ := L0 - C 1
  let F : MvPolynomial (Fin 2) ℝ :=
    ∑ m ∈ G.support, C (G.coeff m) * L0 ^ (m 0) * L2 ^ (m 1) * L1 ^ (d - m 0 - m 1)
  have hL0_eval (p : ℝ²) : eval (fun i => p i) L0 = g p 0 := by
    simp [L0, e0, e1, affine_coord g p 0]; ring
  have hL1_eval (p : ℝ²) : eval (fun i => p i) L1 = g p 1 := by
    simp [L1, e0, e1, affine_coord g p 1]; ring
  have hL2_eval (p : ℝ²) : eval (fun i => p i) L2 = g p 0 - 1 := by
    simp [L2, hL0_eval p]
  have hL0_deg : L0.totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [totalDegree_C]; exact zero_le_one
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]; simp [totalDegree_X]
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]; simp [totalDegree_X]
  have hL1_deg : L1.totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [totalDegree_C]; exact zero_le_one
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]; simp [totalDegree_X]
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]; simp [totalDegree_X]
  have hL2_deg : L2.totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le hL0_deg ?_)
    rw [totalDegree_C]; exact zero_le_one
  have hm_le (m : Fin 2 →₀ ℕ) (hm : m ∈ G.support) : m 0 + m 1 ≤ d := by
    have hsup : m.sum (fun _ e => e) ≤ G.totalDegree := by
      rw [MvPolynomial.totalDegree]
      exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm
    rw [finsupp_sum_fin2] at hsup
    omega
  have heval : ∀ p : ℝ², g p 1 ≠ 0 →
      eval (fun i => p i) F = (g p 1) ^ d * eval ![g p 0 / g p 1, (g p 0 - 1) / g p 1] G := by
    intro p hp1
    have hG_eval : eval ![g p 0 / g p 1, (g p 0 - 1) / g p 1] G =
        ∑ m ∈ G.support, G.coeff m * (g p 0 / g p 1) ^ (m 0) * ((g p 0 - 1) / g p 1) ^ (m 1) := by
      conv_lhs => rw [G.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [eval_monomial, finsupp_prod_fin2]
      simp [mul_assoc]
    rw [hG_eval, Finset.mul_sum]
    dsimp only [F]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmd := hm_le m hm
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, eval_C,
      hL0_eval p, hL1_eval p, hL2_eval p, div_pow, div_pow]
    have hpow : g p 1 ^ d = g p 1 ^ (m 0) * g p 1 ^ (m 1) * g p 1 ^ (d - m 0 - m 1) := by
      rw [← pow_add, ← pow_add, show m 0 + m 1 + (d - m 0 - m 1) = d by omega]
    have hp0 : g p 1 ^ (m 0) ≠ 0 := pow_ne_zero _ hp1
    have hp1' : g p 1 ^ (m 1) ≠ 0 := pow_ne_zero _ hp1
    calc
      G.coeff m * g p 0 ^ m 0 * (g p 0 - 1) ^ m 1 * g p 1 ^ (d - m 0 - m 1)
          = (g p 1 ^ (m 0) * (g p 0 ^ m 0 / g p 1 ^ (m 0))) *
            (g p 1 ^ (m 1) * ((g p 0 - 1) ^ m 1 / g p 1 ^ (m 1))) *
            g p 1 ^ (d - m 0 - m 1) * G.coeff m := by
              rw [mul_div_cancel₀ _ hp0, mul_div_cancel₀ _ hp1']
              ring
      _ = g p 1 ^ d * (G.coeff m * (g p 0 ^ m 0 / g p 1 ^ m 0) * ((g p 0 - 1) ^ m 1 / g p 1 ^ m 1)) := by
              rw [hpow]
              ring
  have hF_deg : F.totalDegree ≤ d := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    have hmd := hm_le m hm
    have hc : (C (G.coeff m) : MvPolynomial (Fin 2) ℝ).totalDegree = 0 := totalDegree_C _
    have hp0 : (L0 ^ (m 0)).totalDegree ≤ m 0 := by
      simpa using (totalDegree_pow L0 (m 0)).trans (Nat.mul_le_mul_left _ hL0_deg)
    have hp2 : (L2 ^ (m 1)).totalDegree ≤ m 1 := by
      simpa using (totalDegree_pow L2 (m 1)).trans (Nat.mul_le_mul_left _ hL2_deg)
    have hp1 : (L1 ^ (d - m 0 - m 1)).totalDegree ≤ d - m 0 - m 1 := by
      simpa using (totalDegree_pow L1 (d - m 0 - m 1)).trans (Nat.mul_le_mul_left _ hL1_deg)
    have ht1 : (C (G.coeff m) * L0 ^ (m 0)).totalDegree ≤ m 0 :=
      (totalDegree_mul _ _).trans (by omega)
    have ht2 : (C (G.coeff m) * L0 ^ (m 0) * L2 ^ (m 1)).totalDegree ≤ m 0 + m 1 :=
      (totalDegree_mul _ _).trans (by omega)
    have ht3 : (C (G.coeff m) * L0 ^ (m 0) * L2 ^ (m 1) * L1 ^ (d - m 0 - m 1)).totalDegree ≤ d :=
      (totalDegree_mul _ _).trans (by omega)
    exact ht3
  refine ⟨F, ?_, hF_deg, heval⟩
  intro hF0
  have hzero : ∀ w : Fin 2 → ℝ, eval w (G * (X 0 - X 1)) = 0 := by
    intro w
    rw [map_mul, map_sub, eval_X, eval_X]
    by_cases hw : w 0 = w 1
    · simp [hw]
    · have hdiff : w 0 - w 1 ≠ 0 := sub_ne_zero.mpr hw
      let y : ℝ := 1 / (w 0 - w 1)
      let x : ℝ := w 0 / (w 0 - w 1)
      let p : ℝ² := g.symm (WithLp.toLp 2 ![x, y])
      have hgp : g p = WithLp.toLp 2 ![x, y] := g.apply_symm_apply _
      have hgp0 : g p 0 = x := by rw [hgp]; rfl
      have hgp1 : g p 1 = y := by rw [hgp]; rfl
      have hy : y ≠ 0 := one_div_ne_zero hdiff
      have hp1 : g p 1 ≠ 0 := hgp1 ▸ hy
      have hw_eq : ![g p 0 / g p 1, (g p 0 - 1) / g p 1] = w := by
        ext i
        fin_cases i
        · simp [hgp0, hgp1, x, y]
          field_simp [hdiff]
        · simp [hgp0, hgp1, x, y]
          field_simp [hdiff]
          ring
      have hFe : eval (fun i => p i) F = 0 := by simp [hF0]
      have hmul := (heval p hp1).symm.trans hFe
      rw [hw_eq] at hmul
      have hGe : eval w G = 0 := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hp1)
      simp [hGe]
  have hpoly : G * (X 0 - X 1) = 0 := by
    apply MvPolynomial.funext
    intro w
    simpa using hzero w
  have hXne : (X 0 - X 1 : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
    intro h
    have := congrArg (eval ![1, 0]) h
    simp at this
  exact hG ((mul_eq_zero.mp hpoly).resolve_right hXne)

end OMA.ProofHomog

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1.H4 :=
  OMA.ProofHomog.homog_aux
