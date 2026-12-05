import OMAStatements.S_mo_383725
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators ComplexOrder Topology
open Matrix Filter Set

namespace OMA.S_mo_383725

private lemma diagonal_expect {d : Type*} [Fintype d] [DecidableEq d]
    (W : Matrix d d ℂ) (b : d → ℝ) (i : d) :
    ((W * diagonal (fun j => (b j : ℂ)) * star W) i i).re =
      ∑ j, Complex.normSq (W i j) * b j := by
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal]
  change (W i j * (b j : ℂ) * (starRingEnd ℂ) (W i j)).re = _
  rw [mul_right_comm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma unitary_row {d : Type*} [Fintype d] [DecidableEq d]
    (W : Matrix.unitaryGroup d ℂ) (i : d) :
    ∑ j, Complex.normSq (W i j) = 1 := by
  simpa only [← Matrix.diagonal_one, Matrix.mul_one, diagonal_expect, mul_one,
    Matrix.diagonal_apply_eq, Complex.one_re] using
      (show (((W : Matrix d d ℂ) * diagonal (fun _ : d => ((1 : ℝ) : ℂ)) *
          (star W : Matrix d d ℂ)) i i).re = ((1 : Matrix d d ℂ) i i).re by
        simp)

private lemma unitary_column {d : Type*} [Fintype d] [DecidableEq d]
    (W : Matrix.unitaryGroup d ℂ) (j : d) :
    ∑ i, Complex.normSq (W i j) = 1 := by
  simpa [star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.normSq_conj]
    using unitary_row (star W) j

private lemma spectral_expect_le {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (C : ℝ)
    (h : ((C : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + B - A).PosSemidef)
    (i : Fin (n + 1)) :
    hA.eigenvalues i ≤ C +
      ∑ j, Complex.normSq ((star hA.eigenvectorUnitary * hB.eigenvectorUnitary) i j) *
        hB.eigenvalues j := by
  let W := star hA.eigenvectorUnitary * hB.eigenvectorUnitary
  let aut := Unitary.conjStarAlgAut ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (star hA.eigenvectorUnitary)
  have hB' : aut B = Unitary.conjStarAlgAut ℂ _ W
      (diagonal (RCLike.ofReal ∘ hB.eigenvalues)) := by
    dsimp only [aut, W]
    rw [Unitary.conjStarAlgAut_mul_apply, ← hB.spectral_theorem]
  have hPSD : (aut ((C : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + B - A)).PosSemidef := by
    simpa only [aut, Unitary.conjStarAlgAut_star_apply, Unitary.coe_star,
      Matrix.star_eq_conjTranspose] using
      h.conjTranspose_mul_mul_same
        (hA.eigenvectorUnitary : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  have hii : 0 ≤ (aut ((C : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + B - A) i i).re :=
    (Complex.nonneg_iff.mp hPSD.diag_nonneg).1
  have hA' : aut A = diagonal (RCLike.ofReal ∘ hA.eigenvalues) :=
    hA.conjStarAlgAut_star_eigenvectorUnitary
  rw [map_sub, map_add, map_smul, map_one, hA', hB'] at hii
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, diagonal_apply_eq, Function.comp_apply, Complex.sub_re,
    Complex.add_re, Complex.ofReal_re, Unitary.conjStarAlgAut_apply] at hii
  let Wm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := W
  change 0 ≤ C + ((Wm * diagonal (fun j => (hB.eigenvalues j : ℂ)) *
      star Wm) i i).re - hA.eigenvalues i at hii
  rw [diagonal_expect] at hii
  exact sub_nonneg.mp hii

private lemma partition_le {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (C : ℝ)
    (h : ((C : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + B - A).PosSemidef) :
    logPartition hA - logPartition hB ≤ C := by
  let W := star hA.eigenvectorUnitary * hB.eigenvectorUnitary
  have hp (i : Fin (n + 1)) : Real.exp (hA.eigenvalues i) ≤
      Real.exp C * ∑ j, Complex.normSq (W i j) * Real.exp (hB.eigenvalues j) := by
    have hJ : Real.exp (∑ j, Complex.normSq (W i j) * hB.eigenvalues j) ≤
        ∑ j, Complex.normSq (W i j) * Real.exp (hB.eigenvalues j) :=
      convexOn_exp.map_sum_le (fun _ _ => Complex.normSq_nonneg _) (unitary_row W i)
        (fun _ _ => Set.mem_univ _)
    calc
      Real.exp (hA.eigenvalues i) ≤
        Real.exp (C + ∑ j, Complex.normSq (W i j) * hB.eigenvalues j) :=
          Real.exp_le_exp.mpr (spectral_expect_le A B hA hB C h i)
      _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left hJ (Real.exp_pos _).le
  have hsum : (∑ i, Real.exp (hA.eigenvalues i)) ≤
      Real.exp C * ∑ j, Real.exp (hB.eigenvalues j) := by
    calc
      _ ≤ ∑ i, Real.exp C * ∑ j, Complex.normSq (W i j) * Real.exp (hB.eigenvalues j) :=
        Finset.sum_le_sum (fun i _ => hp i)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [← Finset.sum_mul, unitary_column, one_mul]
  have ha : 0 < ∑ i, Real.exp (hA.eigenvalues i) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, Finset.mem_univ _⟩
  have hb : 0 < ∑ j, Real.exp (hB.eigenvalues j) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, Finset.mem_univ _⟩
  have hlog := Real.log_le_log ha hsum
  rw [Real.log_mul (Real.exp_ne_zero _) hb.ne', Real.log_exp] at hlog
  exact sub_le_iff_le_add.mpr (by simpa [logPartition, add_comm] using hlog)

private lemma bounded_subadditive {a : ℕ → ℝ} {C : ℝ} (ha₀ : a 0 = 0)
    (hC : 0 ≤ C) (h : ∀ m n, |a (m + n) - a m - a n| ≤ C) :
    Subadditive (fun n => a n + C) ∧
      BddBelow (range (fun n : ℕ => (a n + C) / (n : ℝ))) := by
  have hadd (m n : ℕ) := abs_le.mp (h m n)
  have hlow (n : ℕ) : (n : ℝ) * (a 1 - C) ≤ a n := by
    induction n with
    | zero => simp [ha₀]
    | succ n ih =>
      have hn := (hadd n 1).1
      rw [Nat.cast_succ]
      linarith
  refine ⟨fun m n => by have hn := (hadd m n).2; simpa only using
    (show a (m + n) + C ≤ a m + C + (a n + C) by linarith),
    ⟨min 0 (a 1 - C), ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n = 0
  · subst n
    simp
  · apply (min_le_right (0 : ℝ) (a 1 - C)).trans
    apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
    linarith [hlow n]

private lemma pressure_limit (a : ℕ → ℝ) (C : ℝ) (ha₀ : a 0 = 0) (hC : 0 ≤ C)
    (h : ∀ m n, |a (m + n) - a m - a n| ≤ C) :
    ∃ p : ℝ, Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 p) ∧
      ∀ n : ℕ, 0 < n → |a n / (n : ℝ) - p| ≤ C / (n : ℝ) := by
  have hneg (m n : ℕ) : |(-a (m+n)) - (-a m) - (-a n)| ≤ C := by
    convert h m n using 1
    rw [← abs_neg (a (m+n) - a m - a n)]
    congr 1
    ring
  obtain ⟨hu, hub⟩ := bounded_subadditive ha₀ hC h
  obtain ⟨hv, hvb⟩ := bounded_subadditive (a := fun n => -a n) (by simp [ha₀]) hC hneg
  have h0 := tendsto_const_div_atTop_nhds_zero_nat C
  have tl (b : ℕ → ℝ) (p : ℝ)
      (hb : Tendsto (fun n : ℕ => (b n + C) / (n : ℝ)) atTop (𝓝 p)) :
      Tendsto (fun n : ℕ => b n / (n : ℝ)) atTop (𝓝 p) := by
    simpa only [add_div, add_sub_cancel_right, sub_zero] using (hb.sub h0)
  have tu := tl a hu.lim (hu.tendsto_lim hub)
  have tv := tl (fun n => -a n) hv.lim (hv.tendsto_lim hvb)
  have heq : hu.lim = -hv.lim := tendsto_nhds_unique tu (by simpa only [neg_div, neg_neg] using tv.neg)
  refine ⟨hu.lim, tu, fun n hn => abs_le.mpr ⟨?_, ?_⟩⟩
  · have hh := hu.lim_le_div hub hn.ne'
    rw [add_div] at hh
    linarith
  · have hh := hv.lim_le_div hvb hn.ne'
    have hh' : hv.lim ≤ (-a n + C) / (n : ℝ) := hh
    rw [add_div, neg_div] at hh'
    rw [heq]
    linarith

end OMA.S_mo_383725

theorem OMA.solution : type_of% @OMA.S_mo_383725.main := by
  constructor
  · intro n A B hA hB C hAB hBA
    have h₁ := OMA.S_mo_383725.partition_le A B hA hB C hAB
    have h₂ := OMA.S_mo_383725.partition_le B A hB hA C hBA
    exact abs_le.mpr ⟨by linarith, h₁⟩
  · exact OMA.S_mo_383725.pressure_limit
