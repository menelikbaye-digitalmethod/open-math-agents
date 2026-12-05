import OMAStatements.S_arxiv_2604_11922
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Nat.Factorial.DoubleFactorial

namespace Arxiv260411922Proof

open Polynomial Filter Finset Matrix
open scoped Topology Matrix BigOperators Nat
open OMA.S_arxiv_2604_11922

/-! ### Section 1: Probabilists' Hermite polynomial identities -/

lemma derivative_hermite_and_three_term :
    ∀ n : ℕ,
      Polynomial.derivative (Polynomial.hermite (n + 1)) =
        Polynomial.C (n + 1 : ℤ) * Polynomial.hermite n := by
  intro n
  induction n with
  | zero =>
    simp [Polynomial.hermite_zero]
  | succ n ih =>
    rw [Polynomial.hermite_succ (n + 1), ih]
    rw [map_sub, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, ih]
    have hrec : Polynomial.X * Polynomial.hermite n - Polynomial.derivative (Polynomial.hermite n) =
        Polynomial.hermite (n + 1) := (Polynomial.hermite_succ n).symm
    have hcast : Polynomial.C ((n + 1 : ℕ) + 1 : ℤ) = (1 : ℤ[X]) + Polynomial.C (n + 1 : ℤ) := by
      push_cast; rw [map_add, map_one]; ring
    rw [hcast]
    calc
      Polynomial.hermite (n + 1) +
          Polynomial.X * (Polynomial.C (n + 1 : ℤ) * Polynomial.hermite n) -
          Polynomial.C (n + 1 : ℤ) * Polynomial.derivative (Polynomial.hermite n)
        = Polynomial.hermite (n + 1) +
          Polynomial.C (n + 1 : ℤ) *
            (Polynomial.X * Polynomial.hermite n - Polynomial.derivative (Polynomial.hermite n)) := by
            ring
      _ = Polynomial.hermite (n + 1) + Polynomial.C (n + 1 : ℤ) * Polynomial.hermite (n + 1) := by
            rw [hrec]
      _ = (1 + Polynomial.C (n + 1 : ℤ)) * Polynomial.hermite (n + 1) := by ring

lemma hermiteReal_zero : hermiteReal 0 = 1 := by
  simp [hermiteReal, Polynomial.hermite_zero]

lemma hermiteReal_one : hermiteReal 1 = Polynomial.X := by
  simp [hermiteReal]

lemma hermiteReal_succ (n : ℕ) :
    hermiteReal (n + 1) = Polynomial.X * hermiteReal n - Polynomial.derivative (hermiteReal n) := by
  simp [hermiteReal, Polynomial.hermite_succ, Polynomial.derivative_map]

lemma derivative_hermiteReal (n : ℕ) :
    Polynomial.derivative (hermiteReal (n + 1)) =
      Polynomial.C (n + 1 : ℝ) * hermiteReal n := by
  have h := congr_arg (Polynomial.map (Int.castRingHom ℝ)) (derivative_hermite_and_three_term n)
  simpa [hermiteReal, Polynomial.derivative_map] using h

lemma hermiteReal_three_term (n : ℕ) :
    hermiteReal (n + 2) =
      Polynomial.X * hermiteReal (n + 1) - Polynomial.C (n + 1 : ℝ) * hermiteReal n := by
  rw [hermiteReal_succ (n + 1), derivative_hermiteReal n]

lemma hermiteReal_monic (n : ℕ) : (hermiteReal n).Monic :=
  (Polynomial.hermite_monic n).map (Int.castRingHom ℝ)

lemma natDegree_hermiteReal (n : ℕ) : (hermiteReal n).natDegree = n := by
  rw [hermiteReal, (Polynomial.hermite_monic n).natDegree_map, Polynomial.natDegree_hermite]

lemma degree_hermiteReal (n : ℕ) : (hermiteReal n).degree = n := by
  rw [Polynomial.degree_eq_natDegree (hermiteReal_monic n).ne_zero, natDegree_hermiteReal]

lemma coeff_hermiteReal (n k : ℕ) :
    (hermiteReal n).coeff k = ((Polynomial.hermite n).coeff k : ℝ) := by
  simp [hermiteReal]

lemma coeff_hermiteReal_sub_one (n : ℕ) (hn : 1 ≤ n) :
    (hermiteReal n).coeff (n - 1) = 0 := by
  rw [coeff_hermiteReal]
  have hodd : Odd (n + (n - 1)) := ⟨n - 1, by omega⟩
  rw [Polynomial.coeff_hermite_of_odd_add hodd]
  simp

lemma coeff_hermiteReal_sub_two (n : ℕ) (hn : 2 ≤ n) :
    (hermiteReal n).coeff (n - 2) = -((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  rw [coeff_hermiteReal]
  have heven : Even (n + (n - 2)) := ⟨n - 1, by omega⟩
  rw [Polynomial.coeff_hermite_of_even_add heven]
  have hsub : n - (n - 2) = 2 := by omega
  rw [hsub]
  have hch : Nat.choose n (n - 2) = Nat.choose n 2 := by
    rw [← Nat.choose_symm hn]
  rw [hch, Nat.choose_two_right]
  have hcast : ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hev : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
    have h1 : ((n * (n - 1) / 2 : ℕ) : ℝ) * 2 = ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hev
    have h2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    push_cast at h1
    rw [h2] at h1
    linarith
  have hdf : ((2 - 1 : ℕ)‼ : ℤ) = 1 := by decide
  rw [show (2 : ℕ) / 2 = 1 by rfl, hdf]
  rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [hcast]
  ring

lemma christoffel_darboux (n : ℕ) (x : ℝ) :
    ∑ m ∈ Finset.range (n + 1),
      (Polynomial.eval x (hermiteReal m)) ^ 2 / (m.factorial : ℝ) =
      (Polynomial.eval x (Polynomial.derivative (hermiteReal (n + 1))) *
          Polynomial.eval x (hermiteReal n) -
        Polynomial.eval x (hermiteReal (n + 1)) *
          Polynomial.eval x (Polynomial.derivative (hermiteReal n))) / (n.factorial : ℝ) := by
  induction n with
  | zero =>
    simp [hermiteReal_zero, hermiteReal_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    cases n with
    | zero =>
      have h2 := congr_arg (Polynomial.eval x) (hermiteReal_three_term 0)
      have hd2 := congr_arg (Polynomial.eval x) (derivative_hermiteReal 1)
      simp only [hermiteReal_zero, hermiteReal_one, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.eval_zero,
        Nat.cast_zero, zero_add, one_mul] at h2 hd2 ⊢
      rw [hd2, h2]
      norm_num [Nat.factorial]
      ring
    | succ k =>
      have hd0 := congr_arg (Polynomial.eval x) (derivative_hermiteReal k)
      have hd1 := congr_arg (Polynomial.eval x) (derivative_hermiteReal (k + 1))
      have hd2 := congr_arg (Polynomial.eval x) (derivative_hermiteReal (k + 2))
      have h3a := congr_arg (Polynomial.eval x) (hermiteReal_three_term k)
      have h3b := congr_arg (Polynomial.eval x) (hermiteReal_three_term (k + 1))
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X] at hd0 hd1 hd2 h3a h3b
      have hfk1 : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      change (Polynomial.eval x (Polynomial.derivative (hermiteReal (k + 2))) *
            Polynomial.eval x (hermiteReal (k + 1)) -
          Polynomial.eval x (hermiteReal (k + 2)) *
            Polynomial.eval x (Polynomial.derivative (hermiteReal (k + 1)))) /
            ((k + 1).factorial : ℝ) +
          Polynomial.eval x (hermiteReal (k + 2)) ^ 2 / ((k + 2).factorial : ℝ) =
        (Polynomial.eval x (Polynomial.derivative (hermiteReal (k + 3))) *
            Polynomial.eval x (hermiteReal (k + 2)) -
          Polynomial.eval x (hermiteReal (k + 3)) *
            Polynomial.eval x (Polynomial.derivative (hermiteReal (k + 2)))) /
            ((k + 2).factorial : ℝ)
      rw [hd0, hd1, hd2, h3b, hfac]
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hfk1, hk2]
      push_cast at h3a ⊢
      linear_combination -((k : ℝ) + 2) * Polynomial.eval x (hermiteReal (k + 2)) * h3a

lemma christoffel_darboux_at_root {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : Polynomial.eval x (hermiteReal n) = 0) :
    ∑ m ∈ Finset.range n,
      (Polynomial.eval x (hermiteReal m)) ^ 2 / (m.factorial : ℝ) =
      (Polynomial.eval x (Polynomial.derivative (hermiteReal n))) ^ 2 / (n.factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [christoffel_darboux k x, hx, zero_mul, sub_zero]
  have hd := congr_arg (Polynomial.eval x) (derivative_hermiteReal k)
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at hd
  have hfac : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hd, hfac]
  field_simp [hk, hfk]

/-! ### Section 2: Symmetric tridiagonal Jacobi matrix, Hermite roots, and orthonormal matrix `Q` -/

noncomputable def jacobiMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i.val + 1 = j.val then Real.sqrt (j.val : ℝ)
    else if j.val + 1 = i.val then Real.sqrt (i.val : ℝ)
    else 0

lemma jacobiMatrix_isHermitian (n : ℕ) : (jacobiMatrix n).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, jacobiMatrix, Matrix.of_apply]
  by_cases h1 : j.val + 1 = i.val
  · have h2 : i.val + 1 ≠ j.val := by omega
    simp [h1, h2]
  · by_cases h2 : i.val + 1 = j.val
    · simp [h1, h2]
    · simp [h1, h2]

lemma jacobi_mulVec_apply (n : ℕ) (y : Fin n → ℝ) (i : Fin n) :
    (jacobiMatrix n).mulVec y i =
      (if h1 : 0 < i.val then Real.sqrt (i.val : ℝ) * y ⟨i.val - 1, by omega⟩ else 0) +
      (if h2 : i.val + 1 < n then Real.sqrt ((i.val + 1 : ℕ) : ℝ) * y ⟨i.val + 1, h2⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin n, jacobiMatrix n i j * y j =
      (if j.val + 1 = i.val then Real.sqrt (i.val : ℝ) * y j else 0) +
      (if i.val + 1 = j.val then Real.sqrt (j.val : ℝ) * y j else 0) := by
    intro j
    simp only [jacobiMatrix, Matrix.of_apply]
    by_cases h1 : i.val + 1 = j.val
    · have h2 : j.val + 1 ≠ i.val := by omega
      simp [h1, h2]
    · by_cases h2 : j.val + 1 = i.val
      · simp [h1, h2]
      · simp [h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · by_cases h1 : 0 < i.val
    · rw [dif_pos h1, Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
      · have heq : i.val - 1 + 1 = i.val := by omega
        simp [heq]
      · intro j _ hj
        have hne : j.val + 1 ≠ i.val := by
          intro h; apply hj; apply Fin.ext; simp; omega
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [dif_neg h1]
      apply Finset.sum_eq_zero
      intro j _
      have hne : j.val + 1 ≠ i.val := by omega
      simp [hne]
  · by_cases h2 : i.val + 1 < n
    · rw [dif_pos h2, Finset.sum_eq_single ⟨i.val + 1, h2⟩]
      · simp
      · intro j _ hj
        have hne : i.val + 1 ≠ j.val := by
          intro h; apply hj; exact Fin.ext h.symm
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [dif_neg h2]
      apply Finset.sum_eq_zero
      intro j _
      have hne : i.val + 1 ≠ j.val := by omega
      simp [hne]

lemma jacobi_eigenvector_formula {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} {y : Fin n → ℝ}
    (hy : (jacobiMatrix n).mulVec y = lam • y) :
    (∀ m (hm : m < n),
      y ⟨m, hm⟩ = y ⟨0, hn⟩ * Polynomial.eval lam (hermiteReal m) / Real.sqrt (m.factorial : ℝ)) ∧
    (y ⟨0, hn⟩ ≠ 0 → Polynomial.eval lam (hermiteReal n) = 0) := by
  have hrec : ∀ m (hm : m < n),
      y ⟨m, hm⟩ = y ⟨0, hn⟩ * Polynomial.eval lam (hermiteReal m) / Real.sqrt (m.factorial : ℝ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      match m with
      | 0 =>
        simp [hermiteReal_zero]
      | 1 =>
        have h0 := congr_fun hy ⟨0, hn⟩
        rw [jacobi_mulVec_apply] at h0
        simp only [Pi.smul_apply, smul_eq_mul, lt_self_iff_false, dite_false, zero_add,
          hm, dite_true, Nat.cast_one, Real.sqrt_one, one_mul] at h0
        simp [hermiteReal_one, h0, mul_comm]
      | k + 2 =>
        have hk1 : k + 1 < n := by omega
        have hk0 : k < n := by omega
        have hrow := congr_fun hy ⟨k + 1, hk1⟩
        rw [jacobi_mulVec_apply] at hrow
        simp only [Pi.smul_apply, smul_eq_mul, Nat.succ_pos, dite_true, Nat.add_sub_cancel,
          hm] at hrow
        have hyk := ih k (by omega) hk0
        have hyk1 := ih (k + 1) (by omega) hk1
        have h3 := congr_arg (Polynomial.eval lam) (hermiteReal_three_term k)
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_C] at h3
        have hs1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hs2 : Real.sqrt ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hfk : Real.sqrt (k.factorial : ℝ) ≠ 0 :=
          Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
        have hfk1 : Real.sqrt ((k + 1).factorial : ℝ) =
            Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (k.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
        have hfk2 : Real.sqrt ((k + 2).factorial : ℝ) =
            Real.sqrt ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
        have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (by positivity)
        rw [h3, hfk2, hfk1]
        have hsolve : Real.sqrt ((k + 2 : ℕ) : ℝ) * y ⟨k + 2, hm⟩ =
            lam * y ⟨k + 1, hk1⟩ - Real.sqrt ((k + 1 : ℕ) : ℝ) * y ⟨k, hk0⟩ := by linarith
        rw [hyk1, hyk, hfk1] at hsolve
        field_simp [hs1, hs2, hfk] at hsolve ⊢
        push_cast at hsq1 hsolve ⊢
        rw [hsq1] at hsolve
        linarith
  refine ⟨hrec, ?_⟩
  intro hy0
  have hlast := congr_fun hy ⟨n - 1, by omega⟩
  rw [jacobi_mulVec_apply] at hlast
  have hnot : ¬ (n - 1 + 1 < n) := by omega
  simp only [Pi.smul_apply, smul_eq_mul, hnot, dite_false, add_zero] at hlast
  match n, hn with
  | 1, _ =>
    rw [hermiteReal_one, Polynomial.eval_X]
    have h0 : lam * y ⟨0, by omega⟩ = 0 := by
      have hlast' : (0 : ℝ) = lam * y ⟨0, by omega⟩ := by
        simpa only [Nat.sub_self, lt_self_iff_false, dite_false] using hlast
      exact hlast'.symm
    exact (mul_eq_zero.mp h0).resolve_right hy0
  | k + 2, _ =>
    have hpos_k : 0 < k + 2 - 1 := by omega
    have hlast' : Real.sqrt ((k + 1 : ℕ) : ℝ) * y ⟨k, by omega⟩ =
        lam * y ⟨k + 1, by omega⟩ := by
      rw [dif_pos hpos_k] at hlast
      have hidx0 : (⟨k + 2 - 1 - 1, by omega⟩ : Fin (k + 2)) = ⟨k, by omega⟩ := Fin.ext rfl
      have hidx1 : (⟨k + 2 - 1, by omega⟩ : Fin (k + 2)) = ⟨k + 1, by omega⟩ := Fin.ext rfl
      have hsub1 : k + 2 - 1 = k + 1 := by omega
      rw [hidx0, hidx1, hsub1] at hlast
      exact hlast
    have hyk := hrec k (by omega)
    have hyk1 := hrec (k + 1) (by omega)
    rw [hyk, hyk1] at hlast'
    have h3 := congr_arg (Polynomial.eval lam) (hermiteReal_three_term k)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C] at h3
    rw [h3]
    have hs1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfk : Real.sqrt (k.factorial : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
    have hfk1 : Real.sqrt ((k + 1).factorial : ℝ) =
        Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
    have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) :=
      Real.sq_sqrt (by positivity)
    rw [hfk1] at hlast'
    field_simp [hs1, hfk] at hlast'
    push_cast at hsq1 hlast' ⊢
    rw [hsq1] at hlast'
    linarith [hlast']

lemma jacobiSym (n : ℕ) :
    (Matrix.toEuclideanLin (jacobiMatrix n)).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (jacobiMatrix_isHermitian n)

noncomputable def jacobiEigBasis (n : ℕ) : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (jacobiSym n).eigenvectorBasis (by simp)

noncomputable def hermiteRoots (n : ℕ) (i : Fin n) : ℝ :=
  (jacobiSym n).eigenvalues (by simp) (Fin.rev i)

lemma jacobi_mulVec_eigBasis (n : ℕ) (i : Fin n) :
    (jacobiMatrix n).mulVec (jacobiEigBasis n (Fin.rev i)).ofLp =
      hermiteRoots n i • (jacobiEigBasis n (Fin.rev i)).ofLp := by
  have h := (jacobiSym n).apply_eigenvectorBasis (by simp) (Fin.rev i)
  ext k
  have hk := congr_arg (fun v : EuclideanSpace ℝ (Fin n) => v.ofLp k) h
  exact hk

lemma hermiteRoots_eval_zero {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    Polynomial.eval (hermiteRoots n i) (hermiteReal n) = 0 := by
  have hv := jacobi_mulVec_eigBasis n i
  obtain ⟨hform, hroot⟩ := jacobi_eigenvector_formula hn hv
  apply hroot
  intro h0
  have hzero : jacobiEigBasis n (Fin.rev i) = 0 := by
    ext m
    simpa [h0] using hform m.val m.isLt
  have hnorm : ‖jacobiEigBasis n (Fin.rev i)‖ = 1 := (jacobiEigBasis n).orthonormal.1 _
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm

lemma hermiteRoots_strictMono {n : ℕ} (hn : 1 ≤ n) : StrictMono (hermiteRoots n) := by
  have hmono : Monotone (hermiteRoots n) := by
    intro i j hij
    exact (jacobiSym n).eigenvalues_antitone (by simp) (Fin.rev_le_rev.mpr hij)
  refine hmono.strictMono_of_injective ?_
  intro i j hij
  by_contra hne
  have hne' : Fin.rev i ≠ Fin.rev j := fun h => hne (Fin.rev_injective h)
  have horth : inner ℝ (jacobiEigBasis n (Fin.rev i)) (jacobiEigBasis n (Fin.rev j)) = 0 :=
    (jacobiEigBasis n).orthonormal.2 hne'
  obtain ⟨hi_form, _⟩ := jacobi_eigenvector_formula hn (jacobi_mulVec_eigBasis n i)
  obtain ⟨hj_form, _⟩ := jacobi_eigenvector_formula hn (jacobi_mulVec_eigBasis n j)
  have hi0 : (jacobiEigBasis n (Fin.rev i)).ofLp ⟨0, hn⟩ ≠ 0 := by
    intro h0
    have hz : jacobiEigBasis n (Fin.rev i) = 0 := by ext m; simpa [h0] using hi_form m.val m.isLt
    have h1 := (jacobiEigBasis n).orthonormal.1 (Fin.rev i)
    rw [hz, norm_zero] at h1; norm_num at h1
  have hj0 : (jacobiEigBasis n (Fin.rev j)).ofLp ⟨0, hn⟩ ≠ 0 := by
    intro h0
    have hz : jacobiEigBasis n (Fin.rev j) = 0 := by ext m; simpa [h0] using hj_form m.val m.isLt
    have h1 := (jacobiEigBasis n).orthonormal.1 (Fin.rev j)
    rw [hz, norm_zero] at h1; norm_num at h1
  have hscale : jacobiEigBasis n (Fin.rev j) =
      ((jacobiEigBasis n (Fin.rev j)).ofLp ⟨0, hn⟩ / (jacobiEigBasis n (Fin.rev i)).ofLp ⟨0, hn⟩) •
        jacobiEigBasis n (Fin.rev i) := by
    ext m
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [hi_form m.val m.isLt, hj_form m.val m.isLt, hij]
    field_simp [hi0]
  rw [hscale, real_inner_smul_right, real_inner_self_eq_norm_sq,
    (jacobiEigBasis n).orthonormal.1 (Fin.rev i)] at horth
  simp only [one_pow, mul_one, div_eq_zero_iff] at horth
  rcases horth with h | h
  · exact hj0 h
  · exact hi0 h

lemma rootPoly_monic {n : ℕ} (r : Fin n → ℝ) : (rootPoly r).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)

lemma natDegree_rootPoly {n : ℕ} (r : Fin n → ℝ) : (rootPoly r).natDegree = n := by
  unfold rootPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
  simp

lemma eval_rootPoly {n : ℕ} (r : Fin n → ℝ) (x : ℝ) :
    Polynomial.eval x (rootPoly r) = ∏ i : Fin n, (x - r i) := by
  simp [rootPoly, Polynomial.eval_prod]

lemma rootPoly_eq_of_roots {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    {r : Fin n → ℝ} (hinj : Function.Injective r) (hroots : ∀ i, Polynomial.eval (r i) p = 0) :
    rootPoly r = p := by
  have hsub_deg : (rootPoly r - p).degree < (Finset.univ : Finset (Fin n)).card := by
    have hle : (rootPoly r - p).degree < n := by
      have h1 : (rootPoly r).coeff n = 1 := by
        have hlc : (rootPoly r).coeff (rootPoly r).natDegree = 1 := rootPoly_monic r
        simpa [natDegree_rootPoly r] using hlc
      have h2 : p.coeff n = 1 := by
        have hlc : p.coeff p.natDegree = 1 := hp
        simpa [hdeg] using hlc
      have hle_deg : (rootPoly r - p).degree ≤ n := by
        refine le_trans (Polynomial.degree_sub_le _ _) (max_le ?_ ?_)
        · rw [Polynomial.degree_eq_natDegree (rootPoly_monic r).ne_zero, natDegree_rootPoly]
        · rw [Polynomial.degree_eq_natDegree hp.ne_zero, hdeg]
      refine lt_of_le_of_ne hle_deg ?_
      intro heq
      have hne0 : rootPoly r - p ≠ 0 := by intro h0; simp [h0] at heq
      have hnd : (rootPoly r - p).natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some heq
      have hcn : (rootPoly r - p).coeff n ≠ 0 := by
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne0
        rwa [Polynomial.leadingCoeff, hnd] at hlc
      simp [h1, h2] at hcn
    simpa using hle
  have hzero := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero
    (f := rootPoly r - p) (s := Finset.univ) (v := r) hinj.injOn hsub_deg (fun i _ => by
      simp [eval_rootPoly, hroots i, Finset.prod_eq_zero (Finset.mem_univ i)])
  exact sub_eq_zero.mp hzero

lemma rootPoly_hermiteRoots {n : ℕ} (hn : 1 ≤ n) :
    rootPoly (hermiteRoots n) = hermiteReal n :=
  rootPoly_eq_of_roots (hermiteReal_monic n) (natDegree_hermiteReal n)
    (hermiteRoots_strictMono hn).injective (hermiteRoots_eval_zero hn)

lemma strictMono_eq_of_rootPoly_eq {n : ℕ} {r₁ r₂ : Fin n → ℝ}
    (h1 : StrictMono r₁) (h2 : StrictMono r₂) (heq : rootPoly r₁ = rootPoly r₂) :
    r₁ = r₂ := by
  have hset : Set.range r₁ = Set.range r₂ := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      have h0 : Polynomial.eval (r₁ i) (rootPoly r₂) = 0 := by
        rw [← heq, eval_rootPoly]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
      rw [eval_rootPoly, Finset.prod_eq_zero_iff] at h0
      obtain ⟨j, _, hj⟩ := h0
      exact ⟨j, (sub_eq_zero.mp hj).symm⟩
    · rintro ⟨j, rfl⟩
      have h0 : Polynomial.eval (r₂ j) (rootPoly r₁) = 0 := by
        rw [heq, eval_rootPoly]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
      rw [eval_rootPoly, Finset.prod_eq_zero_iff] at h0
      obtain ⟨i, _, hi⟩ := h0
      exact ⟨i, (sub_eq_zero.mp hi).symm⟩
  have hcard_lt : ∀ {r : Fin n → ℝ}, StrictMono r → ∀ i : Fin n,
      (Finset.univ.filter (fun k => r k < r i)).card = i.val := by
    intro r hr i
    have hf : Finset.univ.filter (fun k => r k < r i) = Finset.univ.filter (fun k : Fin n => k < i) := by
      ext k; simp [hr.lt_iff_lt]
    rw [hf]
    have hbij : (Finset.univ.filter (fun k : Fin n => k < i)).card = (Finset.range i.val).card := by
      refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      · intro a _ b _ hab; exact Fin.ext hab
      · intro m hm
        have hm' : m < i.val := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_trans hm' i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
    rw [hbij, Finset.card_range]
  ext i
  have hmem : r₁ i ∈ Set.range r₂ := by rw [← hset]; exact ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := hmem
  have hij : i = j := by
    apply Fin.ext
    rw [← hcard_lt h1 i, ← hcard_lt h2 j]
    have himg1 : (Finset.univ.filter (fun k => r₁ k < r₁ i)).image r₁ =
        (Finset.univ.image r₁).filter (fun x => x < r₁ i) := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, rfl⟩, hk⟩
      · rintro ⟨⟨k, rfl⟩, hk⟩; exact ⟨k, hk, rfl⟩
    have himg2 : (Finset.univ.filter (fun k => r₂ k < r₂ j)).image r₂ =
        (Finset.univ.image r₂).filter (fun x => x < r₂ j) := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, rfl⟩, hk⟩
      · rintro ⟨⟨k, rfl⟩, hk⟩; exact ⟨k, hk, rfl⟩
    have hfinset_eq : Finset.univ.image r₁ = Finset.univ.image r₂ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact Set.ext_iff.mp hset x
    rw [← Finset.card_image_of_injective _ h1.injective, himg1,
      ← Finset.card_image_of_injective _ h2.injective, himg2, hfinset_eq, hj]
  rw [← hij] at hj
  exact hj.symm

lemma vieta_rootPoly_coeffs {n : ℕ} (r : Fin n → ℝ) :
    (1 ≤ n → (rootPoly r).coeff (n - 1) = - ∑ i : Fin n, r i) ∧
    (2 ≤ n → (rootPoly r).coeff (n - 2) =
      ((∑ i : Fin n, r i) ^ 2 - ∑ i : Fin n, (r i) ^ 2) / 2) := by
  have hgeneral : ∀ (s : Finset (Fin n)),
      let p : ℝ[X] := ∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))
      (1 ≤ s.card → p.coeff (s.card - 1) = - ∑ i ∈ s, r i) ∧
      (2 ≤ s.card → p.coeff (s.card - 2) =
        ((∑ i ∈ s, r i) ^ 2 - ∑ i ∈ s, (r i) ^ 2) / 2) ∧
      p.coeff s.card = 1 ∧
      ∀ k, s.card < k → p.coeff k = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun h => by simp at h, fun h => by simp at h, by simp, fun k hk => ?_⟩
      simp only [Finset.card_empty] at hk
      simp [Polynomial.coeff_one, Nat.ne_of_gt hk]
    | insert a s ha ih =>
      obtain ⟨ih1, ih2, ihlead, ihgt⟩ := ih
      have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
      have hprod : ∏ i ∈ insert a s, (Polynomial.X - Polynomial.C (r i)) =
          (Polynomial.X - Polynomial.C (r a)) * ∏ i ∈ s, (Polynomial.X - Polynomial.C (r i)) :=
        Finset.prod_insert ha
      have hcoeff : ∀ k : ℕ,
          (∏ i ∈ insert a s, (Polynomial.X - Polynomial.C (r i))).coeff k =
          (if 1 ≤ k then (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).coeff (k - 1) else 0) -
            r a * (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).coeff k := by
        intro k
        rw [hprod, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        cases k with
        | zero => simp
        | succ m => simp [Polynomial.coeff_X_mul]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro _
        rw [hcard, Nat.add_sub_cancel, hcoeff s.card]
        by_cases hs : s.card = 0
        · rw [hs]
          have hse : s = ∅ := Finset.card_eq_zero.mp hs
          simp [hse]
        · have hs1 : 1 ≤ s.card := by omega
          simp only [hs1, ite_true, ih1 hs1, ihlead, Finset.sum_insert ha]
          ring
      · intro h2
        rw [hcard] at h2 ⊢
        have hs1 : 1 ≤ s.card := by omega
        have hsub : s.card + 1 - 2 = s.card - 1 := by omega
        rw [hsub, hcoeff (s.card - 1)]
        by_cases hs2 : 2 ≤ s.card
        · have hpos : 1 ≤ s.card - 1 := by omega
          have hsub2 : s.card - 1 - 1 = s.card - 2 := by omega
          simp only [hpos, ite_true, hsub2, ih2 hs2, ih1 hs1, Finset.sum_insert ha]
          ring
        · have hs_eq : s.card = 1 := by omega
          obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hs_eq
          simp only [Finset.card_singleton, Nat.sub_self, Nat.not_le_of_lt Nat.zero_lt_one,
            ite_false, zero_sub, Finset.prod_singleton, Polynomial.coeff_sub,
            Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, Finset.sum_insert ha,
            Finset.sum_singleton]
          ring
      · rw [hcard, hcoeff (s.card + 1)]
        simp only [Nat.le_add_left, ite_true, Nat.add_sub_cancel, ihlead,
          ihgt (s.card + 1) (Nat.lt_succ_self _), mul_zero, sub_zero]
      · intro k hk
        rw [hcard] at hk
        rw [hcoeff k]
        have hpos : 1 ≤ k := by omega
        simp only [hpos, ite_true, ihgt (k - 1) (by omega), ihgt k (by omega), mul_zero, sub_zero]
  have hg := hgeneral Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hg
  exact ⟨hg.1, hg.2.1⟩

lemma hermiteRoots_sum_and_sq {n : ℕ} (hn : 2 ≤ n) :
    (∑ i : Fin n, hermiteRoots n i = 0) ∧
    (∑ i : Fin n, (hermiteRoots n i) ^ 2 = (n : ℝ) * ((n : ℝ) - 1)) := by
  have h1 : 1 ≤ n := by omega
  have hrp := rootPoly_hermiteRoots h1
  have hv := vieta_rootPoly_coeffs (hermiteRoots n)
  have hsum : ∑ i : Fin n, hermiteRoots n i = 0 := by
    have hc := hv.1 h1
    rw [hrp, coeff_hermiteReal_sub_one n h1] at hc
    linarith
  have hsq : ∑ i : Fin n, (hermiteRoots n i) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) := by
    have hc := hv.2 hn
    rw [hrp, coeff_hermiteReal_sub_two n hn, hsum] at hc
    linarith
  exact ⟨hsum, hsq⟩

lemma exists_normalizedHermiteRoots {n : ℕ} (hn : 2 ≤ n) :
    ∃ h : Fin n → ℝ, IsNormalizedHermiteRoots n h := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let c : ℝ := Real.sqrt ((n : ℝ) - 1)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc_sq : c ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt (by linarith)
  refine ⟨fun i => hermiteRoots n i / c, ?_, ?_, ?_, ⟨c, hc_pos, ?_⟩⟩
  · intro i j hij
    exact div_lt_div_of_pos_right (hermiteRoots_strictMono (by omega) hij) hc_pos
  · rw [← Finset.sum_div, (hermiteRoots_sum_and_sq hn).1, zero_div]
  · simp_rw [div_pow, ← Finset.sum_div, (hermiteRoots_sum_and_sq hn).2, hc_sq]
    have hne : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hne]
  · intro i
    rw [mul_div_cancel₀ _ hc_pos.ne']
    exact hermiteRoots_eval_zero (by omega) i

lemma normalizedHermiteRoots_eq_scale {n : ℕ} (hn : 2 ≤ n) {h : Fin n → ℝ}
    (hh : IsNormalizedHermiteRoots n h) :
    ∃ c : ℝ, 0 < c ∧ (fun i => c * h i) = hermiteRoots n := by
  obtain ⟨hmono, _, _, c, hc_pos, heval⟩ := hh
  refine ⟨c, hc_pos, ?_⟩
  have hmono_c : StrictMono (fun i => c * h i) := fun i j hij =>
    mul_lt_mul_of_pos_left (hmono hij) hc_pos
  have hrp : rootPoly (fun i => c * h i) = hermiteReal n :=
    rootPoly_eq_of_roots (hermiteReal_monic n) (natDegree_hermiteReal n)
      hmono_c.injective heval
  exact strictMono_eq_of_rootPoly_eq hmono_c (hermiteRoots_strictMono (by omega))
    (hrp.trans (rootPoly_hermiteRoots (by omega)).symm)

lemma deriv_rootPoly_eval {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    Polynomial.eval (r i) (Polynomial.derivative (rootPoly r)) =
      ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
  rw [rootPoly, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single i]
  · simp only [Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, mul_one, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  · intro j _ hji
    simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    have hmem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
    rw [Finset.prod_eq_zero hmem (sub_self _), zero_mul]
  · intro h; exact (h (Finset.mem_univ i)).elim

lemma deriv_hermiteReal_eval_ne_zero {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    Polynomial.eval (hermiteRoots n i) (Polynomial.derivative (hermiteReal n)) ≠ 0 := by
  rw [← rootPoly_hermiteRoots hn, deriv_rootPoly_eval, Finset.prod_ne_zero_iff]
  intro j hj
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  exact sub_ne_zero.mpr (fun h => hne ((hermiteRoots_strictMono hn).injective h.symm))

noncomputable def hermiteQ (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun m i =>
    Real.sqrt (n.factorial : ℝ) / Real.sqrt (m.val.factorial : ℝ) *
      (Polynomial.eval (hermiteRoots n i) (hermiteReal m.val) /
        Polynomial.eval (hermiteRoots n i) (Polynomial.derivative (hermiteReal n)))

lemma hermiteQ_col_eq_pm_eigBasis {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ m : Fin n, hermiteQ n m i = s * (jacobiEigBasis n (Fin.rev i)).ofLp m := by
  have hv := jacobi_mulVec_eigBasis n i
  obtain ⟨hform, _⟩ := jacobi_eigenvector_formula hn hv
  have hroot := hermiteRoots_eval_zero hn i
  have hcd := christoffel_darboux_at_root hn hroot
  have hnorm_sq : ∑ m : Fin n, ((jacobiEigBasis n (Fin.rev i)).ofLp m) ^ 2 = 1 := by
    have h1 := (jacobiEigBasis n).orthonormal.1 (Fin.rev i)
    have h2 : ‖jacobiEigBasis n (Fin.rev i)‖ ^ 2 = 1 := by rw [h1]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h2
    simp only [Real.norm_eq_abs, sq_abs] at h2
    exact h2
  have hsum_eq : ∑ m : Fin n, ((jacobiEigBasis n (Fin.rev i)).ofLp m) ^ 2 =
      ((jacobiEigBasis n (Fin.rev i)).ofLp ⟨0, hn⟩) ^ 2 *
        ((Polynomial.eval (hermiteRoots n i) (Polynomial.derivative (hermiteReal n))) ^ 2 /
          (n.factorial : ℝ)) := by
    have hterm : ∀ m : Fin n,
        ((jacobiEigBasis n (Fin.rev i)).ofLp m) ^ 2 =
          ((jacobiEigBasis n (Fin.rev i)).ofLp ⟨0, hn⟩) ^ 2 *
            ((Polynomial.eval (hermiteRoots n i) (hermiteReal m.val)) ^ 2 /
              (m.val.factorial : ℝ)) := by
      intro m
      rw [hform m.val m.isLt, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    rw [Finset.sum_congr rfl (fun m _ => hterm m), ← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun m => (Polynomial.eval (hermiteRoots n i) (hermiteReal m)) ^ 2 /
      (m.factorial : ℝ))]
    exact hcd
  rw [hnorm_sq] at hsum_eq
  set a : ℝ := (jacobiEigBasis n (Fin.rev i)).ofLp ⟨0, hn⟩
  set b : ℝ := Real.sqrt (n.factorial : ℝ) /
    Polynomial.eval (hermiteRoots n i) (Polynomial.derivative (hermiteReal n))
  have hd_ne : Polynomial.eval (hermiteRoots n i) (Polynomial.derivative (hermiteReal n)) ≠ 0 :=
    deriv_hermiteReal_eval_ne_zero hn i
  have hfn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hab_sq : (a / b) ^ 2 = 1 := by
    have hb_sq : b ^ 2 = (n.factorial : ℝ) /
        (Polynomial.eval (hermiteRoots n i) (Polynomial.derivative (hermiteReal n))) ^ 2 := by
      simp only [b, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [div_pow, hb_sq]
    have h1 : a ^ 2 * (Polynomial.eval (hermiteRoots n i) (Polynomial.derivative (hermiteReal n))) ^ 2 /
        (n.factorial : ℝ) = 1 := by
      have : a ^ 2 * ((Polynomial.eval (hermiteRoots n i) (Polynomial.derivative (hermiteReal n))) ^ 2 /
          (n.factorial : ℝ)) = 1 := hsum_eq.symm
      linarith [mul_div_assoc (a ^ 2)
        ((Polynomial.eval (hermiteRoots n i) (Polynomial.derivative (hermiteReal n))) ^ 2)
        (n.factorial : ℝ)]
    field_simp [hd_ne, hfn_ne] at h1 ⊢
    linarith
  have hab : a / b = 1 ∨ a / b = -1 := sq_eq_one_iff.mp hab_sq
  have hb_ne : b ≠ 0 :=
    div_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))) hd_ne
  refine ⟨a / b, hab, fun m => ?_⟩
  have ha_eq : b = (a / b) * a := by
    rcases hab with h | h
    · have : a = b := (div_eq_one_iff_eq hb_ne).mp h
      rw [h, one_mul, this]
    · have h' : a = (-1) * b := (div_eq_iff hb_ne).mp h
      rw [h, h']; ring
  simp only [hermiteQ, Matrix.of_apply]
  rw [hform m.val m.isLt]
  have hstep1 : Real.sqrt (n.factorial : ℝ) / Real.sqrt (m.val.factorial : ℝ) *
      (Polynomial.eval (hermiteRoots n i) (hermiteReal m.val) /
        Polynomial.eval (hermiteRoots n i) (Polynomial.derivative (hermiteReal n))) =
      b * (Polynomial.eval (hermiteRoots n i) (hermiteReal m.val) /
        Real.sqrt (m.val.factorial : ℝ)) := by
    simp only [b]; ring
  rw [hstep1]
  conv_lhs => rw [ha_eq]
  ring

lemma hermiteQ_transpose_mul_self {n : ℕ} (hn : 1 ≤ n) :
    (hermiteQ n)ᵀ * hermiteQ n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    obtain ⟨si, hsi, hcol_i⟩ := hermiteQ_col_eq_pm_eigBasis hn i
    simp_rw [hcol_i]
    have hinner : ∑ m : Fin n,
        (si * (jacobiEigBasis n (Fin.rev i)).ofLp m) *
          (si * (jacobiEigBasis n (Fin.rev i)).ofLp m) =
        (si * si) * inner ℝ (jacobiEigBasis n (Fin.rev i)) (jacobiEigBasis n (Fin.rev i)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _; ring
    rw [hinner, real_inner_self_eq_norm_sq, (jacobiEigBasis n).orthonormal.1 (Fin.rev i),
      one_pow, mul_one]
    simp only [ite_true]
    rcases hsi with rfl | rfl <;> norm_num
  · obtain ⟨si, _, hcol_i⟩ := hermiteQ_col_eq_pm_eigBasis hn i
    obtain ⟨sj, _, hcol_j⟩ := hermiteQ_col_eq_pm_eigBasis hn j
    simp_rw [hcol_i, hcol_j]
    have hinner : ∑ m : Fin n,
        (si * (jacobiEigBasis n (Fin.rev i)).ofLp m) *
          (sj * (jacobiEigBasis n (Fin.rev j)).ofLp m) =
        (si * sj) * inner ℝ (jacobiEigBasis n (Fin.rev i)) (jacobiEigBasis n (Fin.rev j)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _; ring
    have hne' : Fin.rev i ≠ Fin.rev j := fun h => hij (Fin.rev_injective h)
    rw [hinner, (jacobiEigBasis n).orthonormal.2 hne', mul_zero, if_neg hij]

lemma hermiteQ_mul_transpose {n : ℕ} (hn : 1 ≤ n) :
    hermiteQ n * (hermiteQ n)ᵀ = 1 :=
  mul_eq_one_comm.mp (hermiteQ_transpose_mul_self hn)

lemma hermiteQ_last_row {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    hermiteQ n ⟨n - 1, by omega⟩ i = 1 / Real.sqrt (n : ℝ) := by
  simp only [hermiteQ, Matrix.of_apply]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  have hd := congr_arg (Polynomial.eval (hermiteRoots (k + 1) i)) (derivative_hermiteReal k)
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at hd
  have hd_ne : Polynomial.eval (hermiteRoots (k + 1) i) (Polynomial.derivative (hermiteReal (k + 1))) ≠ 0 :=
    deriv_hermiteReal_eval_ne_zero (by omega) i
  have hhe_ne : Polynomial.eval (hermiteRoots (k + 1) i) (hermiteReal k) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hd; exact hd_ne hd
  rw [hd]
  have hfac : Real.sqrt ((k + 1).factorial : ℝ) =
      Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
  have hfk : Real.sqrt (k.factorial : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
  have hk1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) :=
    Real.sq_sqrt (by positivity)
  rw [hfac]
  field_simp [hfk, hk1, hhe_ne]
  push_cast at hsq ⊢
  rw [hsq]

/-! ### Section 3: Backward heat operator `heatOp` and `finiteFreeAddConv` with `He_n` -/

noncomputable def heatOp (n : ℕ) (f : ℝ[X]) : ℝ[X] :=
  ∑ m ∈ Finset.range (n / 2 + 1),
    Polynomial.C (((-1 / 2 : ℝ) ^ m) / (m.factorial : ℝ)) * (Polynomial.derivative^[2 * m] f)

lemma heatOp_add (n : ℕ) (f g : ℝ[X]) : heatOp n (f + g) = heatOp n f + heatOp n g := by
  unfold heatOp
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  have hlin : Polynomial.derivative^[2 * m] (f + g) =
      Polynomial.derivative^[2 * m] f + Polynomial.derivative^[2 * m] g := by
    induction (2 * m) with
    | zero => simp
    | succ t ih => simp [Function.iterate_succ_apply', ih]
  rw [hlin, mul_add]

lemma heatOp_smul (n : ℕ) (c : ℝ) (f : ℝ[X]) :
    heatOp n (Polynomial.C c * f) = Polynomial.C c * heatOp n f := by
  unfold heatOp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hlin : Polynomial.derivative^[2 * m] (Polynomial.C c * f) =
      Polynomial.C c * Polynomial.derivative^[2 * m] f := by
    induction (2 * m) with
    | zero => simp
    | succ t ih => simp [Function.iterate_succ_apply', ih]
  rw [hlin]; ring

lemma heatOp_sub (n : ℕ) (f g : ℝ[X]) : heatOp n (f - g) = heatOp n f - heatOp n g := by
  have hneg : f - g = f + Polynomial.C (-1 : ℝ) * g := by simp [sub_eq_add_neg]
  rw [hneg, heatOp_add, heatOp_smul]
  simp [sub_eq_add_neg]

lemma heatOp_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → ℝ[X]) :
    heatOp n (∑ i ∈ s, f i) = ∑ i ∈ s, heatOp n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, heatOp]
    apply Finset.sum_eq_zero
    intro m _
    have h0 : Polynomial.derivative^[2 * m] (0 : ℝ[X]) = 0 := by
      induction (2 * m) with
      | zero => simp
      | succ t ih => simp [Function.iterate_succ_apply', ih]
    rw [h0, mul_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, heatOp_add, ih, Finset.sum_insert ha]

lemma doubleFactorial_mul_two_pow_factorial (m : ℕ) :
    ((2 * m - 1)‼ : ℕ) * (2 ^ m * m.factorial) = (2 * m).factorial := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [h1, Nat.doubleFactorial_add_one]
    have h2 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]; ring
    rw [h2, ← ih, pow_succ, Nat.factorial_succ]
    ring

lemma coeff_hermiteReal_sub_even (n m : ℕ) (hm : 2 * m ≤ n) :
    (hermiteReal n).coeff (n - 2 * m) =
      ((-1 / 2 : ℝ) ^ m / (m.factorial : ℝ)) *
        ((n.factorial : ℝ) / ((n - 2 * m).factorial : ℝ)) := by
  rw [coeff_hermiteReal]
  have hev : Even (n + (n - 2 * m)) := ⟨n - m, by omega⟩
  rw [Polynomial.coeff_hermite_of_even_add hev]
  have hsub : n - (n - 2 * m) = 2 * m := by omega
  rw [hsub, Nat.mul_div_cancel_left m (by omega : 0 < 2)]
  have hch : Nat.choose n (n - 2 * m) = Nat.choose n (2 * m) := by
    rw [← Nat.choose_symm hm]
  rw [hch]
  have hch_fac := Nat.choose_mul_factorial_mul_factorial hm
  have hdf := doubleFactorial_mul_two_pow_factorial m
  have hch_R : (Nat.choose n (2 * m) : ℝ) * ((2 * m).factorial : ℝ) * ((n - 2 * m).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast hch_fac
  have hdf_R : ((2 * m - 1)‼ : ℝ) * ((2 : ℝ) ^ m * (m.factorial : ℝ)) = ((2 * m).factorial : ℝ) := by
    exact_mod_cast hdf
  have hprod_R : ((2 * m - 1)‼ : ℝ) * (Nat.choose n (2 * m) : ℝ) *
      ((2 : ℝ) ^ m * (m.factorial : ℝ)) * ((n - 2 * m).factorial : ℝ) = (n.factorial : ℝ) := by
    calc
      ((2 * m - 1)‼ : ℝ) * (Nat.choose n (2 * m) : ℝ) *
          ((2 : ℝ) ^ m * (m.factorial : ℝ)) * ((n - 2 * m).factorial : ℝ)
        = (Nat.choose n (2 * m) : ℝ) *
          (((2 * m - 1)‼ : ℝ) * ((2 : ℝ) ^ m * (m.factorial : ℝ))) *
          ((n - 2 * m).factorial : ℝ) := by ring
      _ = (Nat.choose n (2 * m) : ℝ) * ((2 * m).factorial : ℝ) * ((n - 2 * m).factorial : ℝ) := by
          rw [hdf_R]
      _ = (n.factorial : ℝ) := hch_R
  have hnm : ((n - 2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm_fac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2p : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hneg : (-1 / 2 : ℝ) ^ m = (-1 : ℝ) ^ m / (2 : ℝ) ^ m := by
    rw [show (-1 / 2 : ℝ) = (-1 : ℝ) / (2 : ℝ) by ring, div_pow]
  rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Int.cast_natCast, hneg]
  field_simp [hnm, hm_fac, h2p]
  linear_combination hprod_R

lemma coeff_iterate_derivative_eq (f : ℝ[X]) (k d : ℕ) :
    (Polynomial.derivative^[k] f).coeff d =
      (((d + k).factorial : ℝ) / (d.factorial : ℝ)) * f.coeff (d + k) := by
  rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
  have hdesc : (Nat.descFactorial (d + k) k : ℝ) * (d.factorial : ℝ) = ((d + k).factorial : ℝ) := by
    have h := Nat.factorial_mul_descFactorial (Nat.le_add_left k d)
    have h1 : d + k - k = d := Nat.add_sub_cancel d k
    rw [h1] at h
    have h' : Nat.descFactorial (d + k) k * d.factorial = (d + k).factorial := by
      rw [mul_comm]; exact h
    exact_mod_cast h'
  have hd : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [show (Nat.descFactorial (d + k) k : ℝ) = ((d + k).factorial : ℝ) / (d.factorial : ℝ) by
    exact eq_div_of_mul_eq hd hdesc]

lemma finiteFreeAddConv_hermiteReal (n : ℕ) (f : ℝ[X]) (hdeg : f.natDegree ≤ n) :
    finiteFreeAddConv n f (hermiteReal n) = heatOp n f := by
  ext d
  by_cases hd : d ≤ n
  · have hlhs : (finiteFreeAddConv n f (hermiteReal n)).coeff d =
        ∑ i ∈ Finset.range (n - d + 1),
          ((Nat.factorial (n - i) * Nat.factorial (n - ((n - d) - i)) : ℝ) /
            (Nat.factorial n * Nat.factorial d : ℝ)) *
          f.coeff (n - i) * (hermiteReal n).coeff (n - ((n - d) - i)) := by
      unfold finiteFreeAddConv
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single (n - d)]
      · have hnd : n - (n - d) = d := by omega
        rw [Polynomial.coeff_C_mul_X_pow, hnd, if_pos rfl]
      · intro k hk hne
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hne' : d ≠ n - k := by omega
        rw [Polynomial.coeff_C_mul_X_pow, if_neg hne']
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    rw [hlhs]
    have hreindex : (∑ i ∈ Finset.range (n - d + 1),
        ((Nat.factorial (n - i) * Nat.factorial (n - ((n - d) - i)) : ℝ) /
          (Nat.factorial n * Nat.factorial d : ℝ)) *
        f.coeff (n - i) * (hermiteReal n).coeff (n - ((n - d) - i))) =
      ∑ j ∈ Finset.range (n - d + 1),
        ((Nat.factorial (d + j) * Nat.factorial (n - j) : ℝ) /
          (Nat.factorial n * Nat.factorial d : ℝ)) *
        f.coeff (d + j) * (hermiteReal n).coeff (n - j) := by
      refine Finset.sum_bij (fun i _ => (n - d) - i) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
      · intro a ha b hb hab
        have ha' := Finset.mem_range.mp ha
        have hb' := Finset.mem_range.mp hb
        omega
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact ⟨(n - d) - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        have hi' := Finset.mem_range.mp hi
        have h1 : n - i = d + (n - d - i) := by omega
        rw [h1]
    rw [hreindex]
    unfold heatOp
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, coeff_iterate_derivative_eq]
    have hrhs_trim : (∑ m ∈ Finset.range (n / 2 + 1),
        (-1 / 2 : ℝ) ^ m / (m.factorial : ℝ) *
          (((d + 2 * m).factorial : ℝ) / (d.factorial : ℝ) * f.coeff (d + 2 * m))) =
      ∑ m ∈ Finset.range ((n - d) / 2 + 1),
        (-1 / 2 : ℝ) ^ m / (m.factorial : ℝ) *
          (((d + 2 * m).factorial : ℝ) / (d.factorial : ℝ) * f.coeff (d + 2 * m)) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro m _ hnot
      have hm' : (n - d) / 2 + 1 ≤ m := by
        have := Finset.mem_range.not.mp hnot; omega
      have hgt : f.natDegree < d + 2 * m := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, mul_zero]
    have hlhs_trim : (∑ j ∈ Finset.range (n - d + 1),
        ((Nat.factorial (d + j) * Nat.factorial (n - j) : ℝ) /
          (Nat.factorial n * Nat.factorial d : ℝ)) *
        f.coeff (d + j) * (hermiteReal n).coeff (n - j)) =
      ∑ j ∈ (Finset.range (n - d + 1)).filter Even,
        ((Nat.factorial (d + j) * Nat.factorial (n - j) : ℝ) /
          (Nat.factorial n * Nat.factorial d : ℝ)) *
        f.coeff (d + j) * (hermiteReal n).coeff (n - j) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro j hj hnot
      have hj_le : j ≤ n - d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hnot_ev : ¬ Even j := by
        intro hev; exact hnot (Finset.mem_filter.mpr ⟨hj, hev⟩)
      have hodd_j : Odd j := Nat.not_even_iff_odd.mp hnot_ev
      have hodd_sum : Odd (n + (n - j)) := by
        obtain ⟨t, ht⟩ := hodd_j
        exact ⟨n - t - 1, by omega⟩
      rw [coeff_hermiteReal, Polynomial.coeff_hermite_of_odd_add hodd_sum]
      simp
    rw [hrhs_trim, hlhs_trim]
    symm
    refine Finset.sum_bij (fun m _ => 2 * m) ?_ ?_ ?_ ?_
    · intro m hm
      have hm' : m ≤ (n - d) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨m, by omega⟩⟩
    · intro a _ b _ hab; omega
    · intro j hj
      obtain ⟨hj_r, ⟨m, hm⟩⟩ := Finset.mem_filter.mp hj
      have hj_le : j ≤ n - d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_r)
      exact ⟨m, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m hm
      have hm' : m ≤ (n - d) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [coeff_hermiteReal_sub_even n m (by omega)]
      have hn_fac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnm_fac : ((n - 2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hd_fac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hm_fac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hn_fac, hnm_fac, hd_fac, hm_fac]
  · have hlhs0 : (finiteFreeAddConv n f (hermiteReal n)).coeff d = 0 := by
      unfold finiteFreeAddConv
      rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro k hk
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hne : d ≠ n - k := by omega
      rw [Polynomial.coeff_C_mul_X_pow, if_neg hne]
    have hrhs0 : (heatOp n f).coeff d = 0 := by
      unfold heatOp
      rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro m _
      rw [Polynomial.coeff_C_mul, coeff_iterate_derivative_eq]
      have hgt : f.natDegree < d + 2 * m := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, mul_zero]
    rw [hlhs0, hrhs0]

lemma iterate_derivative_X_mul (k : ℕ) (f : ℝ[X]) :
    Polynomial.derivative^[k + 1] (Polynomial.X * f) =
      Polynomial.X * Polynomial.derivative^[k + 1] f +
        Polynomial.C ((k + 1 : ℕ) : ℝ) * Polynomial.derivative^[k] f := by
  induction k with
  | zero =>
    simp [Polynomial.derivative_mul, add_comm]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, Polynomial.derivative_C_mul,
      ← Function.iterate_succ_apply' Polynomial.derivative (k + 1) f,
      ← Function.iterate_succ_apply' Polynomial.derivative k f]
    have hcast : Polynomial.C ((k + 1 + 1 : ℕ) : ℝ) =
        (1 : ℝ[X]) + Polynomial.C ((k + 1 : ℕ) : ℝ) := by
      push_cast; rw [map_add, map_one]; ring
    rw [hcast]
    ring

lemma heatOp_X_mul (n : ℕ) (f : ℝ[X]) (hf : f.natDegree < n) :
    heatOp n (Polynomial.X * f) =
      Polynomial.X * heatOp n f - heatOp n (Polynomial.derivative f) := by
  unfold heatOp
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (f := fun m =>
      Polynomial.C (((-1 / 2 : ℝ) ^ m) / (m.factorial : ℝ)) * (Polynomial.derivative^[2 * m] f))]
  simp only [Nat.mul_zero, Function.iterate_zero_apply, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, map_one, one_mul]
  rw [Finset.sum_range_succ (f := fun m =>
      Polynomial.C (((-1 / 2 : ℝ) ^ m) / (m.factorial : ℝ)) *
        (Polynomial.derivative^[2 * m] (Polynomial.derivative f)))]
  have htop : Polynomial.derivative^[2 * (n / 2)] (Polynomial.derivative f) = 0 := by
    rw [← Function.iterate_succ_apply]
    exact Polynomial.iterate_derivative_eq_zero (by omega)
  rw [htop, mul_zero, add_zero]
  have hstep : ∀ k ∈ Finset.range (n / 2),
      Polynomial.C (((-1 / 2 : ℝ) ^ (k + 1)) / ((k + 1).factorial : ℝ)) *
        (Polynomial.derivative^[2 * (k + 1)] (Polynomial.X * f)) =
      Polynomial.X * (Polynomial.C (((-1 / 2 : ℝ) ^ (k + 1)) / ((k + 1).factorial : ℝ)) *
        (Polynomial.derivative^[2 * (k + 1)] f)) -
      Polynomial.C (((-1 / 2 : ℝ) ^ k) / (k.factorial : ℝ)) *
        (Polynomial.derivative^[2 * k] (Polynomial.derivative f)) := by
    intro k _
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, iterate_derivative_X_mul, mul_add]
    have hcoeff : ((-1 / 2 : ℝ) ^ (k + 1)) / ((k + 1).factorial : ℝ) * ((2 * k + 1 + 1 : ℕ) : ℝ) =
        - (((-1 / 2 : ℝ) ^ k) / (k.factorial : ℝ)) := by
      rw [pow_succ, Nat.factorial_succ]
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hkf, hk1]
      ring
    have hmulC : Polynomial.C (((-1 / 2 : ℝ) ^ (k + 1)) / ((k + 1).factorial : ℝ)) *
        (Polynomial.C ((2 * k + 1 + 1 : ℕ) : ℝ) * Polynomial.derivative^[2 * k + 1] f) =
      - (Polynomial.C (((-1 / 2 : ℝ) ^ k) / (k.factorial : ℝ)) *
        Polynomial.derivative^[2 * k] (Polynomial.derivative f)) := by
      rw [← mul_assoc, ← map_mul, hcoeff, map_neg, neg_mul, Function.iterate_succ_apply]
    rw [hmulC, sub_eq_add_neg]
    ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma eval_heatOp_hermiteReal (n : ℕ) :
    ∀ m ≤ n, ∀ x : ℝ,
      Polynomial.eval (Real.sqrt 2 * x) (heatOp n (hermiteReal m)) =
        (Real.sqrt 2) ^ m * Polynomial.eval x (hermiteReal m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm x
    match m with
    | 0 =>
      rw [hermiteReal_zero]
      have h1 : heatOp n (1 : ℝ[X]) = 1 := by
        unfold heatOp
        rw [Finset.sum_range_succ']
        simp only [Nat.mul_zero, Function.iterate_zero_apply, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one, map_one, one_mul]
        have hzero : ∑ k ∈ Finset.range (n / 2),
            Polynomial.C (((-1 / 2 : ℝ) ^ (k + 1)) / ((k + 1).factorial : ℝ)) *
              (Polynomial.derivative^[2 * (k + 1)] (1 : ℝ[X])) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          rw [Polynomial.iterate_derivative_eq_zero (by simp), mul_zero]
        rw [hzero, zero_add]
      rw [h1]; simp
    | 1 =>
      rw [hermiteReal_one]
      have hX : heatOp n (Polynomial.X : ℝ[X]) = Polynomial.X := by
        unfold heatOp
        rw [Finset.sum_range_succ']
        simp only [Nat.mul_zero, Function.iterate_zero_apply, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one, map_one, one_mul]
        have hzero : ∑ k ∈ Finset.range (n / 2),
            Polynomial.C (((-1 / 2 : ℝ) ^ (k + 1)) / ((k + 1).factorial : ℝ)) *
              (Polynomial.derivative^[2 * (k + 1)] (Polynomial.X : ℝ[X])) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          rw [Polynomial.iterate_derivative_eq_zero (by simp; omega), mul_zero]
        rw [hzero, zero_add]
      rw [hX]; simp
    | k + 2 =>
      rw [hermiteReal_three_term k, heatOp_sub,
        heatOp_X_mul n (hermiteReal (k + 1)) (by rw [natDegree_hermiteReal]; omega),
        derivative_hermiteReal k, heatOp_smul]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      rw [ih (k + 1) (by omega) (by omega) x, ih k (by omega) (by omega) x]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hp1 : Real.sqrt 2 ^ (k + 1) = Real.sqrt 2 ^ k * Real.sqrt 2 := pow_succ _ k
      have hp2 : Real.sqrt 2 ^ (k + 2) = Real.sqrt 2 ^ k * 2 := by
        rw [pow_succ, pow_succ, mul_assoc, hsq2]
      rw [hp1, hp2]
      linear_combination x * Real.sqrt 2 ^ k * Polynomial.eval x (hermiteReal (k + 1)) * hsq2

lemma finiteFreeAddConv_hermiteReal_self {n : ℕ} (hn : 1 ≤ n) :
    finiteFreeAddConv n (hermiteReal n) (hermiteReal n) =
      rootPoly (fun i => Real.sqrt 2 * hermiteRoots n i) := by
  rw [finiteFreeAddConv_hermiteReal n (hermiteReal n) (by rw [natDegree_hermiteReal])]
  symm
  have hdeg_le : (heatOp n (hermiteReal n)).natDegree ≤ n := by
    unfold heatOp
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun m _ => ?_⟩
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    calc
      (Polynomial.derivative^[2 * m] (hermiteReal n)).natDegree
        ≤ (hermiteReal n).natDegree := by
          induction (2 * m) with
          | zero => simp
          | succ t ih =>
            rw [Function.iterate_succ_apply']
            exact le_trans (Polynomial.natDegree_derivative_le _) (le_trans (Nat.sub_le _ _) ih)
      _ = n := natDegree_hermiteReal n
  have hcoeff_n : (heatOp n (hermiteReal n)).coeff n = 1 := by
    unfold heatOp
    rw [Polynomial.finsetSum_coeff, Finset.sum_range_succ']
    simp only [Nat.mul_zero, Function.iterate_zero_apply, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, map_one, one_mul]
    have hzero : ∑ k ∈ Finset.range (n / 2),
        (Polynomial.C (((-1 / 2 : ℝ) ^ (k + 1)) / ((k + 1).factorial : ℝ)) *
          Polynomial.derivative^[2 * (k + 1)] (hermiteReal n)).coeff n = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [Polynomial.coeff_C_mul, coeff_iterate_derivative_eq]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_hermiteReal]; omega),
        mul_zero, mul_zero]
    rw [hzero, zero_add, coeff_hermiteReal, Polynomial.coeff_hermite_self]
    simp
  have hdeg_eq : (heatOp n (hermiteReal n)).natDegree = n :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_n]; norm_num))
  have hmonic : (heatOp n (hermiteReal n)).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff_n]
  refine rootPoly_eq_of_roots hmonic hdeg_eq ?_ ?_
  · exact (StrictMono.const_mul (hermiteRoots_strictMono hn) (Real.sqrt_pos.mpr (by norm_num))).injective
  · intro i
    rw [eval_heatOp_hermiteReal n n le_rfl, hermiteRoots_eval_zero hn i, mul_zero]

/-! ### Section 4: Dilation equivariance of `finiteFreeAddConv` -/

noncomputable def scalePoly (n : ℕ) (c : ℝ) (f : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (c ^ (n - k) * f.coeff k) * Polynomial.X ^ k

lemma coeff_scalePoly (n : ℕ) (c : ℝ) (f : ℝ[X]) (d : ℕ) :
    (scalePoly n c f).coeff d = if d ≤ n then c ^ (n - d) * f.coeff d else 0 := by
  unfold scalePoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hd : d ≤ n
  · rw [if_pos hd, Finset.sum_eq_single d]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro k _ hne
      rw [Polynomial.coeff_C_mul_X_pow, if_neg hne.symm]
    · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

lemma scalePoly_one (n : ℕ) (f : ℝ[X]) (hf : f.natDegree ≤ n) :
    scalePoly n 1 f = f := by
  ext d
  rw [coeff_scalePoly]
  split_ifs with hd
  · simp
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma rootPoly_smul {n : ℕ} (c : ℝ) (r : Fin n → ℝ) :
    rootPoly (fun i => c * r i) = scalePoly n c (rootPoly r) := by
  have hgen : ∀ (s : Finset (Fin n)),
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (c * r i))) =
        scalePoly s.card c (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      ext d; rw [coeff_scalePoly]; simp [Polynomial.coeff_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Finset.card_insert_of_notMem ha]
      ext d
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_scalePoly]
      cases d with
      | zero =>
        simp only [Polynomial.coeff_X_mul_zero, zero_sub, Nat.zero_le, ite_true, Nat.sub_zero,
          coeff_scalePoly, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rw [pow_succ]; ring
      | succ m =>
        rw [Polynomial.coeff_X_mul, coeff_scalePoly, coeff_scalePoly, sub_mul,
          Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
        by_cases hm : m + 1 ≤ s.card + 1
        · have hm1 : m ≤ s.card := by omega
          rw [if_pos hm, if_pos hm1]
          by_cases hm2 : m + 1 ≤ s.card
          · rw [if_pos hm2]
            have hsub1 : s.card + 1 - (m + 1) = s.card - m := by omega
            have hsub2 : s.card - m = (s.card - (m + 1)) + 1 := by omega
            rw [hsub1, hsub2, pow_succ]; ring
          · rw [if_neg hm2]
            have hm_eq : m = s.card := by omega
            subst hm_eq
            have hgt : (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).natDegree < s.card + 1 := by
              rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
              simp
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
            simp
        · rw [if_neg hm, if_neg (by omega), if_neg (by omega)]; ring
  simpa [rootPoly] using hgen Finset.univ

lemma finiteFreeAddConv_scalePoly (n : ℕ) (c : ℝ) (f g : ℝ[X]) :
    finiteFreeAddConv n (scalePoly n c f) (scalePoly n c g) =
      scalePoly n c (finiteFreeAddConv n f g) := by
  ext d
  rw [coeff_scalePoly]
  by_cases hd : d ≤ n
  · rw [if_pos hd]
    have hcoeff_conv : ∀ (p q : ℝ[X]), (finiteFreeAddConv n p q).coeff d =
        ∑ i ∈ Finset.range (n - d + 1),
          ((Nat.factorial (n - i) * Nat.factorial (n - ((n - d) - i)) : ℝ) /
            (Nat.factorial n * Nat.factorial d : ℝ)) *
          p.coeff (n - i) * q.coeff (n - ((n - d) - i)) := by
      intro p q
      unfold finiteFreeAddConv
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (n - d)]
      · have hnd : n - (n - d) = d := by omega
        rw [Polynomial.coeff_C_mul_X_pow, hnd, if_pos rfl]
      · intro k hk hne
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    rw [hcoeff_conv, hcoeff_conv, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ n - d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_scalePoly, coeff_scalePoly, if_pos (by omega), if_pos (by omega)]
    have h1 : n - (n - i) = i := by omega
    have h2 : n - (n - (n - d - i)) = n - d - i := by omega
    rw [h1, h2]
    have hpow : c ^ i * c ^ (n - d - i) = c ^ (n - d) := by
      rw [← pow_add]; congr 1; omega
    calc
      ((Nat.factorial (n - i) * Nat.factorial (n - (n - d - i)) : ℝ) /
          (Nat.factorial n * Nat.factorial d : ℝ)) *
        (c ^ i * f.coeff (n - i)) * (c ^ (n - d - i) * g.coeff (n - (n - d - i)))
        = (c ^ i * c ^ (n - d - i)) *
          (((Nat.factorial (n - i) * Nat.factorial (n - (n - d - i)) : ℝ) /
            (Nat.factorial n * Nat.factorial d : ℝ)) *
          f.coeff (n - i) * g.coeff (n - (n - d - i))) := by ring
      _ = c ^ (n - d) * _ := by rw [hpow]
  · rw [if_neg hd]
    unfold finiteFreeAddConv
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

lemma scalePoly_injective {n : ℕ} {c : ℝ} (hc : c ≠ 0) {f g : ℝ[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (heq : scalePoly n c f = scalePoly n c g) : f = g := by
  ext d
  by_cases hd : d ≤ n
  · have h := congr_arg (fun p => p.coeff d) heq
    rw [coeff_scalePoly, coeff_scalePoly, if_pos hd, if_pos hd] at h
    exact mul_left_cancel₀ (pow_ne_zero _ hc) h
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-! ### Section 5: Fréchet derivatives of `rootPoly`, existence & uniqueness of `E_n` -/

noncomputable def projCLM {n : ℕ} (j : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => v j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma projCLM_apply {n : ℕ} (j : Fin n) (v : Fin n → ℝ) : projCLM j v = v j := rfl

noncomputable def rootPolyCoeffDeriv {n : ℕ} (s : Finset (Fin n)) (k : ℕ) (r₀ : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ j ∈ s,
    (- ((∏ i ∈ s.erase j, (Polynomial.X - Polynomial.C (r₀ i))).coeff k)) • projCLM j

lemma hasStrictFDerivAt_prod_coeff {n : ℕ} (s : Finset (Fin n)) (k : ℕ) (r₀ : Fin n → ℝ) :
    HasStrictFDerivAt
      (fun r : Fin n → ℝ => (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).coeff k)
      (rootPolyCoeffDeriv s k r₀) r₀ := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, rootPolyCoeffDeriv, Finset.sum_empty]
    exact hasStrictFDerivAt_const _ r₀
  | insert a s ha ih =>
    have hfn : (fun r : Fin n → ℝ => (∏ i ∈ insert a s, (Polynomial.X - Polynomial.C (r i))).coeff k) =
        fun r =>
          (if 1 ≤ k then (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).coeff (k - 1) else 0) -
            r a * (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).coeff k := by
      ext r
      rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp
      | succ m => simp [Polynomial.coeff_X_mul]
    rw [hfn]
    have h1 : HasStrictFDerivAt
        (fun r : Fin n → ℝ =>
          if 1 ≤ k then (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).coeff (k - 1) else 0)
        (if 1 ≤ k then rootPolyCoeffDeriv s (k - 1) r₀ else 0) r₀ := by
      split_ifs
      · exact ih (k - 1)
      · exact hasStrictFDerivAt_const _ r₀
    have h2 : HasStrictFDerivAt
        (fun r : Fin n → ℝ => r a * (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).coeff k)
        (r₀ a • rootPolyCoeffDeriv s k r₀ +
          ((∏ i ∈ s, (Polynomial.X - Polynomial.C (r₀ i))).coeff k) • projCLM a) r₀ := by
      have hmul := (projCLM a).hasStrictFDerivAt.mul (ih k)
      have heq : r₀ a • rootPolyCoeffDeriv s k r₀ +
          ((∏ i ∈ s, (Polynomial.X - Polynomial.C (r₀ i))).coeff k) • projCLM a =
          (projCLM a r₀) • rootPolyCoeffDeriv s k r₀ +
          ((∏ i ∈ s, (Polynomial.X - Polynomial.C (r₀ i))).coeff k) • projCLM a := rfl
      rw [heq]
      exact hmul
    have hsub := h1.sub h2
    have hderiv_eq : rootPolyCoeffDeriv (insert a s) k r₀ =
        (if 1 ≤ k then rootPolyCoeffDeriv s (k - 1) r₀ else 0) -
          (r₀ a • rootPolyCoeffDeriv s k r₀ +
            ((∏ i ∈ s, (Polynomial.X - Polynomial.C (r₀ i))).coeff k) • projCLM a) := by
      ext v
      simp only [rootPolyCoeffDeriv, projCLM_apply, _root_.sub_apply,
        _root_.add_apply, _root_.sum_apply, _root_.smul_apply,
        smul_eq_mul, Finset.sum_insert ha, Finset.erase_insert ha]
      have hterm : ∀ j ∈ s,
          - ((∏ i ∈ (insert a s).erase j, (Polynomial.X - Polynomial.C (r₀ i))).coeff k) * v j =
          (if 1 ≤ k then -((∏ i ∈ s.erase j, (Polynomial.X - Polynomial.C (r₀ i))).coeff (k - 1)) * v j else 0) -
            r₀ a * (-((∏ i ∈ s.erase j, (Polynomial.X - Polynomial.C (r₀ i))).coeff k) * v j) := by
        intro j hj
        have hja : j ≠ a := fun h => ha (h ▸ hj)
        have herase : (insert a s).erase j = insert a (s.erase j) := Finset.erase_insert_of_ne hja.symm
        have ha_not : a ∉ s.erase j := fun h => ha (Finset.mem_of_mem_erase h)
        rw [herase, Finset.prod_insert ha_not, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        cases k with
        | zero => simp; ring
        | succ m => simp [Polynomial.coeff_X_mul]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      split_ifs <;> simp [projCLM_apply, Finset.mul_sum]
      ring
    rw [hderiv_eq]
    exact hsub

lemma hasStrictFDerivAt_heatOp_rootPoly_coeff {n : ℕ} (k : ℕ) (r₀ : Fin n → ℝ) :
    HasStrictFDerivAt
      (fun r : Fin n → ℝ => (heatOp n (rootPoly r)).coeff k)
      (∑ j : Fin n,
        (- ((heatOp n (∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (r₀ i)))).coeff k)) •
          projCLM j) r₀ := by
  have hfn : (fun r : Fin n → ℝ => (heatOp n (rootPoly r)).coeff k) =
      fun r => ∑ m ∈ Finset.range (n / 2 + 1),
        (((-1 / 2 : ℝ) ^ m / (m.factorial : ℝ)) * (((k + 2 * m).factorial : ℝ) / (k.factorial : ℝ))) *
          (rootPoly r).coeff (k + 2 * m) := by
    ext r
    unfold heatOp
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro m _
    rw [Polynomial.coeff_C_mul, coeff_iterate_derivative_eq]
    ring
  rw [hfn]
  have hsum : HasStrictFDerivAt
      (fun r : Fin n → ℝ => ∑ m ∈ Finset.range (n / 2 + 1),
        (((-1 / 2 : ℝ) ^ m / (m.factorial : ℝ)) * (((k + 2 * m).factorial : ℝ) / (k.factorial : ℝ))) *
          (rootPoly r).coeff (k + 2 * m))
      (∑ m ∈ Finset.range (n / 2 + 1),
        (((-1 / 2 : ℝ) ^ m / (m.factorial : ℝ)) * (((k + 2 * m).factorial : ℝ) / (k.factorial : ℝ))) •
          rootPolyCoeffDeriv Finset.univ (k + 2 * m) r₀) r₀ := by
    refine HasStrictFDerivAt.fun_sum (fun m _ => ?_)
    exact (hasStrictFDerivAt_prod_coeff Finset.univ (k + 2 * m) r₀).const_mul _
  have heq : (∑ j : Fin n,
      (- ((heatOp n (∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (r₀ i)))).coeff k)) •
        projCLM j) =
      ∑ m ∈ Finset.range (n / 2 + 1),
        (((-1 / 2 : ℝ) ^ m / (m.factorial : ℝ)) * (((k + 2 * m).factorial : ℝ) / (k.factorial : ℝ))) •
          rootPolyCoeffDeriv Finset.univ (k + 2 * m) r₀ := by
    ext v
    simp only [rootPolyCoeffDeriv, projCLM_apply, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    unfold heatOp
    rw [Polynomial.finsetSum_coeff, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [Polynomial.coeff_C_mul, coeff_iterate_derivative_eq]
    ring
  rw [heq]
  exact hsum

noncomputable def explicitE (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    Polynomial.eval (Real.sqrt 2 * hermiteRoots n i)
      (heatOp n (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (hermiteRoots n k)))) /
    ((Real.sqrt 2) ^ (n - 1) *
      Polynomial.eval (hermiteRoots n i) (Polynomial.derivative (hermiteReal n)))

lemma deriv_rootPoly_sqrt2 {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    Polynomial.eval (Real.sqrt 2 * hermiteRoots n i)
      (Polynomial.derivative (rootPoly (fun k => Real.sqrt 2 * hermiteRoots n k))) =
      (Real.sqrt 2) ^ (n - 1) *
        Polynomial.eval (hermiteRoots n i) (Polynomial.derivative (hermiteReal n)) := by
  rw [deriv_rootPoly_eval (fun k => Real.sqrt 2 * hermiteRoots n k) i,
    ← rootPoly_hermiteRoots hn, deriv_rootPoly_eval]
  have hcard : (Finset.univ.erase i : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hfac : ∀ k ∈ Finset.univ.erase i,
      Real.sqrt 2 * hermiteRoots n i - Real.sqrt 2 * hermiteRoots n k =
        Real.sqrt 2 * (hermiteRoots n i - hermiteRoots n k) := fun k _ => by ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, hcard]

lemma hasFDerivAt_rootPoly_eval_fixed {n : ℕ} (r₀ : Fin n → ℝ) (x : ℝ) :
    HasFDerivAt (fun r : Fin n → ℝ => Polynomial.eval x (rootPoly r))
      (∑ j : Fin n,
        (- (Polynomial.eval x (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (r₀ k))))) •
          projCLM j) r₀ := by
  have hfn : (fun r : Fin n → ℝ => Polynomial.eval x (rootPoly r)) =
      fun r => ∑ m ∈ Finset.range (n + 1), x ^ m * (rootPoly r).coeff m := by
    ext r
    rw [Polynomial.eval_eq_sum_range' (n := n + 1) (by rw [natDegree_rootPoly]; omega)]
    apply Finset.sum_congr rfl
    intro m _; ring
  rw [hfn]
  have hsum : HasFDerivAt
      (fun r : Fin n → ℝ => ∑ m ∈ Finset.range (n + 1), x ^ m * (rootPoly r).coeff m)
      (∑ m ∈ Finset.range (n + 1), (x ^ m) • rootPolyCoeffDeriv Finset.univ m r₀) r₀ := by
    refine HasFDerivAt.fun_sum (fun m _ => ?_)
    exact (hasStrictFDerivAt_prod_coeff Finset.univ m r₀).hasFDerivAt.const_mul (x ^ m)
  have heq : (∑ j : Fin n,
      (- (Polynomial.eval x (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (r₀ k))))) •
        projCLM j) =
      ∑ m ∈ Finset.range (n + 1), (x ^ m) • rootPolyCoeffDeriv Finset.univ m r₀ := by
    ext v
    simp only [rootPolyCoeffDeriv, projCLM_apply, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have hdeg_lt : (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (r₀ k))).natDegree < n + 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
    rw [Polynomial.eval_eq_sum_range' hdeg_lt, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _; ring
  rw [heq]
  exact hsum

lemma hasFDerivAt_heatOp_rootPoly_eval_fixed {n : ℕ} (r₀ : Fin n → ℝ) (x : ℝ) :
    HasFDerivAt (fun r : Fin n → ℝ => Polynomial.eval x (heatOp n (rootPoly r)))
      (∑ j : Fin n,
        (- (Polynomial.eval x (heatOp n (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (r₀ k)))))) •
          projCLM j) r₀ := by
  have hdeg_heat : ∀ p : ℝ[X], p.natDegree ≤ n → (heatOp n p).natDegree < n + 1 := by
    intro p hp
    unfold heatOp
    have hle : (∑ m ∈ Finset.range (n / 2 + 1),
        Polynomial.C ((-1 / 2 : ℝ) ^ m / (m.factorial : ℝ)) * Polynomial.derivative^[2 * m] p).natDegree ≤ n := by
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le n, fun m _ => le_trans (Polynomial.natDegree_C_mul_le _ _) ?_⟩
      calc
        (Polynomial.derivative^[2 * m] p).natDegree ≤ p.natDegree := by
          induction (2 * m) with
          | zero => simp
          | succ t ih =>
            rw [Function.iterate_succ_apply']
            exact le_trans (Polynomial.natDegree_derivative_le _) (le_trans (Nat.sub_le _ _) ih)
        _ ≤ n := hp
    omega
  have hfn : (fun r : Fin n → ℝ => Polynomial.eval x (heatOp n (rootPoly r))) =
      fun r => ∑ m ∈ Finset.range (n + 1), x ^ m * (heatOp n (rootPoly r)).coeff m := by
    ext r
    rw [Polynomial.eval_eq_sum_range' (hdeg_heat _ (by rw [natDegree_rootPoly]))]
    apply Finset.sum_congr rfl
    intro m _; ring
  rw [hfn]
  have hsum : HasFDerivAt
      (fun r : Fin n → ℝ => ∑ m ∈ Finset.range (n + 1), x ^ m * (heatOp n (rootPoly r)).coeff m)
      (∑ m ∈ Finset.range (n + 1),
        (x ^ m) • ∑ j : Fin n,
          (- ((heatOp n (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (r₀ k)))).coeff m)) •
            projCLM j) r₀ := by
    refine HasFDerivAt.fun_sum (fun m _ => ?_)
    exact (hasStrictFDerivAt_heatOp_rootPoly_coeff m r₀).hasFDerivAt.const_mul (x ^ m)
  have heq : (∑ j : Fin n,
      (- (Polynomial.eval x (heatOp n (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (r₀ k)))))) •
        projCLM j) =
      ∑ m ∈ Finset.range (n + 1),
        (x ^ m) • ∑ j : Fin n,
          (- ((heatOp n (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (r₀ k)))).coeff m)) •
            projCLM j := by
    ext v
    simp only [projCLM_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have hdeg_j : (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (r₀ k))).natDegree ≤ n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
    rw [Polynomial.eval_eq_sum_range' (hdeg_heat _ hdeg_j), neg_mul, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _; ring
  rw [heq]
  exact hsum

lemma couplingMatrix_rescale {n : ℕ} {h : Fin n → ℝ} {E : Matrix (Fin n) (Fin n) ℝ}
    {c : ℝ} (hc : 0 < c) :
    IsCouplingMatrix h E ↔ IsCouplingMatrix (fun i => c * h i) E := by
  have helper : ∀ (c' : ℝ) (hc' : 0 < c') (a : Fin n → ℝ),
      IsCouplingMatrix a E → IsCouplingMatrix (fun i => c' * a i) E := by
    intro c' hc' a ⟨Ω, hev, hderiv⟩
    let Ω' : (Fin n → ℝ) → (Fin n → ℝ) := fun u => c' • Ω (c'⁻¹ • u)
    refine ⟨Ω', ?_, ?_⟩
    · have hcont : ContinuousAt (fun u : Fin n → ℝ => c'⁻¹ • u) (fun i => c' * a i) :=
        (continuous_const_smul c'⁻¹).continuousAt
      have hval : c'⁻¹ • (fun i => c' * a i) = a := by
        ext i; simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hc'.ne']
      unfold ContinuousAt at hcont
      dsimp only at hcont
      rw [hval] at hcont
      filter_upwards [hcont.eventually hev] with u ⟨hmono_u, hrp_u⟩
      refine ⟨fun i j hij => mul_lt_mul_of_pos_left (hmono_u hij) hc', ?_⟩
      change rootPoly (fun i => c' * Ω (c'⁻¹ • u) i) =
        finiteFreeAddConv n (rootPoly u) (rootPoly (fun i => c' * a i))
      rw [rootPoly_smul c' (Ω (c'⁻¹ • u)), hrp_u, ← finiteFreeAddConv_scalePoly,
        ← rootPoly_smul c' (c'⁻¹ • u), ← rootPoly_smul c' a]
      congr 2
      ext i; simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hc'.ne']
    · have h1 : HasFDerivAt (fun u : Fin n → ℝ => c'⁻¹ • u)
          (c'⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ)) (fun i => c' * a i) :=
        (hasFDerivAt_id _).const_smul c'⁻¹
      have hval : c'⁻¹ • (fun i => c' * a i) = a := by
        ext i; simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hc'.ne']
      rw [← hval] at hderiv
      have h2 := (hderiv.comp (fun i => c' * a i) h1).const_smul c'
      have heq_lin : (Matrix.toLin' E).toContinuousLinearMap =
          c' • ((Matrix.toLin' E).toContinuousLinearMap.comp
            (c'⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ))) := by
        ext v i
        simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hc'.ne']
      rw [heq_lin]
      exact h2
  constructor
  · exact helper c hc h
  · intro h2
    have h3 := helper c⁻¹ (inv_pos.mpr hc) (fun i => c * h i) h2
    convert h3 using 1
    ext i; simp [inv_mul_cancel_left₀ hc.ne']

lemma couplingMatrix_eq_explicit {n : ℕ} (hn : 2 ≤ n) {h : Fin n → ℝ}
    (hh : IsNormalizedHermiteRoots n h) {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : IsCouplingMatrix h E) :
    E = explicitE n := by
  obtain ⟨c, hc_pos, hch⟩ := normalizedHermiteRoots_eq_scale hn hh
  have hE' : IsCouplingMatrix (hermiteRoots n) E := by
    rw [← hch]; exact (couplingMatrix_rescale hc_pos).mp hE
  obtain ⟨Ω, hev, hderiv⟩ := hE'
  have h1 : 1 ≤ n := by omega
  have hΩ_at : Ω (hermiteRoots n) = fun i => Real.sqrt 2 * hermiteRoots n i := by
    obtain ⟨hmono, hrp⟩ := hev.self_of_nhds
    rw [rootPoly_hermiteRoots h1, finiteFreeAddConv_hermiteReal_self h1] at hrp
    exact strictMono_eq_of_rootPoly_eq hmono
      (StrictMono.const_mul (hermiteRoots_strictMono h1) (Real.sqrt_pos.mpr (by norm_num))) hrp
  ext i j
  let x₀ : ℝ := Real.sqrt 2 * hermiteRoots n i
  have h_eq_ev : ∀ᶠ α in 𝓝 (hermiteRoots n),
      Polynomial.eval x₀ (rootPoly (Ω α)) =
        Polynomial.eval x₀ (heatOp n (rootPoly α)) := by
    filter_upwards [hev] with α ⟨_, hrp⟩
    rw [hrp, rootPoly_hermiteRoots h1, finiteFreeAddConv_hermiteReal n (rootPoly α) (by rw [natDegree_rootPoly])]
  have hderiv_lhs : HasFDerivAt (fun α => Polynomial.eval x₀ (rootPoly (Ω α)))
      ((∑ k : Fin n,
        (- (Polynomial.eval x₀ (∏ m ∈ Finset.univ.erase k,
            (Polynomial.X - Polynomial.C (Ω (hermiteRoots n) m))))) •
          projCLM k).comp (Matrix.toLin' E).toContinuousLinearMap)
      (hermiteRoots n) :=
    (hasFDerivAt_rootPoly_eval_fixed (Ω (hermiteRoots n)) x₀).comp (hermiteRoots n) hderiv
  have hderiv_rhs := hasFDerivAt_heatOp_rootPoly_eval_fixed (hermiteRoots n) x₀
  have hfderiv_eq := hderiv_lhs.unique (hderiv_rhs.congr_of_eventuallyEq h_eq_ev)
  let ej : Fin n → ℝ := Pi.single j 1
  have happ := congr_arg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L ej) hfderiv_eq
  simp only [projCLM_apply, ContinuousLinearMap.comp_apply, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] at happ
  have hlhs_simp : (∑ k : Fin n,
      - (Polynomial.eval x₀ (∏ m ∈ Finset.univ.erase k,
          (Polynomial.X - Polynomial.C (Ω (hermiteRoots n) m)))) * (E *ᵥ ej) k) =
      - ((Real.sqrt 2) ^ (n - 1) *
          Polynomial.eval (hermiteRoots n i) (Polynomial.derivative (hermiteReal n))) * E i j := by
    rw [Finset.sum_eq_single i]
    · have hEij : (E *ᵥ ej) i = E i j := by
        simp [Matrix.mulVec, dotProduct, ej, Pi.single_apply]
      rw [hEij, hΩ_at]
      have hprod_eq : Polynomial.eval x₀ (∏ m ∈ Finset.univ.erase i,
          (Polynomial.X - Polynomial.C (Real.sqrt 2 * hermiteRoots n m))) =
          (Real.sqrt 2) ^ (n - 1) *
            Polynomial.eval (hermiteRoots n i) (Polynomial.derivative (hermiteReal n)) := by
        rw [← deriv_rootPoly_sqrt2 h1 i, deriv_rootPoly_eval (fun k => Real.sqrt 2 * hermiteRoots n k) i]
        simp [Polynomial.eval_prod, x₀]
      rw [hprod_eq]
    · intro k _ hki
      rw [hΩ_at]
      have hzero : Polynomial.eval x₀ (∏ m ∈ Finset.univ.erase k,
          (Polynomial.X - Polynomial.C (Real.sqrt 2 * hermiteRoots n m))) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩)
          (by simp [x₀])
      rw [hzero, neg_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hrhs_simp : (∑ k : Fin n,
      - (Polynomial.eval x₀ (heatOp n (∏ m ∈ Finset.univ.erase k,
          (Polynomial.X - Polynomial.C (hermiteRoots n m))))) * ej k) =
      - Polynomial.eval x₀ (heatOp n (∏ m ∈ Finset.univ.erase j,
          (Polynomial.X - Polynomial.C (hermiteRoots n m)))) := by
    rw [Finset.sum_eq_single j]
    · simp [ej]
    · intro k _ hkj; simp [ej, Pi.single_eq_of_ne hkj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  rw [hlhs_simp, hrhs_simp] at happ
  have hden : (Real.sqrt 2) ^ (n - 1) *
      Polynomial.eval (hermiteRoots n i) (Polynomial.derivative (hermiteReal n)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Real.sqrt_ne_zero'.mpr (by norm_num)))
      (deriv_hermiteReal_eval_ne_zero h1 i)
  simp only [explicitE, Matrix.of_apply]
  have hpos : ((Real.sqrt 2) ^ (n - 1) *
      Polynomial.eval (hermiteRoots n i) (Polynomial.derivative (hermiteReal n))) * E i j =
      Polynomial.eval x₀ (heatOp n (∏ m ∈ Finset.univ.erase j,
          (Polynomial.X - Polynomial.C (hermiteRoots n m)))) := by linarith
  exact eq_div_of_mul_eq hden (by rw [mul_comm]; exact hpos)

lemma exists_couplingMatrix {n : ℕ} (hn : 2 ≤ n) {h : Fin n → ℝ}
    (hh : IsNormalizedHermiteRoots n h) :
    ∃ E : Matrix (Fin n) (Fin n) ℝ, IsCouplingMatrix h E := by
  obtain ⟨c, hc_pos, hch⟩ := normalizedHermiteRoots_eq_scale hn hh
  have h1 : 1 ≤ n := by omega
  let r₀ : Fin n → ℝ := hermiteRoots n
  let γ₀ : Fin n → ℝ := fun i => Real.sqrt 2 * r₀ i
  let Φ : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun p => (p.1, fun m : Fin n => (rootPoly p.2).coeff m.val - (heatOp n (rootPoly p.1)).coeff m.val)
  let A_lin : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun m : Fin n =>
      ∑ j : Fin n,
        ((heatOp n (∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (r₀ i)))).coeff m.val) •
          projCLM j
  let B_lin : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun m : Fin n => rootPolyCoeffDeriv Finset.univ m.val γ₀
  let dΦ : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).prod
      ((A_lin.comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))) +
        (B_lin.comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))))
  have hΦ_deriv : HasStrictFDerivAt Φ dΦ (r₀, γ₀) := by
    refine hasStrictFDerivAt_fst.prodMk ?_
    have hpi : HasStrictFDerivAt
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
          fun m : Fin n => (rootPoly p.2).coeff m.val - (heatOp n (rootPoly p.1)).coeff m.val)
        (ContinuousLinearMap.pi fun m : Fin n =>
          (rootPolyCoeffDeriv Finset.univ m.val γ₀).comp
              (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)) -
          (∑ j : Fin n,
            (- ((heatOp n (∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (r₀ i)))).coeff m.val)) •
              projCLM j).comp
              (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))) (r₀, γ₀) := by
      rw [hasStrictFDerivAt_pi]
      intro m
      have hsnd : HasStrictFDerivAt Prod.snd
          (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)) (r₀, γ₀) := hasStrictFDerivAt_snd
      have hfst : HasStrictFDerivAt Prod.fst
          (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)) (r₀, γ₀) := hasStrictFDerivAt_fst
      exact ((hasStrictFDerivAt_prod_coeff Finset.univ m.val γ₀).comp (r₀, γ₀) hsnd).sub
        ((hasStrictFDerivAt_heatOp_rootPoly_coeff m.val r₀).comp (r₀, γ₀) hfst)
    have heq_snd :
        (A_lin.comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))) +
          (B_lin.comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))) =
        ContinuousLinearMap.pi fun m : Fin n =>
          (rootPolyCoeffDeriv Finset.univ m.val γ₀).comp
              (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)) -
          (∑ j : Fin n,
            (- ((heatOp n (∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (r₀ i)))).coeff m.val)) •
              projCLM j).comp
              (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)) := by
      refine ContinuousLinearMap.ext fun ⟨u, v⟩ => funext fun m => ?_
      simp [A_lin, B_lin, projCLM_apply, neg_mul, Finset.sum_neg_distrib]
      ring
    rw [heq_snd]
    exact hpi
  have hB_inj : Function.Injective B_lin := by
    intro v₁ v₂ hveq
    have hzero : B_lin (v₁ - v₂) = 0 := by rw [map_sub, hveq, sub_self]
    let P : ℝ[X] := ∑ j : Fin n,
      Polynomial.C ((v₁ - v₂) j) * ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (γ₀ k))
    have hP_deg : P.natDegree < n := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun j _ => lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_⟩
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
      omega
    have hP_zero : P = 0 := by
      ext d
      by_cases hd : d < n
      · have hm := congr_fun hzero ⟨d, hd⟩
        simp only [B_lin, rootPolyCoeffDeriv, projCLM_apply, ContinuousLinearMap.pi_apply,
          _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Pi.zero_apply] at hm
        rw [Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_C_mul]
        have : ∑ j : Fin n, (v₁ - v₂) j *
            (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (γ₀ k))).coeff d = 0 := by
          have hm' : - ∑ j : Fin n, (v₁ - v₂) j *
              (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (γ₀ k))).coeff d = 0 := by
            rw [← Finset.sum_neg_distrib]
            convert hm using 2 with j _
            ring
          linarith
        simpa using this
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_zero]
    ext j
    have hev := congr_arg (Polynomial.eval (γ₀ j)) hP_zero
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum, Finset.sum_eq_single j] at hev
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X] at hev
      have hprod_ne : ∏ k ∈ Finset.univ.erase j, (γ₀ j - γ₀ k) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro k hk
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hmono_γ : StrictMono γ₀ :=
          StrictMono.const_mul (hermiteRoots_strictMono h1) (Real.sqrt_pos.mpr (by norm_num))
        exact sub_ne_zero.mpr (fun he => hkj (hmono_γ.injective he.symm))
      have hsub0 : v₁ j - v₂ j = 0 := (mul_eq_zero.mp hev).resolve_right hprod_ne
      linarith
    · intro k _ hkj
      simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩) (sub_self _),
        mul_zero]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hB_bij : Function.Bijective B_lin.toLinearMap :=
    ⟨hB_inj, LinearMap.injective_iff_surjective.mp hB_inj⟩
  let B_equiv : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective B_lin.toLinearMap hB_bij
  let dΦ_linEquiv : ((Fin n → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
    { toLinearMap := dΦ.toLinearMap
      invFun := fun q => (q.1, B_equiv.symm (q.2 - A_lin q.1))
      left_inv := fun ⟨u, v⟩ => by
        refine Prod.ext rfl ?_
        show B_equiv.symm (A_lin u + B_lin v - A_lin u) = v
        rw [add_sub_cancel_left]
        exact B_equiv.symm_apply_apply v
      right_inv := fun ⟨u, w⟩ => by
        refine Prod.ext rfl ?_
        show A_lin u + B_lin (B_equiv.symm (w - A_lin u)) = w
        have hbe : B_lin (B_equiv.symm (w - A_lin u)) = w - A_lin u :=
          B_equiv.apply_symm_apply (w - A_lin u)
        rw [hbe]; abel }
  let dΦ_equiv : ((Fin n → ℝ) × (Fin n → ℝ)) ≃L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
    dΦ_linEquiv.toContinuousLinearEquiv
  have hΦ_deriv' : HasStrictFDerivAt Φ (dΦ_equiv : _ →L[ℝ] _) (r₀, γ₀) := hΦ_deriv
  have hΦ_val : Φ (r₀, γ₀) = (r₀, 0) := by
    refine Prod.ext rfl ?_
    ext m
    simp only [Φ, Pi.zero_apply]
    have hconv := finiteFreeAddConv_hermiteReal_self h1
    rw [finiteFreeAddConv_hermiteReal n (hermiteReal n) (by rw [natDegree_hermiteReal])] at hconv
    rw [rootPoly_hermiteRoots h1, ← hconv, sub_self]
  let locInv := hΦ_deriv'.localInverse Φ dΦ_equiv (r₀, γ₀)
  let Ω_r : (Fin n → ℝ) → (Fin n → ℝ) := fun α => (locInv (α, 0)).2
  let E_lin : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).comp
      (dΦ_equiv.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0))
  let E : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' E_lin.toLinearMap
  have hΩ_deriv : HasFDerivAt Ω_r (Matrix.toLin' E).toContinuousLinearMap r₀ := by
    have h1' : HasStrictFDerivAt (fun α : Fin n → ℝ => (α, (0 : Fin n → ℝ)))
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0) r₀ :=
      (hasStrictFDerivAt_id r₀).prodMk (hasStrictFDerivAt_const _ r₀)
    have h2' := hΦ_deriv'.to_localInverse
    rw [hΦ_val] at h2'
    have hsnd' : HasStrictFDerivAt Prod.snd
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)) (locInv (r₀, 0)) :=
      hasStrictFDerivAt_snd
    have h3' := hsnd'.comp r₀ (h2'.comp r₀ h1')
    have h3'' : HasFDerivAt Ω_r E_lin r₀ := h3'.hasFDerivAt
    have heq_E : (Matrix.toLin' E).toContinuousLinearMap = E_lin := by
      ext v i
      simp [E, LinearMap.coe_toContinuousLinearMap']
    rw [heq_E]
    exact h3''
  have hΩ_ev : ∀ᶠ α in 𝓝 r₀, StrictMono (Ω_r α) ∧
      rootPoly (Ω_r α) = finiteFreeAddConv n (rootPoly α) (rootPoly r₀) := by
    have hright := hΦ_deriv'.eventually_right_inverse
    rw [hΦ_val] at hright
    have hcont_in : ContinuousAt (fun α : Fin n → ℝ => (α, (0 : Fin n → ℝ))) r₀ :=
      continuousAt_id.prodMk continuousAt_const
    have hcont_Ω : ContinuousAt Ω_r r₀ := hΩ_deriv.continuousAt
    have hΩ_at : Ω_r r₀ = γ₀ := by
      change (locInv (r₀, 0)).2 = γ₀
      dsimp only [locInv]
      rw [← hΦ_val, hΦ_deriv'.localInverse_apply_image]
    have hmono_γ : StrictMono γ₀ :=
      StrictMono.const_mul (hermiteRoots_strictMono h1) (Real.sqrt_pos.mpr (by norm_num))
    have hopen_mono : ∀ᶠ γ in 𝓝 γ₀, StrictMono γ := by
      have hall : ∀ (p : Fin n × Fin n), p.1 < p.2 → ∀ᶠ γ in 𝓝 γ₀, γ p.1 < γ p.2 := fun p hp => by
        have hlt : γ₀ p.1 < γ₀ p.2 := hmono_γ hp
        exact (isOpen_lt (continuous_apply p.1) (continuous_apply p.2)).mem_nhds hlt
      have hfin : ∀ᶠ γ in 𝓝 γ₀, ∀ p : {p : Fin n × Fin n // p.1 < p.2}, γ p.1.1 < γ p.1.2 :=
        Filter.eventually_all.mpr (fun p => hall p.1 p.2)
      filter_upwards [hfin] with γ hγ i j hij
      exact hγ ⟨(i, j), hij⟩
    unfold ContinuousAt at hcont_Ω
    rw [hΩ_at] at hcont_Ω
    filter_upwards [hcont_in.eventually hright, hcont_Ω.eventually hopen_mono] with α hΦinv hmono_α
    refine ⟨hmono_α, ?_⟩
    have hfst : (locInv (α, 0)).1 = α := congr_arg Prod.fst hΦinv
    have hsnd : ∀ m : Fin n,
        (rootPoly (Ω_r α)).coeff m.val - (heatOp n (rootPoly α)).coeff m.val = 0 := fun m => by
      have h2 := congr_fun (congr_arg Prod.snd hΦinv) m
      dsimp only [locInv] at hfst
      simpa [Φ, Ω_r, locInv, hfst] using h2
    rw [rootPoly_hermiteRoots h1,
      finiteFreeAddConv_hermiteReal n (rootPoly α) (by rw [natDegree_rootPoly])]
    ext d
    by_cases hd : d < n
    · exact sub_eq_zero.mp (hsnd ⟨d, hd⟩)
    · by_cases hdeq : d = n
      · rw [hdeq]
        have hl : (rootPoly (Ω_r α)).coeff n = 1 := by
          have hlc : (rootPoly (Ω_r α)).coeff (rootPoly (Ω_r α)).natDegree = 1 := rootPoly_monic _
          simpa [natDegree_rootPoly] using hlc
        have hr : (heatOp n (rootPoly α)).coeff n = 1 := by
          unfold heatOp
          rw [Polynomial.finsetSum_coeff, Finset.sum_range_succ']
          simp only [Nat.mul_zero, Function.iterate_zero_apply, pow_zero, Nat.factorial_zero,
            Nat.cast_one, div_one, map_one, one_mul]
          have hz : ∑ k ∈ Finset.range (n / 2),
              (Polynomial.C ((-1 / 2 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
                Polynomial.derivative^[2 * (k + 1)] (rootPoly α)).coeff n = 0 := by
            apply Finset.sum_eq_zero; intro k _
            rw [Polynomial.coeff_C_mul, coeff_iterate_derivative_eq,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_rootPoly]; omega),
              mul_zero, mul_zero]
          rw [hz, zero_add]
          have hlc : (rootPoly α).coeff (rootPoly α).natDegree = 1 := rootPoly_monic _
          simpa [natDegree_rootPoly] using hlc
        rw [hl, hr]
      · have hgt : n < d := by omega
        have hl : (rootPoly (Ω_r α)).coeff d = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_rootPoly]; omega)
        have hr : (heatOp n (rootPoly α)).coeff d = 0 := by
          unfold heatOp
          rw [Polynomial.finsetSum_coeff]
          apply Finset.sum_eq_zero; intro m _
          rw [Polynomial.coeff_C_mul, coeff_iterate_derivative_eq,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_rootPoly]; omega),
            mul_zero, mul_zero]
        rw [hl, hr]
  have hE_r : IsCouplingMatrix r₀ E := ⟨Ω_r, hΩ_ev, hΩ_deriv⟩
  refine ⟨E, (couplingMatrix_rescale hc_pos).mpr ?_⟩
  rwa [hch]

/-! ### Section 6: Exact eigendecomposition `E_n = Qᵀ D Q`, symmetry, and `E_n 1 = 1` -/

noncomputable def eigValDiag (n : ℕ) (m : Fin n) : ℝ :=
  (2 : ℝ) ^ (-(((n - 1 - m.val : ℕ) : ℝ) / 2))

lemma lagrange_basis_eq {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    Lagrange.basis Finset.univ (hermiteRoots n) j =
      Polynomial.C ((Polynomial.eval (hermiteRoots n j) (Polynomial.derivative (hermiteReal n)))⁻¹) *
        ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (hermiteRoots n k)) := by
  rw [Lagrange.basis, ← rootPoly_hermiteRoots hn, deriv_rootPoly_eval]
  simp only [Lagrange.basisDivisor, Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib]

lemma explicitE_mul_Q_transpose {n : ℕ} (hn : 1 ≤ n) :
    explicitE n * (hermiteQ n)ᵀ = (hermiteQ n)ᵀ * Matrix.diagonal (eigValDiag n) := by
  ext i m
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have hsum : (∑ j : Fin n, explicitE n i j * hermiteQ n m j) =
      (Real.sqrt (n.factorial : ℝ) / Real.sqrt (m.val.factorial : ℝ)) /
        ((Real.sqrt 2) ^ (n - 1) *
          Polynomial.eval (hermiteRoots n i) (Polynomial.derivative (hermiteReal n))) *
      Polynomial.eval (Real.sqrt 2 * hermiteRoots n i)
        (heatOp n (Lagrange.interpolate Finset.univ (hermiteRoots n)
          (fun j => Polynomial.eval (hermiteRoots n j) (hermiteReal m.val)))) := by
    rw [Lagrange.interpolate_apply, heatOp_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [lagrange_basis_eq hn j, ← mul_assoc, ← map_mul, heatOp_smul, Polynomial.eval_mul,
      Polynomial.eval_C]
    simp only [explicitE, hermiteQ, Matrix.of_apply]
    ring
  rw [hsum]
  have hinterp : Lagrange.interpolate Finset.univ (hermiteRoots n)
      (fun j => Polynomial.eval (hermiteRoots n j) (hermiteReal m.val)) = hermiteReal m.val := by
    symm
    refine Lagrange.eq_interpolate (hermiteRoots_strictMono hn).injective.injOn ?_
    rw [degree_hermiteReal, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast m.isLt
  rw [hinterp, eval_heatOp_hermiteReal n m.val (Nat.le_of_lt m.isLt)]
  simp only [hermiteQ, Matrix.of_apply, eigValDiag]
  have hpow : (Real.sqrt 2) ^ m.val / (Real.sqrt 2) ^ (n - 1) =
      (2 : ℝ) ^ (-(((n - 1 - m.val : ℕ) : ℝ) / 2)) := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hs2 : Real.sqrt 2 = (2 : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow 2
    rw [hs2, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h2pos.le,
      ← Real.rpow_mul h2pos.le, ← Real.rpow_sub h2pos]
    congr 1
    have hle : m.val ≤ n - 1 := by omega
    rw [Nat.cast_sub hle, Nat.cast_sub hn]
    push_cast
    ring
  have hden : (Real.sqrt 2) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hhd : Polynomial.eval (hermiteRoots n i) (Polynomial.derivative (hermiteReal n)) ≠ 0 :=
    deriv_hermiteReal_eval_ne_zero hn i
  have hfm : Real.sqrt (m.val.factorial : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
  calc
    Real.sqrt (n.factorial : ℝ) / Real.sqrt (m.val.factorial : ℝ) /
        ((Real.sqrt 2) ^ (n - 1) *
          Polynomial.eval (hermiteRoots n i) (Polynomial.derivative (hermiteReal n))) *
        ((Real.sqrt 2) ^ m.val * Polynomial.eval (hermiteRoots n i) (hermiteReal m.val))
      = Real.sqrt (n.factorial : ℝ) / Real.sqrt (m.val.factorial : ℝ) *
          (Polynomial.eval (hermiteRoots n i) (hermiteReal m.val) /
            Polynomial.eval (hermiteRoots n i) (Polynomial.derivative (hermiteReal n))) *
          ((Real.sqrt 2) ^ m.val / (Real.sqrt 2) ^ (n - 1)) := by
          field_simp [hden, hhd, hfm]
    _ = _ := by rw [hpow]

lemma explicitE_eq_spectral {n : ℕ} (hn : 1 ≤ n) :
    explicitE n = (hermiteQ n)ᵀ * Matrix.diagonal (eigValDiag n) * hermiteQ n := by
  calc
    explicitE n = explicitE n * 1 := (Matrix.mul_one _).symm
    _ = explicitE n * ((hermiteQ n)ᵀ * hermiteQ n) := by rw [hermiteQ_transpose_mul_self hn]
    _ = (explicitE n * (hermiteQ n)ᵀ) * hermiteQ n := (Matrix.mul_assoc _ _ _).symm
    _ = (hermiteQ n)ᵀ * Matrix.diagonal (eigValDiag n) * hermiteQ n := by
        rw [explicitE_mul_Q_transpose hn]

lemma explicitE_isSymm {n : ℕ} (hn : 1 ≤ n) : (explicitE n).IsSymm := by
  rw [Matrix.IsSymm, explicitE_eq_spectral hn, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

lemma explicitE_mulVec_rowQ {n : ℕ} (hn : 1 ≤ n) (m : Fin n) :
    (explicitE n).mulVec (fun i => hermiteQ n m i) =
      eigValDiag n m • (fun i => hermiteQ n m i) := by
  ext i
  have h := congr_fun (congr_fun (explicitE_mul_Q_transpose hn) i) m
  rw [Matrix.mul_diagonal] at h
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
  simpa [Matrix.mulVec, dotProduct, mul_comm] using h

lemma explicitE_mulVec_ones {n : ℕ} (hn : 1 ≤ n) :
    (explicitE n).mulVec (fun _ => 1) = (fun _ => 1) := by
  have hlast := explicitE_mulVec_rowQ hn ⟨n - 1, by omega⟩
  have heig : eigValDiag n ⟨n - 1, by omega⟩ = 1 := by
    simp [eigValDiag]
  have hrow : (fun i : Fin n => hermiteQ n ⟨n - 1, by omega⟩ i) =
      (1 / Real.sqrt (n : ℝ)) • (fun _ : Fin n => (1 : ℝ)) := by
    ext i
    simp [hermiteQ_last_row hn i]
  rw [heig, one_smul, hrow, Matrix.mulVec_smul] at hlast
  have hs : (1 / Real.sqrt (n : ℝ)) ≠ 0 := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    positivity
  exact smul_right_injective (Fin n → ℝ) hs hlast

/-! ### Section 7: Restriction to `W = meanZeroSubspace n` and exact singular values -/

lemma mem_meanZeroSubspace_iff {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ meanZeroSubspace n ↔ ∑ i : Fin n, u.ofLp i = 0 := by
  rw [meanZeroSubspace, Submodule.mem_orthogonal_singleton_iff_inner_right]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp

lemma explicitE_maps_meanZeroSubspace {n : ℕ} (hn : 1 ≤ n) :
    ∀ u ∈ meanZeroSubspace n, Matrix.toEuclideanLin (explicitE n) u ∈ meanZeroSubspace n := by
  intro u hu
  rw [mem_meanZeroSubspace_iff] at hu ⊢
  have h1 : (∑ i : Fin n, (Matrix.toEuclideanLin (explicitE n) u).ofLp i) =
      ∑ j : Fin n, ((explicitE n)ᵀ *ᵥ (fun _ => 1)) j * u.ofLp j := by
    change (∑ i : Fin n, (explicitE n *ᵥ u.ofLp) i) = _
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h1, (explicitE_isSymm hn).eq, explicitE_mulVec_ones hn]
  simpa using hu

lemma singularValues_explicitE_restrict {n : ℕ} (hn : 3 ≤ n) :
    ∀ k : Fin (n - 1),
      ((Matrix.toEuclideanLin (explicitE n)).restrict
        (explicitE_maps_meanZeroSubspace (by omega))).singularValues k =
        (2 : ℝ) ^ (-((k.val + 1 : ℝ) / 2)) := by
  have h1 : 1 ≤ n := by omega
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  let W := meanZeroSubspace n
  let hW := explicitE_maps_meanZeroSubspace h1
  let T : W →ₗ[ℝ] W := (Matrix.toEuclideanLin (explicitE n)).restrict hW
  let rowVec : Fin (n - 1) → EuclideanSpace ℝ (Fin n) :=
    fun k => WithLp.toLp 2 (fun i : Fin n => hermiteQ n ⟨n - 2 - k.val, by omega⟩ i)
  have hrow_mem : ∀ k : Fin (n - 1), rowVec k ∈ W := by
    intro k
    rw [mem_meanZeroSubspace_iff]
    have hmul := congr_fun (congr_fun (hermiteQ_mul_transpose h1) ⟨n - 2 - k.val, by omega⟩)
      ⟨n - 1, by omega⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hmul
    have hne : (⟨n - 2 - k.val, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; simp at this; omega
    rw [if_neg hne] at hmul
    have hlast : ∀ i : Fin n, hermiteQ n ⟨n - 1, by omega⟩ i = 1 / Real.sqrt (n : ℝ) :=
      hermiteQ_last_row h1
    simp_rw [hlast, ← Finset.sum_mul] at hmul
    have hs : (1 / Real.sqrt (n : ℝ)) ≠ 0 := by
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); positivity
    have hsum0 := (mul_eq_zero.mp hmul).resolve_right hs
    simpa [rowVec] using hsum0
  let vW : Fin (n - 1) → W := fun k => ⟨rowVec k, hrow_mem k⟩
  have hvW_orth : Orthonormal ℝ vW := by
    rw [orthonormal_iff_ite]
    intro a b
    have hinner : inner ℝ (vW a) (vW b) = inner ℝ (rowVec a) (rowVec b) := rfl
    rw [hinner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hmul := congr_fun (congr_fun (hermiteQ_mul_transpose h1)
      ⟨n - 2 - a.val, by omega⟩) ⟨n - 2 - b.val, by omega⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hmul
    have hsum_eq : ∑ i : Fin n, (rowVec b).ofLp i * star (rowVec a).ofLp i =
        ∑ i : Fin n, hermiteQ n ⟨n - 2 - a.val, by omega⟩ i *
          hermiteQ n ⟨n - 2 - b.val, by omega⟩ i := by
      apply Finset.sum_congr rfl; intro i _; simp [rowVec, mul_comm]
    rw [hsum_eq, hmul]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (⟨n - 2 - a.val, by omega⟩ : Fin n) ≠ ⟨n - 2 - b.val, by omega⟩ := by
        intro h; apply hab; apply Fin.ext
        have := congr_arg Fin.val h; simp at this; omega
      rw [if_neg hne, if_neg hab]
  have hdimW : Module.finrank ℝ W = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ {(WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ)))})
    have htot : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    have h1_ne : (WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))) ≠ 0 := by
      intro h0
      have h := congr_arg (fun v : EuclideanSpace ℝ (Fin n) => v.ofLp ⟨0, by omega⟩) h0
      simp at h
    have hspan : Module.finrank ℝ (Submodule.span ℝ {(WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ)))}) = 1 :=
      finrank_span_singleton h1_ne
    have htot' : Module.finrank ℝ (WithLp 2 (Fin n → ℝ)) = n := htot
    rw [hspan, htot'] at hadd
    change Module.finrank ℝ (Submodule.span ℝ {(WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ)))})ᗮ = n - 1
    omega
  let bW_lin : Module.Basis (Fin (n - 1)) ℝ W :=
    basisOfOrthonormalOfCardEqFinrank hvW_orth (by rw [Fintype.card_fin, hdimW])
  have hbW_lin_coe : (bW_lin : Fin (n - 1) → W) = vW :=
    coe_basisOfOrthonormalOfCardEqFinrank hvW_orth (by rw [Fintype.card_fin, hdimW])
  let bW : OrthonormalBasis (Fin (n - 1)) ℝ W :=
    bW_lin.toOrthonormalBasis (by rwa [hbW_lin_coe])
  have hbW_apply : ∀ k : Fin (n - 1), bW k = vW k := fun k => by
    rw [Module.Basis.coe_toOrthonormalBasis, hbW_lin_coe]
  have hT_apply : ∀ k : Fin (n - 1),
      T (bW k) = (2 : ℝ) ^ (-((k.val + 1 : ℝ) / 2)) • bW k := by
    intro k
    rw [hbW_apply]
    apply Subtype.ext
    ext i
    have hmv := congr_fun (explicitE_mulVec_rowQ h1 ⟨n - 2 - k.val, by omega⟩) i
    have hexp : ((n - 1 - (n - 2 - k.val) : ℕ) : ℝ) = (k.val + 1 : ℝ) := by
      have hnat : n - 1 - (n - 2 - k.val) = k.val + 1 := by omega
      rw [hnat]; push_cast; ring
    simp only [eigValDiag, hexp] at hmv
    exact hmv
  have hT_sym : T.IsSymmetric := by
    intro x y
    have hE_sym : (Matrix.toEuclideanLin (explicitE n)).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (explicitE_isSymm h1)
    exact hE_sym x.1 y.1
  have hT_adj : LinearMap.adjoint T = T := hT_sym.adjoint_eq
  let S : W →ₗ[ℝ] W := LinearMap.adjoint T ∘ₗ T
  have hS_apply : ∀ k : Fin (n - 1), S (bW k) = (2 : ℝ) ^ (-((k.val + 1 : ℝ))) • bW k := by
    intro k
    simp only [S, hT_adj, LinearMap.comp_apply, hT_apply, map_smul, smul_smul]
    congr 1
    have h2pos : (0 : ℝ) < 2 := by norm_num
    rw [← Real.rpow_add h2pos]
    congr 1; ring
  have hS_mat : LinearMap.toMatrix bW.toBasis bW.toBasis S =
      Matrix.diagonal (fun k : Fin (n - 1) => (2 : ℝ) ^ (-((k.val + 1 : ℝ)))) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hS_apply j, map_smul,
      ← OrthonormalBasis.coe_toBasis, bW.toBasis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hchar : S.charpoly = ∏ j : Fin (n - 1), (Polynomial.X - Polynomial.C ((2 : ℝ) ^ (-((j.val + 1 : ℝ))))) := by
    rw [← LinearMap.charpoly_toMatrix S bW.toBasis, hS_mat, Matrix.charpoly_diagonal]
  have hS_sym : S.IsSymmetric := T.isSymmetric_adjoint_comp_self
  have hroots : S.charpoly.roots =
      Multiset.map (fun j : Fin (n - 1) => (2 : ℝ) ^ (-((j.val + 1 : ℝ)))) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ _ (by
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
    simp
  have hsort_eig := hS_sym.sort_roots_charpoly_eq_eigenvalues hdimW
  have hantitone : Antitone (fun j : Fin (n - 1) => (2 : ℝ) ^ (-((j.val + 1 : ℝ)))) := by
    intro a b hab
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (a.val : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hab
    linarith
  have hlist_eq : List.ofFn (hS_sym.eigenvalues hdimW) =
      List.ofFn (fun j : Fin (n - 1) => (2 : ℝ) ^ (-((j.val + 1 : ℝ)))) := by
    rw [← hsort_eig, hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def, RCLike.re_to_real,
      Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hantitone.sortedGE_ofFn
  have heig_eq : hS_sym.eigenvalues hdimW =
      fun j : Fin (n - 1) => (2 : ℝ) ^ (-((j.val + 1 : ℝ))) :=
    List.ofFn_injective hlist_eq
  intro k
  rw [T.singularValues_fin hdimW k]
  change Real.sqrt (hS_sym.eigenvalues hdimW k) = (2 : ℝ) ^ (-((k.val + 1 : ℝ) / 2))
  rw [heig_eq, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; ring

/-! ### Main theorem assembly -/

theorem main_proof : type_of% @OMA.S_arxiv_2604_11922.main := by
  intro n hn
  have h2 : 2 ≤ n := by omega
  have h1 : 1 ≤ n := by omega
  refine ⟨?_, ?_⟩
  · obtain ⟨h, hh⟩ := exists_normalizedHermiteRoots h2
    obtain ⟨E, hE⟩ := exists_couplingMatrix h2 hh
    exact ⟨h, hh, E, hE⟩
  · intro h hh E hE
    have hEeq : E = explicitE n := couplingMatrix_eq_explicit h2 hh hE
    subst hEeq
    exact ⟨explicitE_isSymm h1, explicitE_mulVec_ones h1,
      explicitE_maps_meanZeroSubspace h1, singularValues_explicitE_restrict hn⟩

end Arxiv260411922Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_11922.main :=
  Arxiv260411922Proof.main_proof
