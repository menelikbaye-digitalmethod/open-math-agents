import OMAStatements.S_mo_422857
import Mathlib
open scoped BigOperators
namespace Aux
noncomputable def P (n : ℕ) (a : ℕ → ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (n+1), Polynomial.monomial i (a i)
lemma ev (n) (a : ℕ → ℝ) (z : ℝ) : (P n a).eval z = ∑ i ∈ Finset.range (n+1), a i * z^i := by
  simp [P, Polynomial.eval_finset_sum]
lemma co (n) (a : ℕ → ℝ) (i : ℕ) (hi : i ≤ n) : (P n a).coeff i = a i := by
  simp [P, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.mem_range, Nat.lt_succ_iff, hi]
lemma ext (p q : Polynomial ℝ) (h : ∀ z : ℝ, p.eval z = q.eval z) : p = q := by
  exact Polynomial.funext h
lemma ds (n) (a : ℕ → ℝ → ℝ) (ha : ∀ i, Differentiable ℝ (a i)) (z x : ℝ) :
  deriv (fun y => ∑ i ∈ Finset.range (n+1), a i y * z^i) x =
    ∑ i ∈ Finset.range (n+1), deriv (a i) x * z^i := by
  have H := HasDerivAt.sum (u := Finset.range (n+1)) (fun i _ => (ha i x).hasDerivAt.mul_const (z^i))
  have eq : (fun y => ∑ i ∈ Finset.range (n+1), a i y * z^i) =
      ∑ i ∈ Finset.range (n+1), (fun y => a i y * z^i) := by
    funext y
    simp
  rw [eq]
  exact H.deriv
end Aux

theorem OMA.solution : type_of% @OMA.S_mo_422857.main := by
  intro n u f g h hu hf hg hh h0 E1 E2 E3
  have df (i) := (hf i).differentiable (by simp)
  have dg (i) := (hg i).differentiable (by simp)
  have dh (i) := (hh i).differentiable (by simp)
  have A (i) (hi : i ≤ n) (x : ℝ) : deriv (f i) x = 2 * (g i x - f i x) := by
    have H : Aux.P n (fun j => deriv (f (n-j)) x) = Polynomial.C 2 *
        (Aux.P n (fun j => g (n-j) x) - Aux.P n (fun j => f (n-j) x)) := by
      apply Aux.ext
      intro z
      simpa [Aux.ev, Aux.ds n _ (fun j => df (n-j)), Polynomial.eval_mul, Polynomial.eval_sub] using E1 z x
    have C := congrArg (fun p : Polynomial ℝ => p.coeff (n-i)) H
    simpa [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Aux.co, Nat.sub_le, Nat.sub_sub_self hi] using C
  have B (i) (hi : i < n) (x : ℝ) : deriv (g (i+1)) x = (4*u x - deriv (deriv u) x) * f i x - h i x := by
    have H : Polynomial.X * Aux.P n (fun j => deriv (g (n-j)) x) =
      Polynomial.C (4*u x - deriv (deriv u) x) * Aux.P n (fun j => f (n-j) x) - Aux.P n (fun j => h (n-j) x) := by
      apply Aux.ext
      intro z
      simpa [Aux.ev, Aux.ds n _ (fun j => dg (n-j)), Polynomial.eval_mul, Polynomial.eval_sub] using E2 z x
    have C := congrArg (fun p : Polynomial ℝ => p.coeff (n-i)) H
    have hn : n-i = (n-i-1)+1 := by omega
    rw [hn, Polynomial.coeff_X_mul] at C
    rw [Aux.co n _ (n-i-1) (by omega)] at C
    have hidx : n - (n-i-1) = i+1 := by omega
    simpa only [← hn, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Aux.co n _ _ (Nat.sub_le _ _), hidx, Nat.sub_sub_self (Nat.le_of_lt hi)] using C
  have C (i) (hi : i ≤ n) (x : ℝ) : deriv (h i) x = 2*h i x - 2*(4*u x - deriv (deriv u) x)*g i x := by
    have H : Aux.P n (fun j => deriv (h (n-j)) x) = Polynomial.C 2 * Aux.P n (fun j => h (n-j) x) -
      Polynomial.C (2*(4*u x - deriv (deriv u) x)) * Aux.P n (fun j => g (n-j) x) := by
      apply Aux.ext
      intro z
      simpa [Aux.ev, Aux.ds n _ (fun j => dh (n-j)), Polynomial.eval_mul, Polynomial.eval_sub] using E3 z x
    have D := congrArg (fun p : Polynomial ℝ => p.coeff (n-i)) H
    simpa only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Aux.co n _ _ (Nat.sub_le _ _), Nat.sub_sub_self hi] using D
  intro l hl hln x
  have smoothD {v : ℝ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
      ContDiff ℝ (⊤ : ℕ∞) (deriv v) := by
    exact (contDiff_infty_iff_deriv.mp hv).2
  have ddf (i) : Differentiable ℝ (deriv (f i)) :=
    (smoothD (hf i)).differentiable (by simp)
  have ddg (i) : Differentiable ℝ (deriv (g i)) :=
    (smoothD (hg i)).differentiable (by simp)
  have du : Differentiable ℝ u := hu.differentiable (by simp)
  have dddu : Differentiable ℝ (deriv (deriv u)) :=
    (smoothD (smoothD hu)).differentiable (by simp)
  have A' (i) (hi : i ≤ n) (y : ℝ) :
      deriv (deriv (f i)) y = 2 * (deriv (g i) y - deriv (f i) y) := by
    have eq : deriv (f i) = fun t => 2 * (g i t - f i t) := funext (A i hi)
    conv_lhs => rw [eq]
    exact (((dg i y).hasDerivAt.sub (df i y).hasDerivAt).const_mul 2).deriv
  have A'' : deriv (deriv (deriv (f l))) x =
      2 * (deriv (deriv (g l)) x - deriv (deriv (f l)) x) := by
    have eq : deriv (deriv (f l)) = fun t => 2 * (deriv (g l) t - deriv (f l) t) := funext (A' l hln)
    conv_lhs => rw [eq]
    exact (((ddg l x).hasDerivAt.sub (ddf l x).hasDerivAt).const_mul 2).deriv
  have hm : l - 1 < n := by omega
  have hs : l - 1 + 1 = l := by omega
  have B' : deriv (deriv (g l)) x =
      (4 * deriv u x - deriv (deriv (deriv u)) x) * f (l-1) x +
      (4*u x - deriv (deriv u) x) * deriv (f (l-1)) x - deriv (h (l-1)) x := by
    have eq : deriv (g l) = fun t => (4*u t - deriv (deriv u) t) * f (l-1) t - h (l-1) t := by
      funext t
      simpa only [hs] using B (l-1) hm t
    conv_lhs => rw [eq]
    exact (((((du x).hasDerivAt.const_mul 4).sub (dddu x).hasDerivAt).mul
      (df (l-1) x).hasDerivAt).sub (dh (l-1) x).hasDerivAt).deriv
  have b := B (l-1) hm x
  rw [hs] at b
  have a := A' l hln x
  have c := C (l-1) (by omega) x
  have ap := A (l-1) (by omega) x
  nlinarith [congrArg (fun t : ℝ => (4*u x - deriv (deriv u) x) * t) ap]
