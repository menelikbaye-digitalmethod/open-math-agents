import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R3
import Mathlib

/-!
# Steiner Four-Line Packing, Univariate Bézout Restriction, and Star Cap Lemmas
Shared proved hypotheses `H1`, `H2`, `H3` for `Erdos101.R1.H2.R2.H2.R3` and `Erdos101.R1.H2.R3.H2.R3`.
-/

-- Credit: @DPS0340

namespace Scratch101R1H2R2H2R3

open EuclideanGeometry Finset MvPolynomial
open scoped BigOperators Classical

private noncomputable def restrictLine (p₀ v : ℝ²) : MvPolynomial (Fin 2) ℝ →+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X)

private lemma eval_restrictLine (p₀ v : ℝ²) (P : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    (restrictLine p₀ v P).eval t = MvPolynomial.eval (fun i => p₀ i + t * v i) P := by
  let lhs : MvPolynomial (Fin 2) ℝ →+* ℝ := (Polynomial.evalRingHom t).comp (restrictLine p₀ v)
  let rhs : MvPolynomial (Fin 2) ℝ →+* ℝ := MvPolynomial.eval (fun i => p₀ i + t * v i)
  change lhs P = rhs P
  have heq : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [lhs, rhs, restrictLine]
    · intro i; simp [lhs, rhs, restrictLine]; ring
  exact congrArg (fun f => f P) heq

private lemma restrictLine_monomial (p₀ v : ℝ²) (m : Fin 2 →₀ ℕ) (c : ℝ) :
    restrictLine p₀ v (MvPolynomial.monomial m c) =
      Polynomial.C c *
        (Polynomial.C (p₀ 0) + Polynomial.C (v 0) * Polynomial.X) ^ (m 0) *
        (Polynomial.C (p₀ 1) + Polynomial.C (v 1) * Polynomial.X) ^ (m 1) := by
  have h1 : MvPolynomial.monomial m c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ (m 0) * MvPolynomial.X 1 ^ (m 1) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    ring
  rw [h1, map_mul, map_mul, map_pow, map_pow]
  simp [restrictLine]

private lemma restrictLine_natDegree_le (p₀ v : ℝ²) (F : MvPolynomial (Fin 2) ℝ) :
    (restrictLine p₀ v F).natDegree ≤ F.totalDegree := by
  have hlin : ∀ i : Fin 2, (Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 := by
    intro i
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans (by simp)
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun m hm => ?_⟩
  simp only [Function.comp_apply, restrictLine_monomial]
  have hm_tot : m 0 + m 1 ≤ F.totalDegree := by
    have hs : m.sum (fun _ k => k) = m 0 + m 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    rw [← hs]
    exact Finset.le_sup (f := fun u : Fin 2 →₀ ℕ => u.sum fun _ k => k) hm
  have d0 : ((Polynomial.C (p₀ 0) + Polynomial.C (v 0) * Polynomial.X) ^ (m 0)).natDegree ≤ m 0 := by
    calc
      _ ≤ m 0 * (Polynomial.C (p₀ 0) + Polynomial.C (v 0) * Polynomial.X).natDegree :=
        Polynomial.natDegree_pow_le
      _ ≤ m 0 * 1 := Nat.mul_le_mul_left _ (hlin 0)
      _ = m 0 := Nat.mul_one _
  have d1 : ((Polynomial.C (p₀ 1) + Polynomial.C (v 1) * Polynomial.X) ^ (m 1)).natDegree ≤ m 1 := by
    calc
      _ ≤ m 1 * (Polynomial.C (p₀ 1) + Polynomial.C (v 1) * Polynomial.X).natDegree :=
        Polynomial.natDegree_pow_le
      _ ≤ m 1 * 1 := Nat.mul_le_mul_left _ (hlin 1)
      _ = m 1 := Nat.mul_one _
  have dprod1 : (Polynomial.C (MvPolynomial.coeff m F) *
      (Polynomial.C (p₀ 0) + Polynomial.C (v 0) * Polynomial.X) ^ (m 0)).natDegree ≤ m 0 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact d0
  refine Polynomial.natDegree_mul_le.trans ?_
  omega

theorem h2_univariate_bezout :
    ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
      ∀ (p₀ v : ℝ²) (t₀ : ℝ),
        MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
        ∀ R : Finset ℝ,
          (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d := by
  intro d F hdeg p₀ v t₀ hne0 R
  set g : Polynomial ℝ := restrictLine p₀ v F
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hne0
    rw [← eval_restrictLine p₀ v F t₀]
    change g.eval t₀ = 0
    rw [hg0, Polynomial.eval_zero]
  have hg_deg : g.natDegree ≤ d := (restrictLine_natDegree_le p₀ v F).trans hdeg
  have hr : R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0) ⊆
      g.roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot.def]
    change (restrictLine p₀ v F).eval t = 0
    rw [eval_restrictLine p₀ v F t]
    exact (Finset.mem_filter.mp ht).2
  exact (Finset.card_le_card hr).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' g).trans hg_deg))

end Scratch101R1H2R2H2R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R3.H2 := Scratch101R1H2R2H2R3.h2_univariate_bezout
