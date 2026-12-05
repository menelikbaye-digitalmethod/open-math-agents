import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R4
-- Credit: @perturbedmuffin
-- Pull G back along t -> a + t (b - a): a univariate polynomial of degree at most the total degree of G,
-- nonzero because G does not vanish at some point of the line; every zero of G on the line is the image
-- of a root, so their number is at most the number of roots.

namespace LineCurveCap

/-- Evaluating the pullback at t is evaluating G at the point with parameter t. -/
theorem eval_pull (a b : EuclideanSpace ℝ (Fin 2)) (G : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    Polynomial.eval t (MvPolynomial.aeval
      (fun i : Fin 2 => Polynomial.C (b i - a i) * Polynomial.X + Polynomial.C (a i)) G)
    = MvPolynomial.eval (fun i => (b i - a i) * t + a i) G := by
  induction G using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C, ← Polynomial.C_eq_algebraMap, Polynomial.eval_C]
  | add p q hp hq =>
    rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p n hp =>
    rw [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, hp, map_mul, MvPolynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_C]

/-- The pullback has degree at most the total degree. -/
theorem natDegree_pull_le (a b : EuclideanSpace ℝ (Fin 2)) (G : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.aeval
      (fun i : Fin 2 => Polynomial.C (b i - a i) * Polynomial.X + Polynomial.C (a i)) G).natDegree
    ≤ G.totalDegree := by
  have h := MvPolynomial.aeval_natDegree_le G (le_refl G.totalDegree)
    (fun i : Fin 2 => Polynomial.C (b i - a i) * Polynomial.X + Polynomial.C (a i)) (n := 1)
    (fun _ => Polynomial.natDegree_linear_le)
  rwa [mul_one] at h

/-- Coordinates of a point of the line. -/
theorem coord (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b t : EuclideanSpace ℝ (Fin 2)) i = (b i - a i) * t + a i := by
  rw [AffineMap.lineMap_apply_module']
  simp [mul_comm]

theorem on_line {a b p : EuclideanSpace ℝ (Fin 2)} (h : p ∈ line[ℝ, a, b]) :
    ∃ t : ℝ, AffineMap.lineMap a b t = p := by
  exact mem_affineSpan_pair_iff_exists_lineMap_eq.mp h

end LineCurveCap

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4.H1 := by
  intro G S a b _hab hne
  classical
  have hval : ∀ t : ℝ,
      MvPolynomial.eval (fun i => (AffineMap.lineMap a b t : EuclideanSpace ℝ (Fin 2)) i) G
      = Polynomial.eval t (MvPolynomial.aeval
          (fun i : Fin 2 => Polynomial.C (b i - a i) * Polynomial.X + Polynomial.C (a i)) G) := by
    intro t
    have e : (fun i : Fin 2 => (AffineMap.lineMap a b t : EuclideanSpace ℝ (Fin 2)) i)
        = (fun i : Fin 2 => (b i - a i) * t + a i) :=
      funext (fun i => LineCurveCap.coord a b t i)
    rw [LineCurveCap.eval_pull, e]
  have hg0 : MvPolynomial.aeval
      (fun i : Fin 2 => Polynomial.C (b i - a i) * Polynomial.X + Polynomial.C (a i)) G ≠ 0 := by
    obtain ⟨p, hp, hpG⟩ := hne
    obtain ⟨t, rfl⟩ := LineCurveCap.on_line hp
    intro h0
    apply hpG
    rw [hval t, h0, Polynomial.eval_zero]
  refine le_trans (Finset.card_le_card (t := ((MvPolynomial.aeval
      (fun i : Fin 2 => Polynomial.C (b i - a i) * Polynomial.X + Polynomial.C (a i)) G).roots.toFinset.image
      (fun t : ℝ => (AffineMap.lineMap a b t : EuclideanSpace ℝ (Fin 2))))) ?_) ?_
  · intro p hp
    obtain ⟨-, hpl, hpG⟩ := Finset.mem_filter.mp hp
    obtain ⟨t, rfl⟩ := LineCurveCap.on_line hpl
    refine Finset.mem_image.mpr ⟨t, ?_, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg0, Polynomial.IsRoot.def, ← hval t]
    exact hpG
  · exact le_trans Finset.card_image_le (le_trans (Multiset.toFinset_card_le _)
      (le_trans (Polynomial.card_roots' _) (LineCurveCap.natDegree_pull_le a b G)))
