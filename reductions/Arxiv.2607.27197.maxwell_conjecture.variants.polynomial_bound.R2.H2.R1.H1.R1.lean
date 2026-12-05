import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Separate local approximation from the algebraic root count

For a prescribed Hessian margin, the nearest-site construction has at most
n² choices of center and active subset. The analytic step assigns a finite
sample to regular zeros of polynomial fields restricted to one radius graph.
The algebraic step bounds any finite set of those regular zeros by perturbing
the three spatial equations with pure powers. The radius equation replaces
the square of the radius variable by a spatial quadratic. With weight two
on the radius and weight one on space all four replacements decrease weight.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H1_R1
open Arxiv.«2607.27197»

/-- A conditioned sample is accounted for by regular zeros on at most n²
one-radius polynomial charts. The weighted degree is linear in L+1. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → ∀ (L : ℕ) (T : Finset (EuclideanSpace ℝ (Fin 3))),
    (∀ x ∈ T, x ∈ equilibria q a) →
    (∀ x ∈ T, let F := fun y : EuclideanSpace ℝ (Fin 3) =>
        ∑ j, (q j / ‖y - a j‖ ^ 3) • (y - a j)
      let A := ∑ j, |q j| / ‖x - a j‖ ^ 2
      ∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
        A * ‖v‖ ≤ (2 : ℝ) ^ L * ‖x - a j‖ * ‖fderiv ℝ F x v‖) →
    ∃ (a' : Fin (n^2) → EuclideanSpace ℝ (Fin 3))
      (p' : Fin (n^2) → Fin 3 → MvPolynomial (Fin 1 ⊕ Fin 3) ℝ) (S : Fin (n^2) → Finset (EuclideanSpace ℝ (Fin 3))),
      T.card ≤ ∑ i, (S i).card ∧ ∀ i,
        (∀ k u, u ∈ (p' i k).support →
          Finsupp.weight (Sum.elim (fun _ : Fin 1 => 2) (fun _ : Fin 3 => 1)) u < B*(L+1)) ∧
        (∀ x ∈ S i, let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
          WithLp.toLp 2 (fun k => MvPolynomial.eval
            (Sum.elim (fun _ : Fin 1 => ‖y-a' i‖) (fun j => y j)) (p' i k))
        ContDiffAt ℝ 1 F x ∧ F x = 0 ∧ (fderiv ℝ F x).IsInvertible)

/-- The pure-power bound for a finite collection of regular roots on a
single radius graph. Extra singular or positive-dimensional components
elsewhere in the same system are allowed. -/
def H2 : Prop :=
  ∀ (D : ℕ) (a : EuclideanSpace ℝ (Fin 3)) (p : Fin 3 → MvPolynomial (Fin 1 ⊕ Fin 3) ℝ) (S : Finset (EuclideanSpace ℝ (Fin 3))),
    (∀ k u, u ∈ (p k).support →
      Finsupp.weight (Sum.elim (fun _ : Fin 1 => 2) (fun _ : Fin 3 => 1)) u < D) →
    (∀ x ∈ S, let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
          WithLp.toLp 2 (fun k => MvPolynomial.eval
            (Sum.elim (fun _ : Fin 1 => ‖y-a‖) (fun j => y j)) (p k))
        ContDiffAt ℝ 1 F x ∧ F x = 0 ∧ (fderiv ℝ F x).IsInvertible) → S.card ≤ 2*D^3

theorem main : H1 → H2 → OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1.H1 := by
  rintro ⟨B, hcharts⟩ hroot
  refine ⟨2*B^3, ?_⟩
  intro n hn q a ha hq L T hT hgood
  obtain ⟨b, p, S, hsum, hs⟩ := hcharts n hn q a ha hq L T hT hgood
  calc
    T.card ≤ ∑ i, (S i).card := hsum
    _ ≤ ∑ _i : Fin (n^2), 2*(B*(L+1))^3 := Finset.sum_le_sum fun i _ =>
      hroot (B*(L+1)) (b i) (p i) (S i) (hs i).1 (hs i).2
    _ = 2*B^3*n^2*(L+1)^3 := by simp [mul_pow]; ring

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H1_R1
