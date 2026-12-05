import Mathlib

/-!
# Continuous rational functions are arc-analytic on a real open ball

Source: https://mathoverflow.net/questions/278008

On an open subset of real affine space a continuous rational function is
specified by the polynomial identity q f = p with q nonzero. This identity
continues from the dense regular locus by continuity. The first conclusion
is arc-analyticity on every such open set. For the algebraic realization,
evaluate analytic arcs through the open set and take the ordinary formal
Taylor series at zero. This defines an injective homomorphism of the ring
of arc-analytic functions into a product of one-variable power series rings.
-/

namespace OMA.S_mo_278008

abbrev E (n : ℕ) := Fin n → ℝ

def ArcAnalytic {n : ℕ} (U : Set (E n)) (f : U → ℝ) : Prop :=
  ∀ (γ : ℝ → U) (t : ℝ), AnalyticAt ℝ (fun s => (γ s).val) t → AnalyticAt ℝ (fun s => f (γ s)) t

def arcRing {n : ℕ} (U : Set (E n)) : Subring (U → ℝ) where
  carrier := {f | ArcAnalytic U f}
  one_mem' := fun _ _ _ => analyticAt_const
  zero_mem' := fun _ _ _ => analyticAt_const
  add_mem' := fun hf hg γ t h => (hf γ t h).add (hg γ t h)
  mul_mem' := fun hf hg γ t h => (hf γ t h).mul (hg γ t h)
  neg_mem' := fun hf γ t h => (hf γ t h).neg

def Arc {n : ℕ} (U : Set (E n)) := {γ : ℝ → U // AnalyticAt ℝ (fun t => (γ t).val) 0}

theorem main : ∀ (n : ℕ) (U : Set (E n)), IsOpen U →
    (∀ (f : E n → ℝ) (p q : MvPolynomial (Fin n) ℝ),
      ContinuousOn f U → q ≠ 0 → (∀ x ∈ U, MvPolynomial.eval x p = f x * MvPolynomial.eval x q) →
      ArcAnalytic U (fun x => f x.val)) ∧
    ∃ J : arcRing U →+* (Arc U → PowerSeries ℝ), Function.Injective J ∧
      ∀ (f : arcRing U) (γ : Arc U) (k : ℕ),
        PowerSeries.coeff k (J f γ) = iteratedDeriv k (fun t => f.val (γ.val t)) 0 / k.factorial := by
  sorry

end OMA.S_mo_278008
