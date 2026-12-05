import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3 of WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2
-- Credit: @j-k01
-- uses note #521927
-- uses note #522298
-- uses note #524703

/-!
# Quadratic descent for the number-field BSD rank lower bound

A counterexample of least absolute field degree must be primitive under
quadratic descent if the algebraic rank is bounded by the two ranks over the
smaller field and the Hasse–Weil series has the quadratic factorization away from
finitely many Euler factors.
The hypotheses separate the point groups, the analytic factorization, and
the lower bound for those curves that have no such presentation.

In the arithmetic step, trace and antitrace take values in the point groups
of the original curve and its twist. A change of Weierstrass variables on
the upper curve is allowed. The analytic step uses the two native series
on their common half-plane of convergence, after multiplication on either
side by finite Dirichlet polynomials that are nonzero at 1. This permits
omitting finitely many local Euler factors. Analyticity of those finite
sums and the meromorphic identity theorem give additivity of the central
order, including poles and the identically zero germ. The induction applies the same lower bound
to both curves over the smaller number field.

The quadratic transfer and the meromorphic uniqueness argument build on
@theopavlove's notes #521927 and #522298. For the classical arithmetic
rank formula see Visualisation and 2n-descents, Proposition 3.16.
-/

open scoped Classical WeierstrassCurve.Affine BigOperators Topology
open WeierstrassCurve
namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3

/-- The point-group rank over a quadratic extension is bounded by the two
ground-field ranks, also after an admissible change of coordinates. -/
def H1 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (a b d : K) (t : F) (v : VariableChange F),
    Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t^2 = algebraMap K F d →
    let A : Affine K := ⟨0,0,0,a,b⟩
    let D : Affine K := ⟨0,0,0,d^2*a,d^3*b⟩
    A.IsElliptic → D.IsElliptic →
      Module.finrank ℤ (v • (A⁄F)).toAffine.Point ≤
        Module.finrank ℤ A.Point + Module.finrank ℤ D.Point

/-- Continuation of the two factors and Artin factorization in the
convergence half-plane, allowing finite Dirichlet-polynomial corrections
on both sides which are nonzero at the center. -/
def H2 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (a b d : K) (t : F) (v : VariableChange F),
    Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t^2 = algebraMap K F d →
    let A : Affine K := ⟨0,0,0,a,b⟩
    let D : Affine K := ⟨0,0,0,d^2*a,d^3*b⟩
    A.IsElliptic → D.IsElliptic → ∀ L : ℂ → ℂ,
      HasseWeil.HasMeromorphicContinuation (v • (A⁄F)) L →
      ∃ (L₁ L₂ : ℂ → ℂ) (S T : Finset ℕ) (c e : ℕ → ℤ),
        let P := fun z : ℂ ↦ ∑ n ∈ S, (c n : ℂ) * Complex.exp (-z * (Real.log ((n:ℝ)+1) : ℂ))
        let Q := fun z : ℂ ↦ ∑ n ∈ T, (e n : ℂ) * Complex.exp (-z * (Real.log ((n:ℝ)+1) : ℂ))
        HasseWeil.HasMeromorphicContinuation A L₁ ∧
        HasseWeil.HasMeromorphicContinuation D L₂ ∧ P 1 ≠ 0 ∧ Q 1 ≠ 0 ∧
        ∀ z : ℂ, 3/2 < z.re →
          P z * (v • (A⁄F)).LSeries z = Q z * (A.LSeries z * D.LSeries z)

/-- The lower bound on curves over number fields which admit no quadratic
descent of the displayed kind, in any admissible model. -/
def H3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (E : Affine F) [E.IsElliptic],
    (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [Algebra K F]
      [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
      (a b d : K) (t : F) (v : VariableChange F),
      Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t^2 = algebraMap K F d →
      let A : Affine K := ⟨0,0,0,a,b⟩
      let D : Affine K := ⟨0,0,0,d^2*a,d^3*b⟩
      A.IsElliptic → D.IsElliptic → E ≠ v • (A⁄F)) →
    ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
      (Module.finrank ℤ E.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1

private theorem finite_polynomial_analytic (S : Finset ℕ) (c : ℕ → ℤ) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ ∑ n ∈ S, (c n : ℂ) * Complex.exp (-w * (Real.log ((n:ℝ)+1) : ℂ))) z := by
  refine Finset.analyticAt_fun_sum _ fun n hn ↦ ?_
  fun_prop

/-- The meromorphic identity theorem in the form needed for clearing the
finite correction factors, following HasseWeil.HasMeromorphicContinuation.unique. -/
private theorem halfplane_germ {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (agree : ∀ z : ℂ, 3/2 < z.re → f z = g z) :
    f =ᶠ[𝓝[≠] (1:ℂ)] g := by
  have htwo : meromorphicOrderAt (f-g) 2 = ⊤ := meromorphicOrderAt_eq_top_iff.2 <|
    Filter.eventually_of_mem (nhdsWithin_le_nhds <| (Complex.isOpen_re_gt (3/2)).mem_nhds
      (by norm_num)) fun z hz ↦ sub_eq_zero.2 (agree z hz)
  have hone : meromorphicOrderAt (f-g) 1 = ⊤ := not_not.1 fun h ↦
    (hf.sub hg).exists_meromorphicOrderAt_ne_top_iff_forall.1 ⟨1,h⟩ 2 htwo
  exact (meromorphicOrderAt_eq_top_iff.1 hone).mono fun z hz ↦ sub_eq_zero.1 hz

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.H2 := by
  intro arithmetic analytic primitive
  have work (n : ℕ) : ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F],
      Module.finrank ℚ F = n → ∀ (E : Affine F) [E.IsElliptic] (L : ℂ → ℂ),
        HasseWeil.HasMeromorphicContinuation E L →
        (Module.finrank ℤ E.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro F _ _ _ hn E _ L hL
      classical
      by_contra bad
      apply bad
      apply primitive F E ?_ L hL
      intro K _ _ _ _ _ _ _ a b d t v hd nonsquare ht root A D hA hD he
      change A.IsElliptic at hA
      change D.IsElliptic at hD
      change E = v • (A⁄F) at he
      letI : A.IsElliptic := hA
      letI : D.IsElliptic := hD
      have smaller : Module.finrank ℚ K < n := by
        have tower := Module.finrank_mul_finrank ℚ K F
        rw [hd,hn] at tower
        have positive : 0 < Module.finrank ℚ K := Module.finrank_pos
        omega
      have hupper : HasseWeil.HasMeromorphicContinuation (v • (A⁄F)) L := he ▸ hL
      obtain ⟨L₁,L₂,S,T,c,e,h₁,h₂,hP,hQ,fac⟩ :=
        analytic K F a b d t v hd nonsquare ht root hA hD L hupper
      have left := ih (Module.finrank ℚ K) smaller K rfl A L₁ h₁
      have right := ih (Module.finrank ℚ K) smaller K rfl D L₂ h₂
      let P := fun z : ℂ ↦ ∑ n ∈ S, (c n : ℂ) * Complex.exp (-z * (Real.log ((n:ℝ)+1) : ℂ))
      let Q := fun z : ℂ ↦ ∑ n ∈ T, (e n : ℂ) * Complex.exp (-z * (Real.log ((n:ℝ)+1) : ℂ))
      have pA (z : ℂ) : AnalyticAt ℂ P z := finite_polynomial_analytic S c z
      have qA (z : ℂ) : AnalyticAt ℂ Q z := finite_polynomial_analytic T e z
      have pm : Meromorphic P := fun z ↦ (pA z).meromorphicAt
      have qm : Meromorphic Q := fun z ↦ (qA z).meromorphicAt
      have germ : P*L =ᶠ[𝓝[≠] (1:ℂ)] Q*(L₁*L₂) := by
        apply halfplane_germ (pm.mul hupper.1) (qm.mul (h₁.1.mul h₂.1))
        intro z hz
        simp only [Pi.mul_apply]
        rw [hupper.2 z hz,h₁.2 z hz,h₂.2 z hz]
        exact fac z hz
      have ord := meromorphicOrderAt_congr germ
      rw [meromorphicOrderAt_mul_of_ne_zero (pA 1) hP,
        meromorphicOrderAt_mul_of_ne_zero (qA 1) hQ,meromorphicOrderAt_mul (h₁.1 1) (h₂.1 1)] at ord
      have bound := arithmetic K F a b d t v hd nonsquare ht root hA hD
      have rb : (Module.finrank ℤ (v • (A⁄F)).toAffine.Point : WithTop ℤ) ≤
          (Module.finrank ℤ A.Point : WithTop ℤ) + Module.finrank ℤ D.Point := by
        exact_mod_cast bound
      have result : (Module.finrank ℤ (v • (A⁄F)).toAffine.Point : WithTop ℤ) ≤
          meromorphicOrderAt L 1 := by
        rw [ord]
        exact rb.trans (add_le_add left right)
      exact bad (he.symm ▸ result)
  intro F _ _ _ E _ L hL
  exact work (Module.finrank ℚ F) F rfl E L hL

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3
