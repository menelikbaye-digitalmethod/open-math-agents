import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3 (the first nonzero Taylor derivative at 1 of the
-- Hecke L-function of a cusp form attached to E sits at the growth exponent of the descent counts).
-- Credit: @mht77

/-!
The parent step asks, for an elliptic curve E over ℚ and a weight-two cusp form f on Γ₀(N) whose
q-expansion coefficients are those of the L-series of E, for a natural number a such that
(i) L(f, s) vanishes to order exactly a at s = 1 and (ii) the products
#(E(ℚ)/2ⁿE(ℚ)) · #Ш(E)[2ⁿ] are eventually nonzero and grow by exactly 2 ^ a.

This file separates three things.

H1 (analytic, about cusp forms only, no elliptic curve): the Hecke L-function of a nonzero
   weight-two cusp form on Γ₀(N) has a finite order of vanishing at s = 1. It only says that
   L(f, s) is not identically zero.
H2 (order at most 1): statement (ii) for every entire function M that agrees with the Dirichlet
   series of E on Re s > 2 and vanishes to order a ≤ 1 at s = 1. No modular form appears. This is
   the range covered by the theorems of Gross-Zagier and Kolyvagin together with modularity; none
   of that is formalised here, so it is kept as a step.
H3 (order at least 2): the same statement for a ≥ 2. This is the part of the conjecture that is
   open.

main: f is nonzero because its first coefficient is the coefficient 1 of the L-series of E, which
   equals 1 (`LFunction_apply_one`, the value at 1 of an Euler product). H1 gives a. The Hecke
   L-function of f is entire and equals the Dirichlet series of E on Re s > 2 (lemma
   `hecke_eq_dirichlet_of_two_lt` of the parent reduction), so H2 or H3 applies to it.

Nothing here is progress on the conjecture itself: H1 is a well-definedness statement, and
H2, H3 are the parent step restated without the cusp form and split at analytic rank 1.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    f ≠ 0 → ∃ a : ℕ, analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = a

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (M : ℂ → ℂ), Differentiable ℂ M →
    (∀ s : ℂ, 2 < s.re → M s = LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) s) →
    ∀ a : ℕ, a ≤ 1 → analyticOrderAt M 1 = a →
      let D : ℕ → ℕ := fun n ↦
        Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
      let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      ∃ K, ∀ n, K ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ a * (D n * s n)

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (M : ℂ → ℂ), Differentiable ℂ M →
    (∀ s : ℂ, 2 < s.re → M s = LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) s) →
    ∀ a : ℕ, 2 ≤ a → analyticOrderAt M 1 = a →
      let D : ℕ → ℕ := fun n ↦
        Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
      let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      ∃ K, ∀ n, K ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ a * (D n * s n)

/-- An Euler product of arithmetic functions that all take the value `1` at `1` takes the value
`1` at `1`, whether or not the product converges. -/
lemma eulerProduct_apply_one {ι R : Type*} [CommSemiring R] (f : ι → ArithmeticFunction R)
    (hf : ∀ i, f i 1 = 1) : ArithmeticFunction.eulerProduct f 1 = 1 := by
  classical
  let _ : UniformSpace R := ⊥
  let _ : UniformSpace (ArithmeticFunction R) := ArithmeticFunction.uniformSpace
  have : DiscreteTopology R := ⟨rfl⟩
  have h2 : ∀ s : Finset ι, (∏ i ∈ s, f i) 1 = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, ArithmeticFunction.mul_apply_one, hf, ih, one_mul]
  by_cases hm : Multipliable f
  · have hcont : Continuous (fun g : ArithmeticFunction R ↦ (g : ℕ → R) 1) :=
      (continuous_apply 1).comp continuous_induced_dom
    have h1 : Filter.Tendsto (fun s : Finset ι ↦ (∏ i ∈ s, f i) 1) Filter.atTop
        (nhds (ArithmeticFunction.eulerProduct f 1)) := (hcont.tendsto _).comp hm.hasProd
    simp_rw [h2] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  · rw [ArithmeticFunction.eulerProduct, tprod_eq_one_of_not_multipliable hm]
    simp

/-- The coefficient at `1` of the L-function of a Weierstrass curve over a number field is `1`. -/
lemma LFunction_apply_one {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K) :
    E.LFunction 1 = 1 := by
  unfold WeierstrassCurve.LFunction
  apply eulerProduct_apply_one
  intro p
  simp [WeierstrassCurve.localEulerFactor, WeierstrassCurve.localPowerSeries]

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.H3 := by
  intro h1 h2 h3 E hE N hN f hc
  have hf : f ≠ 0 := by
    rintro rfl
    have h := hc 1 le_rfl
    rw [show ((0 : CuspForm _ 2) : UpperHalfPlane → ℂ) = 0 from rfl,
      UpperHalfPlane.qExpansion_zero, LFunction_apply_one] at h
    simp at h
  obtain ⟨a, ha⟩ := h1 N f hf
  have hdiff : Differentiable ℂ (ModularForm.L (two_pos : (0 : ℤ) < 2) f) :=
    CuspForm.differentiable_L _ f
  obtain ⟨hlow, hne⟩ :=
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hdiff.analyticAt 1)).mp ha
  have hser : ∀ w : ℂ, 2 < w.re → ModularForm.L (two_pos : (0 : ℤ) < 2) f w =
      LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) w := fun w hw ↦
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.hecke_eq_dirichlet_of_two_lt
      (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f _ hc hw
  intro D s
  refine ⟨a, hlow, hne, ?_⟩
  rcases Nat.lt_or_ge a 2 with h | h
  · exact h2 E _ hdiff hser a (by omega) ha
  · exact h3 E _ hdiff hser a h ha

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1
