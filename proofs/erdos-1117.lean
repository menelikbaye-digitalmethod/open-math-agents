import OMAStatements.S_erdos_1117
import Mathlib

/-!
# Erdős Problem 1117, second question: the count of maximum-modulus points does not tend to infinity

For an entire function `f` that is not a monomial, let `ν(r)` be the number of points of `|z| = r` where `|f|` is
maximal on that circle. The statement `OMA.S_erdos_1117.main` says that `ν(r) → ∞` is possible. It is not: for every
such `f` there is one finite `B` with `ν(r) ≤ B` at arbitrarily large radii. So this file proves `¬ main`, which the
statement file records as the answer "no" to the second question of the problem.

Mathematics: Y. Li, *A cofinal bound for maximum-modulus points of entire functions*, preprint, 11 October 2026
(github.com/liyunpeng1991/liyunpeng1991.github.io, papers/maximum-modulus-points-v2.pdf).

Lean proof: this is a port of the public formalization by Yao Xu (@cadamcat),
github.com/cadamcat/max-modulus-points-lean4, release v1.1.0 (commit 661c39563de20e92f3edde7fef840518608304dc),
registered as PALOMAR-2026-11-06-000007, used under the Apache License 2.0. Only the modules of its negative (liminf)
half are included, in dependency order. Changes made for this file: the module-system headers were removed, the
modules were concatenated into sections, a few proofs were adjusted to Lean v4.33.1 and the Mathlib of the pinned
formal-conjectures commit, and the last section, which connects the result to the statement of this site, is new.
No new mathematics is claimed. Ported by @DavidZag with Claude.
-/


-- ===== source module MaxModulusPoints.Challenge =====

section

/-!
# Maximum-modulus points of entire functions

The two questions of Erdős concern the count of exact maximum-modulus points
of one fixed non-monomial entire function as the circle radius tends to infinity.
-/


namespace MaxModulusPoints

/-- An entire function is complex differentiable at every point. -/
def Entire (f : ℂ → ℂ) : Prop := Differentiable ℂ f

/-- Monomials include all constants, including the zero function. -/
def IsMonomial (f : ℂ → ℂ) : Prop :=
  ∃ (c : ℂ) (n : ℕ), f = fun z => c * z ^ n

/-- The supremum of the moduli on the circle of radius `r`.
For a continuous function and `r ≥ 0`, this is the attained maximum. -/
noncomputable def maximumModulus (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup ((fun z => ‖f z‖) '' {z : ℂ | ‖z‖ = r})

/-- The exact maximum points, defined directly by comparison of function values. -/
def maximumPoints (f : ℂ → ℂ) (r : ℝ) : Set ℂ :=
  {z | ‖z‖ = r ∧ ∀ w : ℂ, ‖w‖ = r → ‖f w‖ ≤ ‖f z‖}

/-- The number of exact maximum points, with value `⊤` for an infinite set. -/
noncomputable def ν (f : ℂ → ℂ) (r : ℝ) : ℕ∞ :=
  (maximumPoints f r).encard

/-- Arbitrarily large counts occur at arbitrarily large positive radii. -/
def UnboundedCounts (f : ℂ → ℂ) : Prop :=
  ∀ (N : ℕ) (R : ℝ), ∃ r : ℝ, 0 < r ∧ R < r ∧ (N : ℕ∞) ≤ ν f r

/-- One finite bound holds along a cofinal set of positive radii. -/
def CofinallyBoundedCounts (f : ℂ → ℂ) : Prop :=
  ∃ B : ℕ, ∀ R : ℝ, ∃ r : ℝ, 0 < r ∧ R < r ∧ ν f r ≤ (B : ℕ∞)

/-- The affirmative limsup answer and the negative liminf answer, respectively. -/
def Statement : Prop :=
  (∃ f : ℂ → ℂ, Entire f ∧ ¬ IsMonomial f ∧ UnboundedCounts f) ∧
  (∀ f : ℂ → ℂ, Entire f → ¬ IsMonomial f → CofinallyBoundedCounts f)

end MaxModulusPoints


end

-- ===== source module MaxModulusPoints.Blueprint.Data =====

section

/-!
# Data for the maximum-modulus construction

Block n represents the block numbered n + 1 in Pardo-Simón–Sixsmith, §4.
Every reciprocal below is real division with a strictly positive denominator.
-/


noncomputable section

namespace MaxModulusPoints.Blueprint

open Set Filter
open scoped Topology

/-- The fixed target of the logarithmic conformal models, equation (2.1). -/
def target : Set ℂ := {z | -14 * max 0 (Real.log |z.im|) < z.re}

/-- The horizontal strip of height one, equation (2.7). -/
def strip : Set ℂ := {z | |z.im| < 1 / 2}

/-- A holomorphic isomorphism, with its inverse specified on the target. -/
structure ConformalEquivalence (U W : Set ℂ) where
  toFun : ℂ → ℂ
  invFun : ℂ → ℂ
  holomorphic : DifferentiableOn ℂ toFun U
  inverse_holomorphic : DifferentiableOn ℂ invFun W
  mapsTo : MapsTo toFun U W
  inverse_mapsTo : MapsTo invFun W U
  left_inv : ∀ z ∈ U, invFun (toFun z) = z
  right_inv : ∀ z ∈ W, toFun (invFun z) = z

/-- The symmetric normalized logarithmic model used in §4. -/
structure LogModel (V : Set ℂ) extends ConformalEquivalence V target where
  open_domain : IsOpen V
  base_mem : (-1 : ℂ) ∈ V
  base_value : toFun (-1) = 1
  positive_derivative : 0 < (deriv toFun (-1)).re
  real_derivative : (deriv toFun (-1)).im = 0
  exp_injective : InjOn Complex.exp V
  symmetric_domain : ∀ z ∈ V, star z ∈ V
  symmetric_map : ∀ z ∈ V, toFun (star z) = star (toFun z)
  escape : ∀ z : ℕ → ℂ, (∀ n, z n ∈ target) →
    Tendsto (fun n => ‖z n‖) atTop atTop →
    Tendsto (fun n => (invFun (z n)).re) atTop atTop

/-- A gate in block n is indexed by a member of Fin (n + 1). -/
abbrev GateIndex := Σ n : ℕ, Fin (n + 1)

/-- Gate parameters have the product topology on closed real intervals. -/
abbrev ParameterBox (a b : GateIndex → ℝ) := ∀ i, Icc (a i) (b i)

def gateUpper (i : GateIndex) : ℝ := 1 / ((i.1 : ℝ) + 1)

structure BlockParameters where
  gap : ℕ → ℝ
  tunnelHeight : ℕ → ℝ
  gap_ge_one : ∀ n, 1 ≤ gap n
  tunnel_pos : ∀ n, 0 < tunnelHeight n
  tunnel_le_quarter : ∀ n, tunnelHeight n ≤ 1 / 4

def blockPosition (p : BlockParameters) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), p.gap k) + n

def slicePosition (p : BlockParameters) (n : ℕ) : ℝ := blockPosition p n + 1 / 4

def chamberBase : ℝ := Real.pi / 2 - 1

def passage (p : BlockParameters) (n : ℕ) : Set ℂ :=
  {z | blockPosition p n ≤ z.re ∧ z.re ≤ blockPosition p n + 1 / 2 ∧
    |z.im| ≤ chamberBase}

def tunnel (p : BlockParameters) (n : ℕ) : Set ℂ :=
  {z | blockPosition p n + 1 / 2 ≤ z.re ∧ z.re ≤ blockPosition p n + 1 ∧
    |z.im| ≤ p.tunnelHeight n / 2}

def sideSign (j : Bool) : ℝ := if j then 1 else -1

def chamber (p : BlockParameters) (i : GateIndex) (j : Bool) : Set ℂ :=
  {z | blockPosition p i.1 ≤ z.re ∧ z.re ≤ blockPosition p i.1 + 1 ∧
    chamberBase + (i.2.val : ℝ) / ((i.1 : ℝ) + 1) ≤ sideSign j * z.im ∧
    sideSign j * z.im ≤ chamberBase + ((i.2.val : ℝ) + 1) / ((i.1 : ℝ) + 1)}

def gate (p : BlockParameters) (δ : GateIndex → ℝ) (i : GateIndex)
    (j : Bool) : Set ℂ :=
  {z | z.re = blockPosition p i.1 + 1 ∧
    |z.im - sideSign j * (chamberBase + (2 * (i.2.val : ℝ) + 1) /
      (2 * ((i.1 : ℝ) + 1)))| < δ i / 2}

def walls (p : BlockParameters) : Set ℂ :=
  ⋃ n, frontier (passage p n) ∪ frontier (tunnel p n) ∪
    ⋃ m : Fin (n + 1), ⋃ j : Bool, frontier (chamber p ⟨n, m⟩ j)

def openings (p : BlockParameters) (n : ℕ) : Set ℂ :=
  {z | (z.re = blockPosition p n ∧ |z.im| < chamberBase) ∨
    (z.re = blockPosition p n + 1 / 2 ∧ |z.im| < p.tunnelHeight n / 2) ∨
    (z.re = blockPosition p n + 1 ∧ |z.im| < p.tunnelHeight n / 2)}

/-- Remove the walls, retaining exactly the three passage openings and the gates. -/
def tract (p : BlockParameters) (δ : GateIndex → ℝ) : Set ℂ :=
  ({z : ℂ | -2 < z.re ∧ |z.im| < Real.pi / 2} \ walls p) ∪
    (⋃ n, openings p n) ∪ (⋃ i, ⋃ j : Bool, gate p δ i j)

def passageSlice (p : BlockParameters) (n : ℕ) : Set ℂ :=
  {z | z.re = slicePosition p n ∧ |z.im| < chamberBase}

def cleanSlice (p : BlockParameters) (n : ℕ) : Set ℂ :=
  {z | z.re = blockPosition p n + 3 / 2 ∧ |z.im| < Real.pi / 2}

/-- Maximum over a fixed compact segment in logarithmic coordinates. -/
def sliceMaximum (σ : Set ℂ) (f : ℂ → ℂ) : ℝ :=
  sSup ((fun z => ‖f (Complex.exp z)‖) '' σ)

/-- The passage and the two symmetric chambers for each gate. -/
abbrev SliceIndex (n : ℕ) := Option (Fin (n + 1) × Bool)

/-- The output of the analytic chamber and gate estimates, before shooting. -/
structure ShootingFamily where
  lower : GateIndex → ℝ
  upper : GateIndex → ℝ
  lower_lt_upper : ∀ i, lower i < upper i
  F : ParameterBox lower upper → ℂ → ℂ
  entire : ∀ δ, Entire (F δ)
  not_monomial : ∀ δ, ¬ IsMonomial (F δ)
  locally_uniform : ∀ δ, TendstoLocallyUniformly F (F δ) (𝓝 δ)
  x : ℕ → ℝ
  x_escape : Tendsto x atTop atTop
  segment : ∀ n, SliceIndex n → Set ℂ
  compact_segment : ∀ n i, IsCompact (segment n i)
  nonempty_segment : ∀ n i, (segment n i).Nonempty
  vertical_segment : ∀ n i z, z ∈ segment n i → z.re = x n
  disjoint_images : ∀ n i j, i ≠ j →
    Disjoint (Complex.exp '' segment n i) (Complex.exp '' segment n j)
  reflected_maxima : ∀ δ n m,
    sliceMaximum (segment n (some (m, false))) (F δ) =
      sliceMaximum (segment n (some (m, true))) (F δ)
  floor : ℝ
  ceiling : ℝ
  ceiling_lt_floor : ceiling < floor
  passage_lower : ∀ δ n, floor ≤ sliceMaximum (segment n none) (F δ)
  outside_upper : ∀ δ n z, ‖z‖ = Real.exp (x n) →
    z ∉ ⋃ i, Complex.exp '' segment n i → ‖F δ z‖ ≤ ceiling
  open_gate : ∀ i δ, (δ i : ℝ) = upper i →
    0 < sliceMaximum (segment i.1 (some (i.2, true))) (F δ) -
      sliceMaximum (segment i.1 none) (F δ)
  closed_gate : ∀ i δ, (δ i : ℝ) = lower i →
    sliceMaximum (segment i.1 (some (i.2, true))) (F δ) -
      sliceMaximum (segment i.1 none) (F δ) < 0

/-- Removing the zero at the origin leaves a nonvanishing value at zero
and a nonconstant entire factor. -/
structure NormalizedFunction (f : ℂ → ℂ) where
  multiplicity : ℕ
  g : ℂ → ℂ
  entire : Entire g
  at_zero : g 0 ≠ 0
  nonconstant : ¬ ∃ c : ℂ, ∀ z, g z = c
  factorization : ∀ z, f z = z ^ multiplicity * g z

def reflected (g : ℂ → ℂ) (z : ℂ) : ℂ := star (g (star z))

/-- The actual spherical value of the logarithmic derivative, with genuine
poles at zeros of the normalized entire factor. -/
def logarithmicValue (m : ℕ) (g : ℂ → ℂ) (z : ℂ) : OnePoint ℂ :=
  if g z = 0 then OnePoint.infty else
    ((m : ℂ) + z * deriv g z / g z : ℂ)

/-- Fibers count distinct physical ordered pairs, rather than branch indices. -/
def physicalFiber {f : ℂ → ℂ} (d : NormalizedFunction f)
    (s : ℂ) (q : OnePoint ℂ) : Set (ℂ × ℂ) :=
  {v | v.1 * v.2 = s ∧ logarithmicValue d.multiplicity d.g v.1 = q ∧
    logarithmicValue d.multiplicity (reflected d.g) v.2 = q}

/-- Small-coordinate pairs have a single bound, uniform in product and value. -/
def SmallCoordinateBound {f : ℂ → ℂ} (d : NormalizedFunction f) (L : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (s : ℂ) (q : OnePoint ℂ), s ≠ 0 →
    ({v ∈ physicalFiber d s q | ‖v.1‖ < ε ∨ ‖v.2‖ < ε} : Set (ℂ × ℂ)).encard ≤
      (L : ℕ∞)

/-- A regular finite-valued target has its whole local actual image equal to
one holomorphic graph over the value coordinate. -/
def RegularTarget {f : ℂ → ℂ} (d : NormalizedFunction f) (s q : ℂ) : Prop :=
  ∃ (U W : Set ℂ) (ψ : ℂ → ℂ), IsOpen U ∧ IsOpen W ∧ s ∈ U ∧ q ∈ W ∧
    (∀ v ∈ U, v ≠ 0) ∧ (∀ v ∈ W, v ≠ (d.multiplicity : ℂ)) ∧
    DifferentiableOn ℂ ψ W ∧ MapsTo ψ W U ∧
    ∀ s' ∈ U, ∀ q' ∈ W, (physicalFiber d s' (q' : OnePoint ℂ)).Nonempty ↔ s' = ψ q'

def RegularFiberBound {f : ℂ → ℂ} (d : NormalizedFunction f) (L : ℕ) : Prop :=
  ∀ (s q : ℂ), s ≠ 0 → q ≠ (d.multiplicity : ℂ) → RegularTarget d s q →
    (physicalFiber d s (q : OnePoint ℂ)).encard ≤ (L : ℕ∞)

def highRegularTargets {f : ℂ → ℂ} (d : NormalizedFunction f)
    (L : ℕ) : Set (ℂ × OnePoint ℂ) :=
  {v | v.1 ≠ 0 ∧ ∃ q : ℂ, v.2 = (q : OnePoint ℂ) ∧
    q ≠ (d.multiplicity : ℂ) ∧ RegularTarget d v.1 q ∧
    (L : ℕ∞) < (physicalFiber d v.1 v.2).encard}

/-- Nonconstant reflected products rule out vertical product branches. -/
def NonconstantProducts {f : ℂ → ℂ} (d : NormalizedFunction f) : Prop :=
  ∀ s : ℂ, s ≠ 0 → ¬ ∃ c : ℂ, ∀ z : ℂ, z ≠ 0 →
    d.g z * reflected d.g (s / z) = c

/-- Outside countably many radii, every occupied real target above the
omitted value is regular. -/
def ExceptionalRadii {f : ℂ → ℂ} (d : NormalizedFunction f) (Q : Set ℝ) : Prop :=
  Q.Countable ∧ ∀ r : ℝ, 0 < r → r ∉ Q → ∀ q : ℝ,
    (d.multiplicity : ℝ) < q →
    (physicalFiber d ((r : ℂ) ^ 2) ((q : ℂ) : OnePoint ℂ)).Nonempty →
    RegularTarget d ((r : ℂ) ^ 2) (q : ℂ)

/-- A good radius in every positive interval has one real logarithmic value
at all its exact maximum points. -/
def GoodRadii {f : ℂ → ℂ} (d : NormalizedFunction f) (Q : Set ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∃ (r q : ℝ), a < r ∧ r < b ∧ r ∉ Q ∧
    (d.multiplicity : ℝ) < q ∧
    MapsTo (fun z : ℂ => (z, star z)) (maximumPoints f r)
      (physicalFiber d ((r : ℂ) ^ 2) ((q : ℂ) : OnePoint ℂ))

end MaxModulusPoints.Blueprint

end

end

-- ===== source module MaxModulusPoints.Liminf.Basic =====

section

/-!
# `MaxModulusPoints.Liminf.Basic`
-/


open scoped Filter Topology
open scoped ComplexConjugate

/-! Basic facts about exact maximum-modulus points on circles. -/

namespace MaxModulusPoints.Liminf

/-- The exact maximum points on a circle. -/
def maxPoints (f : ℂ → ℂ) (r : ℝ) : Set ℂ :=
  {z | ‖z‖ = r ∧ ∀ w, ‖w‖ = r → ‖f w‖ ≤ ‖f z‖}

/-- Monomials include every constant function. -/
def IsMonomial (f : ℂ → ℂ) : Prop :=
  ∃ c : ℂ, ∃ n : ℕ, f = fun z => c * z ^ n

/-- A continuous function attains its maximum modulus on every circle of positive radius. -/
theorem exists_maximum_on_circle (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 < r) : ∃ z, z ∈ maxPoints f r := by
  let s : Set ℂ := Metric.sphere 0 r
  have hne : s.Nonempty := by
    refine ⟨(r : ℂ), ?_⟩
    simp [s, hr.le]
  obtain ⟨z, hz, hmax⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn hne
    (continuous_norm.comp hf.continuous).continuousOn
  refine ⟨z, ?_⟩
  refine ⟨?_, ?_⟩
  · simpa [s] using hz
  · intro w hw
    apply hmax
    simpa [s] using hw

/-- A nonzero entire function factors as a power at the origin times an entire function
nonvanishing there. -/
theorem exists_factorization_at_origin (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hfnz : ∃ z, f z ≠ 0) :
    ∃ m : ℕ, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 ≠ 0 ∧
      ∀ z, f z = z ^ m * g z := by
  have hfA : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hf0A : AnalyticAt ℂ f 0 := hfA 0 (Set.mem_univ 0)
  have hnot : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
    intro h
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 :=
      (h.filter_mono nhdsWithin_le_nhds).frequently
    have hzero := hfA.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ (0 : ℂ)) hfreq
    obtain ⟨z, hz⟩ := hfnz
    exact hz (hzero (Set.mem_univ z))
  have hfinite : analyticOrderAt f 0 ≠ ⊤ := by
    intro h
    exact hnot (analyticOrderAt_eq_top.mp h)
  let m : ℕ := analyticOrderNatAt f 0
  have horder : analyticOrderAt f 0 = m := by
    simpa [m] using (Nat.cast_analyticOrderNatAt hfinite).symm
  obtain ⟨u, hu, hu0, hfactor⟩ :=
    hf0A.analyticOrderAt_eq_natCast.mp horder
  have hfactor' : f =ᶠ[𝓝 (0 : ℂ)] fun z => z ^ m * u z := by
    filter_upwards [hfactor] with z hz
    simpa [smul_eq_mul] using hz
  let g : ℂ → ℂ := fun z => if z = 0 then u 0 else f z / z ^ m
  have hgu : g =ᶠ[𝓝 (0 : ℂ)] u := by
    filter_upwards [hfactor'] with z hz
    by_cases hz0 : z = 0
    · subst z
      simp [g]
    · have hz' : f z = z ^ m * u z := hz
      simp [g, hz0, hz', pow_ne_zero m hz0]
  have hgd : Differentiable ℂ g := by
    intro z
    by_cases hz : z = 0
    · subst z
      exact hu.differentiableAt.congr_of_eventuallyEq hgu
    · have hpow : DifferentiableAt ℂ (fun w : ℂ => w ^ m) z := by fun_prop
      have hd : DifferentiableAt ℂ (fun w : ℂ => f w / w ^ m) z :=
        hf.differentiableAt.div hpow (pow_ne_zero m hz)
      apply hd.congr_of_eventuallyEq
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [g, hw]
  refine ⟨m, g, hgd, ?_, ?_⟩
  · simpa [g] using hu0
  · intro z
    by_cases hz : z = 0
    · subst z
      simpa [g] using hfactor'.self_of_nhds
    · simp only [g, if_neg hz]
      field_simp [pow_ne_zero m hz]

/-- If an entire function has constant modulus on a positive circle, it is a monomial. -/
theorem constant_modulus_on_circle_is_monomial (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 < r)
    (hmod : ∀ z, ‖z‖ = r → ‖f z‖ = ‖f (r : ℂ)‖) :
    IsMonomial f := by
  by_cases hfnz : ∃ z, f z ≠ 0
  · obtain ⟨m, g, hg, hg0, hfg⟩ := exists_factorization_at_origin f hf hfnz
    have hrComplex : ‖(r : ℂ)‖ = r := by
      simp [Real.norm_eq_abs, abs_of_pos hr]
    have hrank : 1 < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]
      norm_num
    have hSpherePre : IsPreconnected (Metric.sphere (0 : ℂ) r) :=
      isPreconnected_sphere hrank 0 r
    have hSphereNontrivial : (Metric.sphere (0 : ℂ) r).Nontrivial := by
      have hne : (r : ℂ) ≠ -(r : ℂ) := by
        intro h
        have h' : r = -r := by exact_mod_cast h
        linarith
      refine ⟨(r : ℂ), ?_, -(r : ℂ), ?_, hne⟩ <;>
        simp [Metric.mem_sphere, dist_eq_norm, hrComplex] <;> positivity
    have hSphereInf : (Metric.sphere (0 : ℂ) r).Infinite :=
      hSpherePre.infinite_of_nontrivial hSphereNontrivial
    obtain ⟨z₀, hz₀, hacc⟩ := hSphereInf.exists_accPt_of_subset_isCompact
      (isCompact_sphere (0 : ℂ) r) subset_rfl
    have hz₀norm : ‖z₀‖ = r := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hz₀
    have hz₀ne : z₀ ≠ 0 := by
      intro hz
      subst z₀
      have hr0 : r = 0 := by simpa using hz₀norm.symm
      linarith
    have hfA : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
    have hanchor : f (r : ℂ) ≠ 0 := by
      intro hzero
      have hfreq : ∃ᶠ z in 𝓝[≠] z₀, f z = 0 := by
        apply (accPt_iff_frequently_nhdsNE.mp hacc).mono
        intro z hz
        have hznorm : ‖z‖ = r := by
          simpa [Metric.mem_sphere, dist_eq_norm] using hz
        have hnorm : ‖f z‖ = 0 := by simpa [hzero] using hmod z hznorm
        exact norm_eq_zero.mp hnorm
      have hallzero := hfA.eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (Set.mem_univ z₀) hfreq
      obtain ⟨w, hw⟩ := hfnz
      exact hw (hallzero (Set.mem_univ w))
    have hgr : g (r : ℂ) ≠ 0 := by
      intro hzero
      apply hanchor
      rw [hfg]
      simp [hzero]
    let C : ℝ := ‖g (r : ℂ)‖
    have hCpos : 0 < C := by
      exact norm_pos_iff.mpr hgr
    have hrpowpos : 0 < r ^ m := pow_pos hr m
    have hrpowne : r ^ m ≠ 0 := hrpowpos.ne'
    have hnormfactor (z : ℂ) (hz : ‖z‖ = r) : ‖f z‖ = r ^ m * ‖g z‖ := by
      calc
        ‖f z‖ = ‖z ^ m * g z‖ := by rw [hfg z]
        _ = ‖z ^ m‖ * ‖g z‖ := norm_mul _ _
        _ = ‖z‖ ^ m * ‖g z‖ := by rw [norm_pow]
        _ = r ^ m * ‖g z‖ := by rw [hz]
    have hgnorm (z : ℂ) (hz : ‖z‖ = r) : ‖g z‖ = C := by
      have hzval := hnormfactor z hz
      have hrval := hnormfactor (r : ℂ) hrComplex
      have heq : r ^ m * ‖g z‖ = r ^ m * C :=
        hzval.symm.trans ((hmod z hz).trans hrval)
      exact mul_left_cancel₀ hrpowne heq
    let q : ℂ → ℂ := fun z => g z * conj (g (conj (((r : ℂ) ^ 2) / z)))
    have hsharp : Differentiable ℂ (fun z : ℂ => conj (g (conj z))) := by
      intro z
      have hz : DifferentiableAt ℂ g (conj z) := hg (conj z)
      simpa [Function.comp_def] using hz.conj_conj
    have hdiv : DifferentiableOn ℂ (fun z : ℂ => (r : ℂ) ^ 2 / z)
        ({(0 : ℂ)}ᶜ) := by
      intro z hz
      have hz0 : z ≠ 0 := by simpa using hz
      have hnum : DifferentiableAt ℂ (fun _ : ℂ => (r : ℂ) ^ 2) z := by fun_prop
      have hden : DifferentiableAt ℂ (fun w : ℂ => w) z := differentiableAt_id
      exact (hnum.div hden hz0).differentiableWithinAt
    have hqDiff : DifferentiableOn ℂ q ({(0 : ℂ)}ᶜ) := by
      dsimp [q]
      exact hg.differentiableOn.mul
        (hsharp.differentiableOn.comp hdiv (Set.mapsTo_univ _ _))
    have hqAnalytic : AnalyticOnNhd ℂ q ({(0 : ℂ)}ᶜ) :=
      hqDiff.analyticOnNhd isOpen_compl_singleton
    have hcomplPre : IsPreconnected ({(0 : ℂ)}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank hrank (0 : ℂ)).isPreconnected
    let c : ℂ := (C ^ 2 : ℂ)
    have hqcircle (z : ℂ) (hz : ‖z‖ = r) : q z = c := by
      have hzne : z ≠ 0 := by
        intro h
        subst z
        simp at hz
        linarith
      have hmul : z * conj z = (r : ℂ) ^ 2 := by
        rw [Complex.mul_conj', hz]
      have hinv : (r : ℂ) ^ 2 / z = conj z := by
        rw [← hmul]
        field_simp [hzne]
      dsimp [q, c]
      rw [hinv]
      simp only [Complex.conj_conj]
      rw [Complex.mul_conj', hgnorm z hz]
    have hcne : c ≠ 0 := by
      dsimp [c]
      exact_mod_cast (pow_ne_zero 2 hCpos.ne')
    have hfreq : ∃ᶠ z in 𝓝[≠] z₀, q z = c := by
      apply (accPt_iff_frequently_nhdsNE.mp hacc).mono
      intro z hz
      have hznorm : ‖z‖ = r := by
        simpa [Metric.mem_sphere, dist_eq_norm] using hz
      exact hqcircle z hznorm
    have hqeq := hqAnalytic.eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_const hcomplPre (by simpa using hz₀ne) hfreq
    have hgNonzero : ∀ z, g z ≠ 0 := by
      intro z
      by_cases hz : z = 0
      · simpa [hz] using hg0
      · have hqz := hqeq (by simpa using hz)
        dsimp [q] at hqz
        intro hzero
        rw [hzero, zero_mul] at hqz
        exact hcne hqz.symm
    have hfront (z : ℂ) (hz : z ∈ frontier (Metric.ball 0 r)) : ‖g z‖ ≤ C := by
      rw [frontier_ball 0 hr.ne'] at hz
      have hz' : ‖z‖ = r := by
        simpa [Metric.mem_sphere, dist_eq_norm] using hz
      exact (hgnorm z hz').le
    have hupper (z : ℂ) (hz : z ∈ Metric.ball 0 r) : ‖g z‖ ≤ C :=
      Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
        hg.diffContOnCl hfront (subset_closure hz)
    have hinvDiff : Differentiable ℂ (fun z : ℂ => (g z)⁻¹) := hg.inv hgNonzero
    have hinvFront (z : ℂ) (hz : z ∈ frontier (Metric.ball 0 r)) :
        ‖(g z)⁻¹‖ ≤ C⁻¹ := by
      rw [frontier_ball 0 hr.ne'] at hz
      have hz' : ‖z‖ = r := by
        simpa [Metric.mem_sphere, dist_eq_norm] using hz
      rw [norm_inv, hgnorm z hz']
    have hinvUpper (z : ℂ) (hz : z ∈ Metric.ball 0 r) : ‖(g z)⁻¹‖ ≤ C⁻¹ :=
      Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
        hinvDiff.diffContOnCl hinvFront (subset_closure hz)
    have hcenterUpper : ‖g 0‖ ≤ C := hupper 0 (by simpa [Metric.mem_ball] using hr)
    have hcenterInv : ‖(g 0)⁻¹‖ ≤ C⁻¹ := hinvUpper 0 (by simpa [Metric.mem_ball] using hr)
    have hcenterPos : 0 < ‖g 0‖ := norm_pos_iff.mpr (hgNonzero 0)
    have hcenterLower : C ≤ ‖g 0‖ := by
      rw [norm_inv] at hcenterInv
      exact (inv_le_inv₀ hcenterPos hCpos).mp hcenterInv
    have hcenter : ‖g 0‖ = C := le_antisymm hcenterUpper hcenterLower
    have hmax : IsMaxOn (norm ∘ g) (Metric.ball 0 r) 0 := by
      intro z hz
      change ‖g z‖ ≤ ‖g 0‖
      exact (hupper z hz).trans_eq hcenter.symm
    have hgBall : ∀ z ∈ Metric.ball 0 r, g z = g 0 :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 r).isPreconnected
        Metric.isOpen_ball hg.differentiableOn (by simpa [Metric.mem_ball] using hr) hmax
    have hgA : AnalyticOnNhd ℂ g Set.univ := hg.differentiableOn.analyticOnNhd isOpen_univ
    have hballN : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball 0 r :=
      Metric.ball_mem_nhds (0 : ℂ) hr
    have hball : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball 0 r :=
      hballN.filter_mono nhdsWithin_le_nhds
    have hfreqG : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = g 0 :=
      hball.frequently.mono fun z hz => hgBall z hz
    have hallG := hgA.eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_const isPreconnected_univ (Set.mem_univ (0 : ℂ)) hfreqG
    refine ⟨g 0, m, ?_⟩
    funext z
    rw [hfg z, hallG (Set.mem_univ z)]
    ring
  · have hfzero (z : ℂ) : f z = 0 := by
      by_contra hz
      exact hfnz ⟨z, hz⟩
    refine ⟨0, 0, ?_⟩
    funext w
    simp [hfzero w]

/-- A non-monomial entire function has only finitely many maximum points on each
positive circle. -/
theorem maxPoints_finite (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hnm : ¬ IsMonomial f) {r : ℝ} (hr : 0 < r) : (maxPoints f r).Finite := by
  by_contra hnotfinite
  have hinf : (maxPoints f r).Infinite := hnotfinite
  have hsubset : maxPoints f r ⊆ Metric.sphere (0 : ℂ) r := by
    intro z hz
    simpa [Metric.mem_sphere, dist_eq_norm] using hz.1
  obtain ⟨z₀, hz₀, hacc⟩ := hinf.exists_accPt_of_subset_isCompact
    (isCompact_sphere (0 : ℂ) r) hsubset
  have hz₀norm : ‖z₀‖ = r := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hz₀
  have hz₀ne : z₀ ≠ 0 := by
    intro hz
    subst z₀
    have hr0 : r = 0 := by simpa using hz₀norm.symm
    linarith
  obtain ⟨zM, hzM⟩ := exists_maximum_on_circle f hf hr
  have hmaxvalue (z : ℂ) (hz : z ∈ maxPoints f r) :
      ‖f z‖ = ‖f zM‖ := by
    apply le_antisymm
    · exact hzM.2 z hz.1
    · exact hz.2 zM hzM.1
  let q : ℂ → ℂ := fun z => f z * conj (f (conj (((r : ℂ) ^ 2) / z)))
  have hsharp : Differentiable ℂ (fun z : ℂ => conj (f (conj z))) := by
    intro z
    have hz : DifferentiableAt ℂ f (conj z) := hf (conj z)
    simpa [Function.comp_def] using hz.conj_conj
  have hdiv : DifferentiableOn ℂ (fun z : ℂ => (r : ℂ) ^ 2 / z)
      ({(0 : ℂ)}ᶜ) := by
    intro z hz
    have hz0 : z ≠ 0 := by simpa using hz
    have hnum : DifferentiableAt ℂ (fun _ : ℂ => (r : ℂ) ^ 2) z := by fun_prop
    have hden : DifferentiableAt ℂ (fun w : ℂ => w) z := differentiableAt_id
    exact (hnum.div hden hz0).differentiableWithinAt
  have hqDiff : DifferentiableOn ℂ q ({(0 : ℂ)}ᶜ) := by
    dsimp [q]
    exact hf.differentiableOn.mul
      (hsharp.differentiableOn.comp hdiv (Set.mapsTo_univ _ _))
  have hqAnalytic : AnalyticOnNhd ℂ q ({(0 : ℂ)}ᶜ) :=
    hqDiff.analyticOnNhd isOpen_compl_singleton
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hcomplPre : IsPreconnected ({(0 : ℂ)}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank hrank (0 : ℂ)).isPreconnected
  let C : ℝ := ‖f zM‖
  let c : ℂ := (C ^ 2 : ℂ)
  have hqcircle (z : ℂ) (hz : ‖z‖ = r) :
      q z = ((‖f z‖ ^ 2 : ℝ) : ℂ) := by
    have hzne : z ≠ 0 := by
      intro h
      subst z
      simp at hz
      linarith
    have hmul : z * conj z = (r : ℂ) ^ 2 := by
      rw [Complex.mul_conj', hz]
    have hinv : (r : ℂ) ^ 2 / z = conj z := by
      rw [← hmul]
      field_simp [hzne]
    dsimp [q]
    rw [hinv]
    simp only [Complex.conj_conj]
    rw [Complex.mul_conj']
    simp [Complex.normSq_eq_norm_sq]
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, q z = c := by
    apply (accPt_iff_frequently_nhdsNE.mp hacc).mono
    intro z hz
    have hzmax : z ∈ maxPoints f r := hz
    have hznorm : ‖z‖ = r := hzmax.1
    have hqz := hqcircle z hznorm
    have hvalue := hmaxvalue z hzmax
    calc
      q z = ((‖f z‖ ^ 2 : ℝ) : ℂ) := hqz
      _ = ((‖f zM‖ ^ 2 : ℝ) : ℂ) := by rw [hvalue]
      _ = c := by simp [c, C]
  have hqeq := hqAnalytic.eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_const hcomplPre (by simpa using hz₀ne) hfreq
  have hmod : ∀ z, ‖z‖ = r → ‖f z‖ = ‖f (r : ℂ)‖ := by
    intro z hz
    have hqz := hqcircle z hz
    have hz0 : z ≠ 0 := by
      intro h
      have hz0 : z = 0 := by simpa using h
      subst z
      simp at hz
      linarith
    have hqconst := hqeq (x := z) (by simpa using hz0)
    have hsquare : ‖f z‖ ^ 2 = ‖f zM‖ ^ 2 := by
      have hcast : ((‖f z‖ ^ 2 : ℝ) : ℂ) = ((‖f zM‖ ^ 2 : ℝ) : ℂ) := by
        calc
          ((‖f z‖ ^ 2 : ℝ) : ℂ) = q z := hqz.symm
          _ = c := hqconst
          _ = ((‖f zM‖ ^ 2 : ℝ) : ℂ) := by simp [c, C]
      exact_mod_cast hcast
    have hrComplex : ‖(r : ℂ)‖ = r := by
      simp [Real.norm_eq_abs, abs_of_pos hr]
    have hqr := hqcircle (r : ℂ) hrComplex
    have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hqcr := hqeq (x := (r : ℂ)) (by simpa using hrne)
    have hsquareR : ‖f (r : ℂ)‖ ^ 2 = ‖f zM‖ ^ 2 := by
      have hcast : ((‖f (r : ℂ)‖ ^ 2 : ℝ) : ℂ) = ((‖f zM‖ ^ 2 : ℝ) : ℂ) := by
        calc
          ((‖f (r : ℂ)‖ ^ 2 : ℝ) : ℂ) = q (r : ℂ) := hqr.symm
          _ = c := hqcr
          _ = ((‖f zM‖ ^ 2 : ℝ) : ℂ) := by simp [c, C]
      exact_mod_cast hcast
    nlinarith [norm_nonneg (f z), norm_nonneg (f (r : ℂ)), norm_nonneg (f zM)]
  exact hnm (constant_modulus_on_circle_is_monomial f hf hr hmod)

end MaxModulusPoints.Liminf


end

-- ===== source module MaxModulusPoints.Liminf.Products =====

section

/-!
# `MaxModulusPoints.Liminf.Products`
-/


open Filter Topology
open scoped ComplexConjugate

namespace MaxModulusPoints.Liminf

/-- Schwarz reflection of an entire function. -/
def reflected (g : ℂ → ℂ) (z : ℂ) : ℂ := conj (g (conj z))

/-- A reflected product of a nonconstant entire function cannot be constant on the
punctured plane. -/
theorem reflected_product_nonconstant (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hg0 : g 0 ≠ 0) (hgnc : ¬ ∃ c : ℂ, ∀ z, g z = c)
    (s : ℂ) :
    ¬ ∃ c : ℂ, ∀ z, z ≠ 0 → g z * reflected g (s / z) = c := by
  rintro ⟨c, hc⟩
  let u : ℂ → ℂ := fun z => conj (g (conj (s / z)))
  have hInv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 (0 : ℂ)) := by
    simpa [Metric.cobounded_eq_cocompact] using
      (Filter.tendsto_inv₀_cobounded (α := ℂ))
  have harg : Tendsto (fun z : ℂ => s / z) (cocompact ℂ) (𝓝 (0 : ℂ)) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := s)).mul hInv
  have hreflectDiff : Differentiable ℂ (fun z : ℂ => conj (g (conj z))) := by
    intro z
    have hz : DifferentiableAt ℂ g (conj z) := hg (conj z)
    simpa [Function.comp_def] using hz.conj_conj
  have hreflect : Tendsto u (cocompact ℂ) (𝓝 (star (g 0))) := by
    change Tendsto (fun z : ℂ => conj (g (conj (s / z))))
      (cocompact ℂ) (𝓝 (star (g 0)))
    simpa [Function.comp_def] using
      (hreflectDiff 0).continuousAt.tendsto.comp harg
  have hu0 : star (g 0) ≠ 0 := star_ne_zero.mpr hg0
  have hquot : Tendsto (fun z : ℂ => c / u z) (cocompact ℂ)
      (𝓝 (c / star (g 0))) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := c)).mul ((tendsto_inv₀ hu0).comp hreflect)
  have hu_ne : ∀ᶠ z in cocompact ℂ, u z ≠ 0 :=
    hreflect.eventually (isOpen_ne.mem_nhds hu0)
  have hz_ne : ∀ᶠ z in cocompact ℂ, z ≠ 0 := by
    apply mem_cocompact.mpr
    refine ⟨{(0 : ℂ)}, isCompact_singleton, ?_⟩
    intro z hz
    simpa using hz
  have hEq : g =ᶠ[cocompact ℂ] fun z => c / u z := by
    filter_upwards [hz_ne, hu_ne] with z hz hzu
    have hprod : g z * u z = c := by simpa [u, reflected] using hc z hz
    exact (eq_div_iff hzu).2 hprod
  have hglimit : Tendsto g (cocompact ℂ) (𝓝 (c / star (g 0))) :=
    Tendsto.congr' hEq.symm hquot
  have hgconst := hg.eq_const_of_tendsto_cocompact hglimit
  exact hgnc ⟨c / star (g 0), fun z => by simpa using congrFun hgconst z⟩

end MaxModulusPoints.Liminf


end

-- ===== source module MaxModulusPoints.Liminf.Radial =====

section

/-!
# `MaxModulusPoints.Liminf.Radial`
-/


open MeasureTheory Set

open scoped ComplexConjugate Topology NNReal

namespace MaxModulusPoints.Liminf

open MaxModulusPoints.Blueprint

private lemma hasDerivAt_normSq_comp {h : ℂ → ℂ} {h' : ℂ} {x : ℝ}
    (hh : HasDerivAt h h' (x : ℂ)) :
    HasDerivAt (fun u : ℝ => Complex.normSq (h u))
      (2 * (star (h x) * h').re) x := by
  have hre := hh.real_of_complex
  have him : HasDerivAt (fun u : ℝ => (h u).im) h'.im x := by
    let k : ℂ → ℂ := fun w => -Complex.I * h w
    have hk : HasDerivAt k (-Complex.I * h') x := by
      simpa [k] using hh.const_mul (-Complex.I)
    have hkr := hk.real_of_complex
    convert hkr using 1
    · funext u
      simp [k, Complex.mul_re]
    · simp [Complex.mul_re]
  have hsum := (hre.pow 2).add (him.pow 2)
  have hfun : (fun u : ℝ => Complex.normSq (h u)) =
      ((fun x : ℝ => (h x).re) ^ 2 + (fun u : ℝ => (h u).im) ^ 2) := by
    funext u
    simp [Complex.normSq_apply, pow_two]
  rw [hfun]
  refine hsum.congr_deriv ?_
  have h1 : (star (h x) * h').re = (h x).re * h'.re + (h x).im * h'.im := by
    simp [Complex.mul_re]
  rw [h1]
  norm_num
  ring

noncomputable def radialEnvelope {f : ℂ → ℂ} (d : NormalizedFunction f) (r : ℝ) : ℝ :=
  sSup ((fun z : ℂ => Complex.normSq (d.g z)) '' {z | ‖z‖ = r})

lemma radialEnvelope_spec {f : ℂ → ℂ} (d : NormalizedFunction f)
    {r : ℝ} (hr : 0 < r) :
    ∃ z : ℂ, ‖z‖ = r ∧ Complex.normSq (d.g z) = radialEnvelope d r ∧
      ∀ w : ℂ, ‖w‖ = r → Complex.normSq (d.g w) ≤ radialEnvelope d r := by
  let s : Set ℂ := Metric.sphere 0 r
  have hsphere : Metric.sphere (0 : ℂ) r = {z : ℂ | ‖z‖ = r} := by
    ext z
    simp [Metric.sphere, dist_eq_norm]
  have hne : s.Nonempty := by
    refine ⟨(r : ℂ), ?_⟩
    simp [s, hr.le]
  obtain ⟨z, hz, hsup⟩ := (isCompact_sphere (0 : ℂ) r).exists_sSup_image_eq hne
    (Complex.continuous_normSq.comp d.entire.continuous).continuousOn
  have hz' : ‖z‖ = r := by
    simpa [s, Metric.mem_sphere, dist_eq_norm] using hz
  have heq : radialEnvelope d r = Complex.normSq (d.g z) := by
    simpa [radialEnvelope, hsphere] using hsup
  refine ⟨z, hz', heq.symm, ?_⟩
  intro w hw
  have hwle : Complex.normSq (d.g w) ≤
      sSup ((fun z : ℂ => Complex.normSq (d.g z)) '' s) :=
    le_csSup ((isCompact_sphere (0 : ℂ) r).bddAbove_image
      (Complex.continuous_normSq.comp d.entire.continuous).continuousOn)
      ⟨w, by simpa [s, Metric.mem_sphere, dist_eq_norm] using hw, rfl⟩
  simpa [radialEnvelope, s, hsphere] using hwle

private lemma normSq_difference_le {A B M K δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAM : A ≤ M) (hBM : B ≤ M) (_hM : 0 ≤ M) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hAB : |A - B| ≤ K * δ) :
    A ^ 2 ≤ B ^ 2 + 2 * M * K * δ := by
  have hsum : A + B ≤ 2 * M := by linarith
  have hfactor : A ^ 2 - B ^ 2 = (A - B) * (A + B) := by ring
  have hprod : (A - B) * (A + B) ≤ 2 * M * K * δ := by
    calc
      (A - B) * (A + B) ≤ |A - B| * (A + B) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg hA hB)
      _ ≤ (K * δ) * (2 * M) :=
        mul_le_mul hAB hsum (add_nonneg hA hB) (mul_nonneg hK hδ)
      _ = 2 * M * K * δ := by ring
  nlinarith

lemma radialEnvelope_lipschitzOn {f : ℂ → ℂ} (d : NormalizedFunction f)
    {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) :
    ∃ K : ℝ≥0, LipschitzOnWith K (radialEnvelope d) (Icc a b) := by
  let disk : Set ℂ := Metric.closedBall 0 b
  have hdisk : IsCompact disk := isCompact_closedBall 0 b
  have hgcont : ContinuousOn (fun z : ℂ => ‖d.g z‖) disk :=
    continuous_norm.comp_continuousOn d.entire.continuous.continuousOn
  have hgbdd : BddAbove ((fun z : ℂ => ‖d.g z‖) '' disk) := hdisk.bddAbove_image hgcont
  obtain ⟨M₀, hM₀⟩ := hgbdd
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hM_bound : ∀ z ∈ disk, ‖d.g z‖ ≤ M := by
    intro z hz
    exact (hM₀ ⟨z, hz, rfl⟩).trans (le_max_left M₀ 0)
  have hderivcont : ContinuousOn (fun z : ℂ => ‖deriv d.g z‖) disk :=
    continuous_norm.comp_continuousOn d.entire.deriv.continuous.continuousOn
  have hderivbdd : BddAbove ((fun z : ℂ => ‖deriv d.g z‖) '' disk) :=
    hdisk.bddAbove_image hderivcont
  obtain ⟨D₀, hD₀⟩ := hderivbdd
  let D : ℝ := max D₀ 0
  have hD_nonneg : 0 ≤ D := le_max_right D₀ 0
  have hD_bound : ∀ z ∈ disk, ‖deriv d.g z‖ ≤ D := by
    intro z hz
    exact (hD₀ ⟨z, hz, rfl⟩).trans (le_max_left D₀ 0)
  let DN : ℝ≥0 := ⟨D, hD_nonneg⟩
  have hderivbound (z : ℂ) (hz : z ∈ disk) : ‖deriv d.g z‖₊ ≤ DN := by
    exact NNReal.coe_le_coe.mpr (hD_bound z hz)
  have hglip : LipschitzOnWith DN d.g disk :=
    (convex_closedBall 0 b).lipschitzOnWith_of_nnnorm_deriv_le
      (fun z _ => d.entire z) hderivbound
  let K : ℝ := 2 * M * D
  have hK : 0 ≤ K := by positivity
  refine ⟨Real.toNNReal K, ?_⟩
  apply LipschitzOnWith.of_le_add_mul' (s := Icc a b) K
  intro r hr u hu
  have hrpos : 0 < r := lt_of_lt_of_le ha hr.1
  have hupos : 0 < u := lt_of_lt_of_le ha hu.1
  obtain ⟨z, hz, hzval, hzmax⟩ := radialEnvelope_spec d hrpos
  let w : ℂ := ((u / r : ℝ) : ℂ) * z
  have hscale : ‖((u / r : ℝ) : ℂ)‖ = u / r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hupos hrpos)]
  have hw : ‖w‖ = u := by
    dsimp [w]
    rw [norm_mul, hscale, hz]
    exact (div_mul_cancel₀ u hrpos.ne')
  have hzDisk : z ∈ disk := by
    simp only [disk, Metric.mem_closedBall, dist_zero_right]
    rw [hz]
    exact hr.2
  have hwDisk : w ∈ disk := by
    simp only [disk, Metric.mem_closedBall, dist_zero_right]
    rw [hw]
    exact hu.2
  have hdist : ‖z - w‖ = |r - u| := by
    dsimp [w]
    have hsub : (1 : ℂ) - (u / r : ℝ) = ((1 - u / r : ℝ) : ℂ) := by push_cast; ring
    calc
      ‖z - ((u / r : ℝ) : ℂ) * z‖ = ‖(1 - (u / r : ℝ)) * z‖ := by congr 1 <;> ring
      _ = |1 - u / r| * r := by
        rw [norm_mul, hsub, Complex.norm_real, Real.norm_eq_abs, hz]
      _ = |r - u| := by
        rw [show 1 - u / r = (r - u) / r by field_simp]
        rw [abs_div, abs_of_pos hrpos]
        field_simp
  have hdistg : ‖d.g z - d.g w‖ ≤ D * |r - u| := by
    have h := hglip.dist_le_mul z hzDisk w hwDisk
    change dist (d.g z) (d.g w) ≤ D * dist z w at h
    simpa [dist_eq_norm, hdist] using h
  have hnormdiff : |‖d.g z‖ - ‖d.g w‖| ≤ D * |r - u| :=
    (abs_norm_sub_norm_le (d.g z) (d.g w)).trans hdistg
  have hsq := normSq_difference_le (norm_nonneg _) (norm_nonneg _)
      (hM_bound z hzDisk) (hM_bound w hwDisk) hM_nonneg hD_nonneg
      (abs_nonneg (r - u)) hnormdiff
  obtain ⟨zu, hzu, hzuval, hzumax⟩ := radialEnvelope_spec d hupos
  have hGwu : Complex.normSq (d.g w) ≤ radialEnvelope d u := hzumax w hw
  have hzr : radialEnvelope d r = ‖d.g z‖ ^ 2 := by
    rw [← hzval, Complex.normSq_eq_norm_sq]
  have hwu : ‖d.g w‖ ^ 2 ≤ radialEnvelope d u := by
    simpa [Complex.normSq_eq_norm_sq] using hGwu
  rw [hzr]
  calc
    ‖d.g z‖ ^ 2 ≤ ‖d.g w‖ ^ 2 + 2 * M * D * |r - u| := by
      exact hsq
    _ ≤ ‖d.g w‖ ^ 2 + K * dist r u := by
      simp [K, Real.dist_eq]
    _ ≤ radialEnvelope d u + K * dist r u := by
      exact add_le_add_left hwu (K * dist r u)

lemma radialEnvelope_strictMono {f : ℂ → ℂ} (d : NormalizedFunction f)
    {r u : ℝ} (hr : 0 < r) (hru : r < u) : radialEnvelope d r < radialEnvelope d u := by
  obtain ⟨z, hz, hzval, hzmax⟩ := radialEnvelope_spec d hr
  obtain ⟨zu, hzu, hzuval, hzumax⟩ := radialEnvelope_spec d (hr.trans hru)
  have hzball : z ∈ Metric.ball (0 : ℂ) u := by
    simpa [Metric.mem_ball, dist_zero_right, hz] using hru
  have hboundary : ∀ w ∈ frontier (Metric.ball (0 : ℂ) u), ‖d.g w‖ ≤ ‖d.g zu‖ := by
    intro w hw
    have hwsphere := Metric.frontier_ball_subset_sphere hw
    have hwNorm : ‖w‖ = u := by
      simpa [Metric.sphere, dist_eq_norm] using hwsphere
    have hsq := hzumax w hwNorm
    rw [Complex.normSq_eq_norm_sq] at hsq hzuval
    exact le_of_sq_le_sq (hsq.trans_eq hzuval.symm) (norm_nonneg (d.g zu))
  have hnormAll : ∀ w ∈ Metric.ball (0 : ℂ) u, ‖d.g w‖ ≤ ‖d.g zu‖ := by
    intro w hw
    have hwcl : w ∈ closure (Metric.ball (0 : ℂ) u) := subset_closure hw
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      (d.entire.differentiableOn.diffContOnCl_ball (subset_univ _)) hboundary hwcl
  have hzSq : radialEnvelope d r = ‖d.g z‖ ^ 2 := by
    rw [← hzval, Complex.normSq_eq_norm_sq]
  have hzuSq : radialEnvelope d u = ‖d.g zu‖ ^ 2 := by
    rw [← hzuval, Complex.normSq_eq_norm_sq]
  have hle : radialEnvelope d r ≤ radialEnvelope d u := by
    rw [hzSq, hzuSq]
    exact (sq_le_sq₀ (norm_nonneg (d.g z)) (norm_nonneg (d.g zu))).2 (hnormAll z hzball)
  by_contra hnot
  have heq : radialEnvelope d r = radialEnvelope d u := le_antisymm hle (le_of_not_gt hnot)
  have hnormEq : ‖d.g z‖ = ‖d.g zu‖ := by
    apply le_antisymm
    · exact (sq_le_sq₀ (norm_nonneg (d.g z)) (norm_nonneg (d.g zu))).1 (by rw [← hzSq, heq, hzuSq])
    · exact (sq_le_sq₀ (norm_nonneg (d.g zu)) (norm_nonneg (d.g z))).1 (by rw [← hzuSq, ← heq, hzSq])
  have hmaxBall : IsMaxOn (norm ∘ d.g) (Metric.ball (0 : ℂ) u) z := by
    intro w hw
    calc
      ‖d.g w‖ ≤ ‖d.g zu‖ := hnormAll w hw
      _ = ‖d.g z‖ := hnormEq.symm
  have hconstantOn : Set.EqOn d.g (Function.const ℂ (d.g z)) (Metric.ball (0 : ℂ) u) :=
    Complex.eq_const_of_exists_max (d.entire.differentiableOn.mono (subset_univ _)) hzball hmaxBall
  have hevent : ∀ᶠ x : ℂ in 𝓝 (0 : ℂ), d.g x - d.g z = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (hr.trans hru)] with x hx
    have hxball : x ∈ Metric.ball (0 : ℂ) u := by
      simpa [Metric.mem_ball, dist_zero_right] using hx
    simpa using congrArg (fun y : ℂ => y - d.g z) (hconstantOn hxball)
  have hfreq : ∃ᶠ x : ℂ in 𝓝[≠] (0 : ℂ), d.g x - d.g z = 0 :=
    (hevent.filter_mono nhdsWithin_le_nhds).frequently
  have hanalytic : AnalyticOnNhd ℂ (fun x : ℂ => d.g x - d.g z) Set.univ := by
    exact (d.entire.sub_const (d.g z)).differentiableOn.analyticOnNhd isOpen_univ
  have hzero := hanalytic.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ (0 : ℂ)) hfreq
  apply d.nonconstant
  refine ⟨d.g z, ?_⟩
  intro x
  have hx := hzero (Set.mem_univ x)
  exact sub_eq_zero.mp hx

noncomputable def radialSupport {f : ℂ → ℂ} (d : NormalizedFunction f) (r : ℝ) (z : ℂ) (t : ℝ) : ℝ :=
  Complex.normSq (d.g ((t : ℂ) * (z / (r : ℂ))))

lemma radialSupport_hasDerivAt {f : ℂ → ℂ} (d : NormalizedFunction f)
    {r : ℝ} (hr : 0 < r) (z : ℂ) :
    HasDerivAt (radialSupport d r z)
      (2 * (star (d.g z) * (deriv d.g z * (z / (r : ℂ)))).re) r := by
  let v : ℂ := z / (r : ℂ)
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrv : (r : ℂ) * v = z := by
    dsimp [v]
    field_simp [hrC]
  have hpath : HasDerivAt (fun w : ℂ => w * v) v (r : ℂ) := by
    simpa [v] using (hasDerivAt_id (r : ℂ)).mul_const v
  have he : HasDerivAt (fun w : ℂ => d.g (w * v))
      (deriv d.g z * v) (r : ℂ) := by
    have houter : HasDerivAt d.g (deriv d.g z) ((r : ℂ) * v) := by
      simpa [hrv] using (d.entire z).hasDerivAt
    have hh := HasDerivAt.comp (r : ℂ) houter hpath
    simpa [Function.comp_def] using hh
  have hs := hasDerivAt_normSq_comp he
  change HasDerivAt
    (fun t : ℝ => Complex.normSq (d.g ((t : ℂ) * (z / (r : ℂ)))))
    (2 * (star (d.g z) * (deriv d.g z * (z / (r : ℂ)))).re) r
  simpa [Function.comp_def, v, hrv] using hs

lemma radialSupport_le_envelope {f : ℂ → ℂ} (d : NormalizedFunction f)
    {r t : ℝ} (hr : 0 < r) (z : ℂ) (hz : ‖z‖ = r) (ht : 0 < t) :
    radialSupport d r z t ≤ radialEnvelope d t := by
  have hrC : ‖(r : ℂ)‖ = r := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hvnorm : ‖z / (r : ℂ)‖ = 1 := by
    rw [norm_div, hz, hrC, div_self hr.ne']
  have htnorm : ‖(t : ℂ) * (z / (r : ℂ))‖ = t := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, hvnorm]
    ring
  obtain ⟨w, hw, hwval, hwmax⟩ := radialEnvelope_spec d ht
  exact hwmax ((t : ℂ) * (z / (r : ℂ))) htnorm

lemma radialSupport_eq_envelope {f : ℂ → ℂ} (d : NormalizedFunction f)
    {r : ℝ} (hr : 0 < r) (z : ℂ)
    (hzval : Complex.normSq (d.g z) = radialEnvelope d r) :
    radialSupport d r z r = radialEnvelope d r := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrv : (r : ℂ) * (z / (r : ℂ)) = z := by field_simp [hrC]
  simp [radialSupport, hrv, hzval]

lemma radialSupport_deriv_eq_envelope_deriv {f : ℂ → ℂ} (d : NormalizedFunction f)
    {r : ℝ} (hr : 0 < r) (z : ℂ) (hz : ‖z‖ = r)
    (hzval : Complex.normSq (d.g z) = radialEnvelope d r)
    (hF : DifferentiableAt ℝ (radialEnvelope d) r) :
    deriv (radialSupport d r z) r = deriv (radialEnvelope d) r := by
  have hAt := radialSupport_eq_envelope d hr z hzval
  have hmin : IsLocalMin (fun t : ℝ => radialEnvelope d t - radialSupport d r z t) r := by
    change ∀ᶠ t : ℝ in 𝓝 r,
      radialEnvelope d r - radialSupport d r z r ≤
        radialEnvelope d t - radialSupport d r z t
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have hle := radialSupport_le_envelope d hr z hz ht
    rw [hAt]
    linarith
  have hG := hF.hasDerivAt
  have hH := radialSupport_hasDerivAt d hr z
  have hdiff := hG.sub hH
  have hzDeriv := hmin.hasDerivAt_eq_zero hdiff
  rw [← hH.deriv] at hzDeriv
  exact (sub_eq_zero.mp hzDeriv).symm

lemma radialEnvelope_differentiableAt_of_deriv_pos {f : ℂ → ℂ} (d : NormalizedFunction f)
    {r : ℝ} (h : 0 < deriv (radialEnvelope d) r) :
    DifferentiableAt ℝ (radialEnvelope d) r := by
  by_contra hnd
  rw [deriv_zero_of_not_differentiableAt hnd] at h
  exact (lt_irrefl 0) h

noncomputable def angularSupport {f : ℂ → ℂ} (d : NormalizedFunction f) (z : ℂ)
    (t : ℝ) : ℝ :=
  Complex.normSq (d.g (z * Complex.exp ((t : ℂ) * Complex.I)))

lemma angularSupport_hasDerivAt {f : ℂ → ℂ} (d : NormalizedFunction f) (z : ℂ) :
    HasDerivAt (angularSupport d z)
      (2 * (star (d.g z) * (deriv d.g z * (z * Complex.I))).re) 0 := by
  let p : ℂ → ℂ := fun w => z * Complex.exp (w * Complex.I)
  have hlin : HasDerivAt (fun w : ℂ => w * Complex.I) Complex.I 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).mul_const Complex.I
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp (w * Complex.I)) Complex.I 0 := by
    have h := HasDerivAt.comp (0 : ℂ)
      (Complex.hasDerivAt_exp ((0 : ℂ) * Complex.I)) hlin
    simpa only [Function.comp_def, zero_mul, Complex.exp_zero, one_mul] using h
  have hp : HasDerivAt p (z * Complex.I) 0 := by
    simpa [p] using (HasDerivAt.const_mul z hexp)
  have houter : HasDerivAt d.g (deriv d.g z) (p 0) := by
    simpa [p] using (d.entire z).hasDerivAt
  have hh := HasDerivAt.comp (0 : ℂ) houter hp
  have hs := hasDerivAt_normSq_comp hh
  change HasDerivAt
    (fun t : ℝ => Complex.normSq (d.g (z * Complex.exp ((t : ℂ) * Complex.I))))
    (2 * (star (d.g z) * (deriv d.g z * (z * Complex.I))).re) 0
  simpa [Function.comp_def, p] using hs

/-- If an absolutely continuous function increases between two endpoints, its derivative
is positive somewhere outside any prescribed countable set in the interval. -/
theorem exists_deriv_pos_away_countable {F : ℝ → ℝ} {Q : Set ℝ} {a b : ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b) (hab : a < b) (hinc : F a < F b)
    (hQ : Q.Countable) :
    ∃ r, a < r ∧ r < b ∧ r ∉ Q ∧ 0 < deriv F r := by
  by_contra hno
  have hQ' : (insert a (insert b Q)).Countable := hQ.insert b |>.insert a
  have hderiv_le : ∀ᵐ x ∂volume.restrict (Icc a b), deriv F x ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hQ'.ae_notMem volume] with x hxQ hxIcc
    have hxa : x ≠ a := by
      intro h
      subst x
      exact hxQ (by simp)
    have hxb : x ≠ b := by
      intro h
      subst x
      exact hxQ (by simp)
    have hnotQ : x ∉ Q := by
      intro hx
      exact hxQ (by simp [hx])
    have hleft : a < x := lt_of_le_of_ne hxIcc.1 hxa.symm
    have hright : x < b := lt_of_le_of_ne hxIcc.2 hxb
    have hnotpos : ¬ 0 < deriv F x := by
      intro hpos
      exact hno ⟨x, hleft, hright, hnotQ, hpos⟩
    exact le_of_not_gt hnotpos
  have hIntNeg : 0 ≤ ∫ x in a..b, -deriv F x := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hab.le
    filter_upwards [hderiv_le] with x hx
    exact neg_nonneg.mpr hx
  have hInt : ∫ x in a..b, deriv F x ≤ 0 := by
    have hNegEq : (∫ x in a..b, -deriv F x) = -(∫ x in a..b, deriv F x) := by simp
    rw [hNegEq] at hIntNeg
    linarith
  rw [hF.integral_deriv_eq_sub] at hInt
  linarith

end MaxModulusPoints.Liminf


end

-- ===== source module MaxModulusPoints.Liminf.Packages =====

section

/-!
# `MaxModulusPoints.Liminf.Packages`
-/


open Filter
open Set
open scoped ComplexConjugate Topology

namespace MaxModulusPoints.Blueprint.Packages

private lemma norm_factor_on_circle {f : ℂ → ℂ} (d : NormalizedFunction f)
    {r : ℝ} (z : ℂ) (hz : ‖z‖ = r) :
    ‖f z‖ = r ^ d.multiplicity * ‖d.g z‖ := by
  rw [d.factorization z, norm_mul, norm_pow, hz]

private lemma radial_ratio_realpart_identity {f : ℂ → ℂ} (d : NormalizedFunction f)
    {r : ℝ} (hr : 0 < r) (z : ℂ) (hgz : d.g z ≠ 0) :
    (star (d.g z) * (deriv d.g z * (z / (r : ℂ)))).re =
      Complex.normSq (d.g z) * ((z * deriv d.g z / d.g z).re / r) := by
  let A : ℂ := z * deriv d.g z / d.g z
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hcomplex :
      star (d.g z) * (deriv d.g z * (z / (r : ℂ))) =
        (Complex.normSq (d.g z) : ℂ) * (A / (r : ℂ)) := by
    rw [Complex.normSq_eq_conj_mul_self]
    dsimp [A]
    field_simp [hgz, hrC]
  have hdiv : (A / (r : ℂ)).re = A.re / r := by
    rw [Complex.div_re, Complex.normSq_ofReal, Complex.ofReal_re, Complex.ofReal_im]
    field_simp [hr.ne']
    ring
  calc
    _ = ((Complex.normSq (d.g z) : ℂ) * (A / (r : ℂ))).re := congrArg Complex.re hcomplex
    _ = Complex.normSq (d.g z) * (A.re / r) := by simp [Complex.mul_re, hdiv]

private noncomputable def angularSupportValue {f : ℂ → ℂ} (d : NormalizedFunction f) (z : ℂ)
    (t : ℝ) : ℝ := Complex.normSq (d.g (z * Complex.exp ((t : ℂ) * Complex.I)))

private lemma angular_logarithmic_value_real {f : ℂ → ℂ} (d : NormalizedFunction f)
    (z : ℂ) (hz : ‖z‖ ≠ 0) (hmax : ∀ w, ‖w‖ = ‖z‖ → ‖d.g w‖ ≤ ‖d.g z‖)
    (hgz : d.g z ≠ 0) :
    (z * deriv d.g z / d.g z).im = 0 := by
  let A : ℂ := z * deriv d.g z / d.g z
  have hnorm (t : ℝ) : ‖z * Complex.exp ((t : ℂ) * Complex.I)‖ = ‖z‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hle (t : ℝ) : angularSupportValue d z t ≤ angularSupportValue d z 0 := by
    have hval : ‖d.g (z * Complex.exp ((t : ℂ) * Complex.I))‖ ≤ ‖d.g z‖ :=
      hmax _ (hnorm t)
    have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hval
    change Complex.normSq (d.g (z * Complex.exp ((t : ℂ) * Complex.I))) ≤
      Complex.normSq (d.g (z * Complex.exp ((0 : ℂ) * Complex.I)))
    rw [zero_mul, Complex.exp_zero, mul_one]
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact hsq
  have hlocal : IsLocalMax (angularSupportValue d z) 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0, angularSupportValue d z t ≤ angularSupportValue d z 0
    exact Filter.Eventually.of_forall hle
  have hangle : HasDerivAt (angularSupportValue d z)
      (2 * (star (d.g z) * (deriv d.g z * (z * Complex.I))).re) 0 := by
    change HasDerivAt
      (fun t : ℝ => Complex.normSq (d.g (z * Complex.exp ((t : ℂ) * Complex.I))))
      (2 * (star (d.g z) * (deriv d.g z * (z * Complex.I))).re) 0
    exact MaxModulusPoints.Liminf.angularSupport_hasDerivAt d z
  have hderiv := hlocal.hasDerivAt_eq_zero hangle
  have hcomplex :
      star (d.g z) * (deriv d.g z * (z * Complex.I)) =
        (Complex.normSq (d.g z) : ℂ) * (A * Complex.I) := by
    rw [Complex.normSq_eq_conj_mul_self]
    dsimp [A]
    field_simp [hgz]
  have hreal :
      (star (d.g z) * (deriv d.g z * (z * Complex.I))).re =
        -Complex.normSq (d.g z) * A.im := by
    calc
      _ = ((Complex.normSq (d.g z) : ℂ) * (A * Complex.I)).re := congrArg Complex.re hcomplex
      _ = -Complex.normSq (d.g z) * A.im := by simp [Complex.mul_re]
  rw [hreal] at hderiv
  have hpos : 0 < Complex.normSq (d.g z) := Complex.normSq_pos.mpr hgz
  have hzero : A.im = 0 := by nlinarith
  simpa [A] using hzero

private lemma zeroSet_isDiscrete_of_entire_nonzero {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hn : ¬ ∀ z, h z = 0) : IsDiscrete {z | h z = 0} := by
  let S : Set ℂ := {z | h z = 0}
  have hdiscrete : IsDiscrete S := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro z hz
    have hnot : ¬∀ᶠ w : ℂ in 𝓝 z, h w = 0 := by
      intro he
      have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] z, h w = 0 :=
        (he.filter_mono nhdsWithin_le_nhds).frequently
      have hA : AnalyticOnNhd ℂ h Set.univ := hh.differentiableOn.analyticOnNhd isOpen_univ
      have hall := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (Set.mem_univ z) hfreq
      exact hn (fun w => hall (Set.mem_univ w))
    have hne : ∀ᶠ w : ℂ in 𝓝[≠] z, h w ≠ 0 :=
      (hh.analyticAt z).eventually_eq_zero_or_eventually_ne_zero.resolve_left hnot
    have hev : ∀ᶠ w : ℂ in 𝓝 z, w ≠ z → h w ≠ 0 :=
      eventually_nhdsWithin_iff.mp hne
    obtain ⟨U, hUsub, hUopen, hzU⟩ := mem_nhds_iff.mp hev
    refine ⟨U, hUopen, ?_⟩
    ext w
    constructor
    · rintro ⟨hwU, hwS⟩
      have hwz : w = z := by
        by_contra hwz
        exact (hUsub hwU hwz) hwS
      simpa [hwz, S] using hz
    · intro hw
      have hwz : w = z := by simpa using hw
      subst w
      exact ⟨hzU, hz⟩
  simpa [S] using hdiscrete

private lemma isDiscrete_inter_left {S T : Set ℂ} (hS : IsDiscrete S) : IsDiscrete (S ∩ T) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen] at hS ⊢
  intro z hz
  obtain ⟨U, hUopen, hUeq⟩ := hS z hz.1
  refine ⟨U, hUopen, ?_⟩
  ext w
  constructor
  · rintro ⟨hwU, hwST⟩
    have hmem : w ∈ U ∩ S := ⟨hwU, hwST.1⟩
    rw [hUeq] at hmem
    have : w = z := by simpa using hmem
    simpa [this]
  · intro hw
    have hwz : w = z := by simpa using hw
    subst w
    have hzU : z ∈ U := by
      have : z ∈ ({z} : Set ℂ) := by simp
      rw [← hUeq] at this
      exact this.1
    exact ⟨hzU, hz⟩

private lemma countable_zeros_of_entire_nonzero {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hn : ¬ ∀ z, h z = 0) : {z | h z = 0}.Countable := by
  let S : Set ℂ := {z | h z = 0}
  have hdiscrete : IsDiscrete S := by
    simpa [S] using zeroSet_isDiscrete_of_entire_nonzero hh hn
  have hL : IsLindelof S := isLindelof_iff_lindelofSpace.mpr inferInstance
  simpa [S] using hL.countable_of_isDiscrete hdiscrete

private noncomputable def isolatedZerosIn (U : Set ℂ) (h : ℂ → ℂ) : Set ℂ :=
  {z | z ∈ U ∧ h z = 0 ∧ ¬ ∀ᶠ w : ℂ in 𝓝 z, h w = 0}

private lemma isolatedZerosIn_countable (U : Set ℂ) (h : ℂ → ℂ)
    (hh : AnalyticOnNhd ℂ h U) : (isolatedZerosIn U h).Countable := by
  let S := isolatedZerosIn U h
  have hdiscrete : IsDiscrete S := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro z hz
    rcases hz with ⟨hzU, hzero, hnot⟩
    have hne : ∀ᶠ w : ℂ in 𝓝[≠] z, h w ≠ 0 :=
      (hh z hzU).eventually_eq_zero_or_eventually_ne_zero.resolve_left hnot
    have hev : ∀ᶠ w : ℂ in 𝓝 z, w ≠ z → h w ≠ 0 :=
      eventually_nhdsWithin_iff.mp hne
    obtain ⟨V, hVsub, hVopen, hzV⟩ := mem_nhds_iff.mp hev
    refine ⟨V, hVopen, ?_⟩
    ext w
    constructor
    · rintro ⟨hwV, hwS⟩
      have hwz : w = z := by
        by_contra hwz
        exact (hVsub hwV hwz) hwS.2.1
      simpa [hwz]
    · intro hw
      have hwz : w = z := by simpa using hw
      subst w
      exact ⟨hzV, ⟨hzU, hzero, hnot⟩⟩
  have hL : IsLindelof S := isLindelof_iff_lindelofSpace.mpr inferInstance
  simpa [S] using hL.countable_of_isDiscrete hdiscrete

private noncomputable def finiteLogDerivative {f : ℂ → ℂ}
    (d : NormalizedFunction f) (z : ℂ) : ℂ :=
  (d.multiplicity : ℂ) + z * deriv d.g z / d.g z

private noncomputable def finiteLogDerivativeNumerator {f : ℂ → ℂ}
    (d : NormalizedFunction f) (z : ℂ) : ℂ :=
  d.g z * deriv d.g z + z * d.g z * deriv (deriv d.g) z - z * (deriv d.g z) ^ 2

private lemma finiteLogDerivative_differentiableAt {f : ℂ → ℂ}
    (d : NormalizedFunction f) {z : ℂ} (hgz : d.g z ≠ 0) :
    DifferentiableAt ℂ (finiteLogDerivative d) z := by
  have hdg : Differentiable ℂ (deriv d.g) := d.entire.deriv
  change DifferentiableAt ℂ
    (fun w : ℂ => (d.multiplicity : ℂ) + (w * deriv d.g w) / d.g w) z
  have hconst : DifferentiableAt ℂ (fun _ : ℂ => (d.multiplicity : ℂ)) z :=
    differentiableAt_const _
  have hmul : DifferentiableAt ℂ (fun w : ℂ => w * deriv d.g w) z :=
    differentiableAt_id.mul (hdg z)
  exact hconst.add (hmul.div (d.entire z) hgz)

private lemma finiteLogDerivative_analyticAt {f : ℂ → ℂ}
    (d : NormalizedFunction f) {z : ℂ} (hgz : d.g z ≠ 0) :
    AnalyticAt ℂ (finiteLogDerivative d) z := by
  have hderiv : AnalyticAt ℂ (deriv d.g) z := d.entire.deriv.analyticAt z
  have hquot : AnalyticAt ℂ (fun w : ℂ => w * deriv d.g w / d.g w) z :=
    (analyticAt_id.mul hderiv).div (d.entire.analyticAt z) hgz
  change AnalyticAt ℂ (fun w : ℂ => (d.multiplicity : ℂ) +
    w * deriv d.g w / d.g w) z
  exact analyticAt_const.add hquot

private lemma finiteLogDerivative_tendsto_cobounded_of_zero {f : ℂ → ℂ}
    (d : NormalizedFunction f) {z : ℂ} (hz : z ≠ 0) (hgz : d.g z = 0) :
    Tendsto (finiteLogDerivative d) (𝓝[≠] z) (Bornology.cobounded ℂ) := by
  have hgAt : AnalyticAt ℂ d.g z := d.entire.analyticAt z
  have hnotEventual : ¬∀ᶠ w : ℂ in 𝓝 z, d.g w = 0 := by
    intro he
    have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] z, d.g w = 0 :=
      (he.filter_mono nhdsWithin_le_nhds).frequently
    have hgAnalytic : AnalyticOnNhd ℂ d.g Set.univ :=
      d.entire.differentiableOn.analyticOnNhd isOpen_univ
    have hall := hgAnalytic.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ z) hfreq
    exact d.at_zero (hall (Set.mem_univ (0 : ℂ)))
  have horderNZ : analyticOrderAt d.g z ≠ 0 :=
    hgAt.analyticOrderAt_ne_zero.mpr hgz
  have horderTop : analyticOrderAt d.g z ≠ ⊤ := by
    intro h
    exact hnotEventual (analyticOrderAt_eq_top.mp h)
  lift analyticOrderAt d.g z to ℕ using horderTop with n hn
  have hnz : n ≠ 0 := by exact_mod_cast horderNZ
  have horderMer : meromorphicOrderAt d.g z = (n : ℤ) := by
    rw [hgAt.meromorphicOrderAt_eq, ← hn]
    simp
  have horderMerNZ : meromorphicOrderAt d.g z ≠ 0 := by
    rw [horderMer]
    exact_mod_cast hnz
  have horderMerTop : meromorphicOrderAt d.g z ≠ ⊤ := by
    rw [horderMer]
    simp
  have hlogOrder : meromorphicOrderAt (logDeriv d.g) z = -1 :=
    meromorphicOrderAt_logDeriv_eq_neg_one hgAt.meromorphicAt horderMerNZ horderMerTop
  have hproductOrder :
      meromorphicOrderAt (fun w : ℂ => w * logDeriv d.g w) z = -1 := by
    calc
      _ = meromorphicOrderAt ((fun w : ℂ => w) * logDeriv d.g) z := rfl
      _ = meromorphicOrderAt (logDeriv d.g) z :=
        meromorphicOrderAt_mul_of_ne_zero analyticAt_id hz
      _ = -1 := hlogOrder
  have hconstantMer : MeromorphicAt (fun _ : ℂ => (d.multiplicity : ℂ)) z :=
    analyticAt_const.meromorphicAt
  have horderLt : meromorphicOrderAt (fun w : ℂ => w * logDeriv d.g w) z <
      meromorphicOrderAt (fun _ : ℂ => (d.multiplicity : ℂ)) z := by
    by_cases hm : (d.multiplicity : ℂ) = 0
    · have hconstTop : meromorphicOrderAt (fun _ : ℂ => (0 : ℂ)) z = ⊤ := by
        rw [meromorphicOrderAt_eq_top_iff]
        exact Filter.Eventually.of_forall (fun _ => rfl)
      rw [hproductOrder, hm, hconstTop]
      exact WithTop.coe_lt_top (-1 : ℤ)
    · have hconstOrd : meromorphicOrderAt (fun _ : ℂ => (d.multiplicity : ℂ)) z = 0 := by
        have hconstAnalytic : AnalyticAt ℂ (fun _ : ℂ => (d.multiplicity : ℂ)) z :=
          analyticAt_const
        rw [hconstAnalytic.meromorphicOrderAt_eq,
          hconstAnalytic.analyticOrderAt_eq_zero.mpr hm]
        rfl
      rw [hproductOrder, hconstOrd]
      exact WithTop.coe_lt_coe.mpr (by norm_num : (-1 : ℤ) < 0)
  have hAeq : finiteLogDerivative d =
      (fun w : ℂ => (d.multiplicity : ℂ) + w * logDeriv d.g w) := by
    funext w
    simp [finiteLogDerivative, logDeriv, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  have horderA : meromorphicOrderAt (finiteLogDerivative d) z = -1 := by
    rw [hAeq]
    change meromorphicOrderAt
      ((fun _ : ℂ => (d.multiplicity : ℂ)) +
        (fun w : ℂ => w * logDeriv d.g w)) z = -1
    rw [meromorphicOrderAt_add_eq_right_of_lt hconstantMer horderLt]
    exact hproductOrder
  exact tendsto_cobounded_of_meromorphicOrderAt_neg (by
    rw [horderA]
    exact WithTop.coe_lt_coe.mpr (by norm_num : (-1 : ℤ) < 0))

private lemma exists_open_neighborhood_blowup {f : ℂ → ℂ}
    (d : NormalizedFunction f) {z : ℂ} (hz : z ≠ 0) (hgz : d.g z = 0)
    (C : ℝ) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      ∀ w ∈ U, w ≠ z → C < ‖finiteLogDerivative d w‖ := by
  have htop := finiteLogDerivative_tendsto_cobounded_of_zero d hz hgz
  have hnorm : Tendsto (fun w : ℂ => ‖finiteLogDerivative d w‖)
      (𝓝[≠] z) atTop := (tendsto_norm_atTop_iff_cobounded).2 htop
  have hev : ∀ᶠ w : ℂ in 𝓝[≠] z, C < ‖finiteLogDerivative d w‖ :=
    hnorm.eventually (Ioi_mem_atTop C)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨U, hUsub, hUopen, hzU⟩ := mem_nhds_iff.mp hev
  exact ⟨U, hUopen, hzU, fun w hw hwne => hUsub hw hwne⟩

private lemma finiteLogDerivative_localInverse_chart {f : ℂ → ℂ}
    (d : NormalizedFunction f) {z : ℂ} (hgz : d.g z ≠ 0)
    (hderiv : deriv (finiteLogDerivative d) z ≠ 0) :
    ∃ U W : Set ℂ, ∃ ψ : ℂ → ℂ,
      IsOpen U ∧ IsOpen W ∧ z ∈ U ∧ finiteLogDerivative d z ∈ W ∧
      MapsTo (finiteLogDerivative d) U W ∧ MapsTo ψ W U ∧
      (∀ x ∈ U, ψ (finiteLogDerivative d x) = x) ∧
      (∀ y ∈ W, finiteLogDerivative d (ψ y) = y) ∧ DifferentiableOn ℂ ψ W := by
  let hA : AnalyticAt ℂ (finiteLogDerivative d) z := finiteLogDerivative_analyticAt d hgz
  let hstrict := hA.hasStrictDerivAt
  let hstrictF := hstrict.hasStrictFDerivAt_equiv hderiv
  let R := hstrictF.toOpenPartialHomeomorph (finiteLogDerivative d)
  have hderivAnalytic : AnalyticAt ℂ (deriv (finiteLogDerivative d)) z := hA.deriv
  have hderivContinuous : ContinuousAt (deriv (finiteLogDerivative d)) z :=
    hderivAnalytic.continuousAt
  have hnearDeriv : ∀ᶠ w : ℂ in 𝓝 z, deriv (finiteLogDerivative d) w ≠ 0 :=
    hderivContinuous.eventually (isOpen_ne.mem_nhds hderiv)
  have hnearG : ∀ᶠ w : ℂ in 𝓝 z, d.g w ≠ 0 :=
    d.entire.continuous.continuousAt.eventually_ne hgz
  obtain ⟨V, hVsub, hVopen, hzV⟩ := mem_nhds_iff.mp (hnearDeriv.and hnearG)
  let U : Set ℂ := R.source ∩ V
  let W : Set ℂ := R '' U
  let ψ : ℂ → ℂ := R.symm
  have hzSource : z ∈ R.source := hstrictF.mem_toOpenPartialHomeomorph_source
  have hzU : z ∈ U := ⟨hzSource, hzV⟩
  have hUopen : IsOpen U := R.open_source.inter hVopen
  have hWopen : IsOpen W := by
    exact R.isOpen_image_source_inter hVopen
  have hqW : finiteLogDerivative d z ∈ W := by
    exact ⟨z, hzU, rfl⟩
  have hAmap : MapsTo (finiteLogDerivative d) U W := by
    intro x hx
    exact ⟨x, hx, rfl⟩
  have hWtarget : W ⊆ R.target := by
    rintro y ⟨x, hx, rfl⟩
    exact R.map_source hx.1
  have hmaps : MapsTo ψ W U := by
    intro y hy
    rcases hy with ⟨x, hxU, rfl⟩
    change R.symm (R x) ∈ U
    rw [R.left_inv hxU.1]
    exact hxU
  have hleft (x : ℂ) (hx : x ∈ U) : ψ (finiteLogDerivative d x) = x := by
    change R.symm (R x) = x
    exact R.left_inv hx.1
  have hright (y : ℂ) (hy : y ∈ W) : finiteLogDerivative d (ψ y) = y := by
    have hyTarget : y ∈ R.target := hWtarget hy
    change R (R.symm y) = y
    exact R.right_inv hyTarget
  have hψdiff : DifferentiableOn ℂ ψ W := by
    intro y hy
    have hyTarget : y ∈ R.target := hWtarget hy
    have hxU : ψ y ∈ U := hmaps hy
    have hxV : ψ y ∈ V := hxU.2
    have hlocal := hVsub hxV
    have hgz' : d.g (ψ y) ≠ 0 := hlocal.2
    have hderiv' : deriv (finiteLogDerivative d) (ψ y) ≠ 0 := hlocal.1
    have hA' : AnalyticAt ℂ (finiteLogDerivative d) (ψ y) :=
      finiteLogDerivative_analyticAt d hgz'
    have hstrict' := hA'.hasStrictDerivAt
    have hcont : ContinuousAt ψ y := R.continuousAt_symm hyTarget
    have hcomp : ∀ᶠ y' : ℂ in 𝓝 y, finiteLogDerivative d (ψ y') = y' := by
      have hevent := R.eventually_right_inverse hyTarget
      change ∀ᶠ y' : ℂ in 𝓝 y, finiteLogDerivative d (R.symm y') = y' at hevent
      exact hevent
    have hdiffAt : DifferentiableAt ℂ ψ y :=
      (HasStrictDerivAt.of_local_left_inverse hcont hstrict' hderiv' hcomp).hasDerivAt.differentiableAt
    exact hdiffAt.differentiableWithinAt
  exact ⟨U, W, ψ, hUopen, hWopen, hzU, hqW, hAmap, hmaps, hleft, hright, hψdiff⟩

private lemma finiteLogDerivative_deriv_identity {f : ℂ → ℂ}
    (d : NormalizedFunction f) {z : ℂ} (hgz : d.g z ≠ 0) :
    (d.g z) ^ 2 * deriv (finiteLogDerivative d) z = finiteLogDerivativeNumerator d z := by
  have hdg : Differentiable ℂ (deriv d.g) := d.entire.deriv
  have hNdiff : DifferentiableAt ℂ (fun w : ℂ => w * deriv d.g w) z :=
    differentiableAt_id.mul (hdg z)
  have hNderiv : deriv (fun w : ℂ => w * deriv d.g w) z =
      deriv d.g z + z * deriv (deriv d.g) z := by
    simpa [Function.id_def] using
      (deriv_fun_mul (c := id) (d := deriv d.g) differentiableAt_id (hdg z))
  have hAderiv : deriv (finiteLogDerivative d) z =
      ((deriv d.g z + z * deriv (deriv d.g) z) * d.g z -
        z * deriv d.g z * deriv d.g z) / (d.g z) ^ 2 := by
    change deriv (fun w : ℂ => (d.multiplicity : ℂ) +
      (w * deriv d.g w) / d.g w) z = _
    rw [deriv_const_add, deriv_fun_div hNdiff (d.entire z) hgz, hNderiv]
  rw [hAderiv]
  dsimp [finiteLogDerivativeNumerator]
  field_simp [hgz]

private lemma finiteLogDerivativeNumerator_not_zero {f : ℂ → ℂ}
    (d : NormalizedFunction f) :
    ¬ ∀ z, finiteLogDerivativeNumerator d z = 0 := by
  intro hnum
  have hnear : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), d.g z ≠ 0 :=
    d.entire.continuous.continuousAt.eventually_ne d.at_zero
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hnear
  have hAprime (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) ρ) :
      deriv (finiteLogDerivative d) z = 0 := by
    have hidentity := finiteLogDerivative_deriv_identity d (hball hz)
    rw [hnum z] at hidentity
    have hpow : (d.g z) ^ 2 ≠ 0 := pow_ne_zero 2 (hball hz)
    exact (mul_eq_zero.mp hidentity).resolve_left hpow
  have hAon : DifferentiableOn ℂ (finiteLogDerivative d) (Metric.ball (0 : ℂ) ρ) := by
    intro z hz
    exact (finiteLogDerivative_differentiableAt d (hball hz)).differentiableWithinAt
  have hA0 : finiteLogDerivative d 0 = (d.multiplicity : ℂ) := by
    simp [finiteLogDerivative]
  have hAconstant (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) ρ) :
      finiteLogDerivative d z = (d.multiplicity : ℂ) := by
    have hEq := IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball
      (convex_ball (0 : ℂ) ρ).isPreconnected hAon hAprime
      (Metric.mem_ball_self hρ) hz
    rw [hA0] at hEq
    exact hEq.symm
  have hderivZero (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) ρ) (hzne : z ≠ 0) :
      deriv d.g z = 0 := by
    have hA := hAconstant z hz
    rw [finiteLogDerivative] at hA
    have hratio : z * deriv d.g z / d.g z = 0 := by
      have hA' : (d.multiplicity : ℂ) + z * deriv d.g z / d.g z =
          (d.multiplicity : ℂ) + 0 := by simpa using hA
      exact add_left_cancel hA'
    have hmult : z * deriv d.g z = 0 := by
      have hzero := (div_eq_zero_iff).mp hratio
      exact hzero.resolve_right (hball hz)
    exact (mul_eq_zero.mp hmult).resolve_left hzne
  have hderivEventual : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), deriv d.g z = 0 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with z hz hzne
    exact hderivZero z hz hzne
  have hderivFreq : ∃ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), deriv d.g z = 0 :=
    hderivEventual.frequently
  have hanalytic : AnalyticOnNhd ℂ (deriv d.g) Set.univ :=
    d.entire.deriv.differentiableOn.analyticOnNhd isOpen_univ
  have hderivAll := hanalytic.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ (0 : ℂ)) hderivFreq
  have hconst : ∀ z, d.g z = d.g 0 := by
    intro z
    exact is_const_of_deriv_eq_zero d.entire (fun w => hderivAll (Set.mem_univ w)) z 0
  exact d.nonconstant ⟨d.g 0, fun z => hconst z⟩

private lemma finiteLogDerivativeNumerator_differentiable {f : ℂ → ℂ}
    (d : NormalizedFunction f) :
    Differentiable ℂ (finiteLogDerivativeNumerator d) := by
  have hdg : Differentiable ℂ (deriv d.g) := d.entire.deriv
  have hddg : Differentiable ℂ (deriv (deriv d.g)) := hdg.deriv
  change Differentiable ℂ
    (fun z : ℂ => d.g z * deriv d.g z + z * d.g z * deriv (deriv d.g) z -
      z * (deriv d.g z) ^ 2)
  have hfirst : Differentiable ℂ (fun z : ℂ => d.g z * deriv d.g z) := d.entire.mul hdg
  have hsecond : Differentiable ℂ
      (fun z : ℂ => z * d.g z * deriv (deriv d.g) z) :=
    (differentiable_id.mul d.entire).mul hddg
  have hthird : Differentiable ℂ (fun z : ℂ => z * (deriv d.g z) ^ 2) :=
    differentiable_id.mul (hdg.pow 2)
  exact (hfirst.add hsecond).sub hthird

private noncomputable def finiteCriticalValues {f : ℂ → ℂ}
    (d : NormalizedFunction f) : Set ℂ :=
  finiteLogDerivative d '' {z | finiteLogDerivativeNumerator d z = 0}

private lemma finiteCriticalValues_countable {f : ℂ → ℂ}
    (d : NormalizedFunction f) : (finiteCriticalValues d).Countable := by
  have hzeros := countable_zeros_of_entire_nonzero
    (finiteLogDerivativeNumerator_differentiable d) (finiteLogDerivativeNumerator_not_zero d)
  simpa [finiteCriticalValues] using hzeros.image (finiteLogDerivative d)

private lemma finiteLogDerivative_deriv_ne_zero_of_not_critical {f : ℂ → ℂ}
    (d : NormalizedFunction f) {z : ℂ} (hgz : d.g z ≠ 0)
    (hq : finiteLogDerivative d z ∉ finiteCriticalValues d) :
    deriv (finiteLogDerivative d) z ≠ 0 := by
  intro hderiv
  have hnum : finiteLogDerivativeNumerator d z = 0 := by
    have h := finiteLogDerivative_deriv_identity d hgz
    rw [hderiv, mul_zero] at h
    exact h.symm
  apply hq
  exact ⟨z, hnum, rfl⟩

private def reflectedNormalized {f : ℂ → ℂ} (d : NormalizedFunction f) :
    NormalizedFunction (fun z : ℂ => z ^ d.multiplicity * reflected d.g z) := by
  have hreflect : Differentiable ℂ (reflected d.g) := by
    change Differentiable ℂ (fun z : ℂ => conj (d.g (conj z)))
    intro z
    have hz : DifferentiableAt ℂ d.g (conj z) := d.entire (conj z)
    simpa [Function.comp_def] using hz.conj_conj
  have hreflectZero : reflected d.g 0 ≠ 0 := by
    simpa [reflected] using star_ne_zero.mpr d.at_zero
  have hreflectNonconstant : ¬∃ c : ℂ, ∀ z, reflected d.g z = c := by
    rintro ⟨c, hc⟩
    apply d.nonconstant
    refine ⟨star c, ?_⟩
    intro z
    simpa [reflected] using congrArg star (hc (star z))
  exact
    { multiplicity := d.multiplicity
      g := reflected d.g
      entire := hreflect
      at_zero := hreflectZero
      nonconstant := hreflectNonconstant
      factorization := fun _ => rfl }

private noncomputable def commonFiniteCriticalValues {f : ℂ → ℂ}
    (d : NormalizedFunction f) : Set ℂ :=
  finiteCriticalValues d ∪ finiteCriticalValues (reflectedNormalized d)

private lemma commonFiniteCriticalValues_countable {f : ℂ → ℂ}
    (d : NormalizedFunction f) : (commonFiniteCriticalValues d).Countable := by
  exact (finiteCriticalValues_countable d).union
    (finiteCriticalValues_countable (reflectedNormalized d))

private lemma finiteLogDerivative_deriv_ne_zero_of_not_common_critical
    {f : ℂ → ℂ} (d : NormalizedFunction f) {z : ℂ} (hgz : d.g z ≠ 0)
    (hnot : finiteLogDerivative d z ∉ commonFiniteCriticalValues d) :
    deriv (finiteLogDerivative d) z ≠ 0 := by
  apply finiteLogDerivative_deriv_ne_zero_of_not_critical d hgz
  intro hmem
  apply hnot
  exact Or.inl hmem

private lemma reflectedLogDerivative_deriv_ne_zero_of_not_common_critical
    {f : ℂ → ℂ} (d : NormalizedFunction f) {z : ℂ}
    (hgz : reflected d.g z ≠ 0)
    (hnot : finiteLogDerivative (reflectedNormalized d) z ∉ commonFiniteCriticalValues d) :
    deriv (finiteLogDerivative (reflectedNormalized d)) z ≠ 0 := by
  apply finiteLogDerivative_deriv_ne_zero_of_not_critical (reflectedNormalized d) hgz
  intro hmem
  apply hnot
  exact Or.inr hmem

private lemma logarithmicValue_eq_coe_finiteLogDerivative {f : ℂ → ℂ}
    (d : NormalizedFunction f) {z : ℂ} (hgz : d.g z ≠ 0) :
    logarithmicValue d.multiplicity d.g z = (finiteLogDerivative d z : OnePoint ℂ) := by
  simp [logarithmicValue, finiteLogDerivative, hgz]

private noncomputable def finiteLogDerivativeLevelNumerator {f : ℂ → ℂ}
    (d : NormalizedFunction f) (q z : ℂ) : ℂ :=
  z * deriv d.g z + ((d.multiplicity : ℂ) - q) * d.g z

private noncomputable def finiteLogDerivativeLevelSet {f : ℂ → ℂ}
    (d : NormalizedFunction f) (q : ℂ) : Set ℂ :=
  {z | finiteLogDerivative d z = q ∧ d.g z ≠ 0}

private lemma finiteLogDerivativeLevelNumerator_differentiable {f : ℂ → ℂ}
    (d : NormalizedFunction f) (q : ℂ) :
    Differentiable ℂ (finiteLogDerivativeLevelNumerator d q) := by
  have hfirst : Differentiable ℂ (fun z : ℂ => z * deriv d.g z) :=
    differentiable_id.mul d.entire.deriv
  have hsecond : Differentiable ℂ
      (fun z : ℂ => ((d.multiplicity : ℂ) - q) * d.g z) :=
    (differentiable_const _).mul d.entire
  exact hfirst.add hsecond

private lemma finiteLogDerivativeLevelNumerator_not_zero {f : ℂ → ℂ}
    (d : NormalizedFunction f) {q : ℂ} (hq : q ≠ (d.multiplicity : ℂ)) :
    ¬ ∀ z, finiteLogDerivativeLevelNumerator d q z = 0 := by
  intro h
  have hzero : ((d.multiplicity : ℂ) - q) * d.g 0 = 0 := by
    simpa [finiteLogDerivativeLevelNumerator] using h 0
  rcases mul_eq_zero.mp hzero with hmq | hg0
  · exact hq ((sub_eq_zero.mp hmq).symm)
  · exact d.at_zero hg0

private lemma finiteLogDerivativeLevelSet_countable {f : ℂ → ℂ}
    (d : NormalizedFunction f) {q : ℂ} (hq : q ≠ (d.multiplicity : ℂ)) :
    (finiteLogDerivativeLevelSet d q).Countable := by
  have hzeros := countable_zeros_of_entire_nonzero
    (finiteLogDerivativeLevelNumerator_differentiable d q)
    (finiteLogDerivativeLevelNumerator_not_zero d hq)
  apply hzeros.mono
  intro z hz
  rcases hz with ⟨hval, hgz⟩
  have hratio : z * deriv d.g z / d.g z = q - (d.multiplicity : ℂ) := by
    dsimp [finiteLogDerivative] at hval
    linear_combination hval
  have hmul := (div_eq_iff hgz).mp hratio
  dsimp [finiteLogDerivativeLevelNumerator]
  rw [hmul]
  ring

private lemma logarithmicValue_eq_coe_iff_finiteLogDerivativeLevelSet
    {f : ℂ → ℂ} (d : NormalizedFunction f) {q z : ℂ} :
    logarithmicValue d.multiplicity d.g z = (q : OnePoint ℂ) ↔
      z ∈ finiteLogDerivativeLevelSet d q := by
  constructor
  · intro h
    have hgz : d.g z ≠ 0 := by
      intro hzero
      have hbad : OnePoint.infty = (q : OnePoint ℂ) := by
        simpa [logarithmicValue, hzero] using h
      exact (OnePoint.infty_ne_coe q) hbad
    change finiteLogDerivative d z = q ∧ d.g z ≠ 0
    refine ⟨?_, hgz⟩
    have hfinite := logarithmicValue_eq_coe_finiteLogDerivative d hgz
    have heq : (finiteLogDerivative d z : OnePoint ℂ) = (q : OnePoint ℂ) := by
      rw [← hfinite]
      exact h
    exact OnePoint.coe_eq_coe.mp heq
  · change finiteLogDerivative d z = q ∧ d.g z ≠ 0 → _
    rintro ⟨hval, hgz⟩
    rw [logarithmicValue_eq_coe_finiteLogDerivative d hgz, OnePoint.coe_eq_coe]
    exact hval

private lemma exists_ball_avoiding_level_value {f : ℂ → ℂ}
    (d : NormalizedFunction f) {q : ℂ} (hq : q ≠ (d.multiplicity : ℂ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.ball (0 : ℂ) δ, finiteLogDerivative d z ≠ q := by
  have hA0 : finiteLogDerivative d 0 = (d.multiplicity : ℂ) := by
    simp [finiteLogDerivative]
  have hA0q : finiteLogDerivative d 0 ≠ q := by
    rw [hA0]
    exact hq.symm
  have hnear : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), finiteLogDerivative d z ≠ q :=
    (finiteLogDerivative_analyticAt d d.at_zero).continuousAt.eventually
      (isOpen_ne.mem_nhds hA0q)
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hnear
  exact ⟨δ, hδ, fun z hz => hball hz⟩

private lemma exists_ball_avoiding_value_window {f : ℂ → ℂ}
    (d : NormalizedFunction f) {q : ℂ} (r : ℝ) (hr : 0 < r)
    (hsep : 2 * r < ‖q - (d.multiplicity : ℂ)‖) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.ball (0 : ℂ) δ, ∀ q' ∈ Metric.ball q r,
      finiteLogDerivative d z ≠ q' := by
  have hA0 : finiteLogDerivative d 0 = (d.multiplicity : ℂ) := by
    simp [finiteLogDerivative]
  have hballNhds : Metric.ball (d.multiplicity : ℂ) r ∈
      𝓝 (finiteLogDerivative d 0) := by
    rw [hA0]
    exact Metric.ball_mem_nhds _ hr
  have hnear : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ),
      finiteLogDerivative d z ∈ Metric.ball (d.multiplicity : ℂ) r :=
    (finiteLogDerivative_analyticAt d d.at_zero).continuousAt.eventually hballNhds
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hnear
  refine ⟨δ, hδ, fun z hz q' hq' heq => ?_⟩
  have hzimage : finiteLogDerivative d z ∈ Metric.ball (d.multiplicity : ℂ) r := hball hz
  have htriangle : dist q (d.multiplicity : ℂ) ≤
      dist q q' + dist q' (d.multiplicity : ℂ) := dist_triangle q q' _
  have hleft : dist q q' < r := by
    simpa [Metric.mem_ball, dist_comm] using hq'
  have hq'image : q' ∈ Metric.ball (d.multiplicity : ℂ) r := by
    simpa [heq] using hzimage
  have hright : dist q' (d.multiplicity : ℂ) < r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hq'image
  have hdist : dist q (d.multiplicity : ℂ) = ‖q - (d.multiplicity : ℂ)‖ := dist_eq_norm _ _
  rw [hdist] at htriangle
  linarith

private lemma exists_compact_nonvanishing_level_window {f : ℂ → ℂ}
    (d : NormalizedFunction f) {q : ℂ} (r δ : ℝ)
    (havoid : ∀ z ∈ Metric.ball (0 : ℂ) δ, ∀ q' ∈ Metric.ball q r,
      finiteLogDerivative d z ≠ q') (R : ℝ) :
    ∃ X : Set ℂ, IsCompact X ∧ (∀ z ∈ X, d.g z ≠ 0) ∧
      ∀ z q', ‖z‖ ≤ R → d.g z ≠ 0 → q' ∈ Metric.ball q r →
        finiteLogDerivative d z = q' → z ∈ X ∧ δ ≤ ‖z‖ := by
  let Z : Set ℂ := {z | d.g z = 0} ∩ Metric.closedBall (0 : ℂ) R
  have hzeroClosed : IsClosed {z | d.g z = 0} :=
    isClosed_eq d.entire.continuous continuous_const
  have hZcompact : IsCompact Z := by
    exact (isCompact_closedBall (0 : ℂ) R).inter_left hzeroClosed
  have hZdiscrete : IsDiscrete Z :=
    isDiscrete_inter_left (zeroSet_isDiscrete_of_entire_nonzero d.entire
      (fun h => d.at_zero (h 0)))
  have hZfinite : Z.Finite := hZcompact.finite hZdiscrete
  let Qbound : ℝ := ‖q‖ + r
  choose N hNopen hNcenter hNlarge using
    (fun a : {a // a ∈ Z} =>
      exists_open_neighborhood_blowup d (by
        intro ha0
        have hga : d.g a.1 = 0 := a.2.1
        rw [ha0] at hga
        exact d.at_zero hga) a.2.1 Qbound)
  let O : Set ℂ := ⋃ a : {a // a ∈ Z}, N a
  have hOopen : IsOpen O := isOpen_iUnion fun a => hNopen a
  let X : Set ℂ := Metric.closedBall (0 : ℂ) R \ O
  have hXclosed : IsClosed X := by
    change IsClosed (Metric.closedBall (0 : ℂ) R ∩ Oᶜ)
    exact Metric.isClosed_closedBall.inter (isClosed_compl_iff.mpr hOopen)
  have hXcompact : IsCompact X := by
    exact (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
      hXclosed Set.diff_subset
  have hXnonzero : ∀ z ∈ X, d.g z ≠ 0 := by
    intro z hz hzero
    have hzZ : z ∈ Z := ⟨hzero, hz.1⟩
    have hzO : z ∈ O := by
      exact mem_iUnion.2 ⟨⟨z, hzZ⟩, hNcenter ⟨z, hzZ⟩⟩
    exact hz.2 hzO
  refine ⟨X, hXcompact, hXnonzero, ?_⟩
  intro z q' hnorm hgz hq' hvalue
  have hzball : z ∈ Metric.closedBall (0 : ℂ) R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm
  have hqbound : ‖q'‖ ≤ Qbound := by
    have hdist : dist q' q < r := by
      simpa [Metric.mem_ball, dist_comm] using hq'
    have htriangle : ‖q'‖ ≤ dist q' q + ‖q‖ := by
      calc
        ‖q'‖ = ‖(q' - q) + q‖ := by congr 1; abel
        _ ≤ ‖q' - q‖ + ‖q‖ := norm_add_le _ _
        _ = dist q' q + ‖q‖ := by rw [dist_eq_norm]
    dsimp [Qbound]
    linarith
  have hzO : z ∉ O := by
    intro hzO
    rcases mem_iUnion.mp hzO with ⟨a, haz⟩
    have ha0 : d.g a.1 = 0 := a.2.1
    have hazne : z ≠ a.1 := by
      intro hza
      subst z
      exact hgz ha0
    have hlarge := hNlarge a z haz hazne
    rw [hvalue] at hlarge
    exact (not_lt_of_ge hqbound) hlarge
  have hzX : z ∈ X := ⟨hzball, hzO⟩
  have hnormlarge : ¬ ‖z‖ < δ := by
    intro hlt
    have hzsmall : z ∈ Metric.ball (0 : ℂ) δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hlt
    exact (havoid z hzsmall q' hq') hvalue
  exact ⟨hzX, le_of_not_gt hnormlarge⟩

private lemma physicalFiber_locally_in_source {f : ℂ → ℂ}
    (d : NormalizedFunction f) (s q : ℂ) (hs : s ≠ 0)
    (hq : q ≠ (d.multiplicity : ℂ)) (V : Set (ℂ × ℂ)) (hVopen : IsOpen V)
    (hVfiber : physicalFiber d s (q : OnePoint ℂ) ⊆ V) :
    ∃ U W : Set ℂ, IsOpen U ∧ IsOpen W ∧ s ∈ U ∧ q ∈ W ∧
      (∀ s' ∈ U, s' ≠ 0) ∧
      (∀ q' ∈ W, q' ≠ (d.multiplicity : ℂ)) ∧
      ∀ s' ∈ U, ∀ q' ∈ W, physicalFiber d s' (q' : OnePoint ℂ) ⊆ V := by
  let e := reflectedNormalized d
  let A := finiteLogDerivative d
  let B := finiteLogDerivative e
  have hqDiff : q - (d.multiplicity : ℂ) ≠ 0 := sub_ne_zero.mpr hq
  have hqDist : 0 < ‖q - (d.multiplicity : ℂ)‖ := norm_pos_iff.mpr hqDiff
  let r : ℝ := ‖q - (d.multiplicity : ℂ)‖ / 3
  have hr : 0 < r := by dsimp [r]; positivity
  have hsep : 2 * r < ‖q - (d.multiplicity : ℂ)‖ := by
    dsimp [r]
    linarith
  let rs : ℝ := ‖s‖ / 2
  have hsNorm : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hrs : 0 < rs := by dsimp [rs]; positivity
  let U₀ : Set ℂ := Metric.ball s rs
  let W₀ : Set ℂ := Metric.ball q r
  have hsU₀ : s ∈ U₀ := Metric.mem_ball_self hrs
  have hqW₀ : q ∈ W₀ := Metric.mem_ball_self hr
  obtain ⟨δA, hδA, havoidA⟩ := exists_ball_avoiding_value_window d r hr hsep
  obtain ⟨δB, hδB, havoidB⟩ := exists_ball_avoiding_value_window e r hr hsep
  let Sbound : ℝ := ‖s‖ + rs
  let Rz : ℝ := Sbound / δB + 1
  let Rw : ℝ := Sbound / δA + 1
  obtain ⟨Xz, hXzcompact, hXznonzero, hXzmem⟩ :=
    exists_compact_nonvanishing_level_window d r δA havoidA Rz
  obtain ⟨Xw, hXwcompact, hXwnonzero, hXwmem⟩ :=
    exists_compact_nonvanishing_level_window e r δB havoidB Rw
  let D : Set (ℂ × ℂ) := Xz ×ˢ Xw
  have hDcompact : IsCompact D := hXzcompact.prod hXwcompact
  have hDclosed : IsClosed D := hDcompact.isClosed
  have hAcontX : ContinuousOn A Xz := by
    intro z hz
    exact (finiteLogDerivative_differentiableAt d (hXznonzero z hz)).continuousAt.continuousWithinAt
  have hBcontX : ContinuousOn B Xw := by
    intro w hw
    exact (finiteLogDerivative_differentiableAt e (hXwnonzero w hw)).continuousAt.continuousWithinAt
  have hAcomp : ContinuousOn (fun v : ℂ × ℂ => A v.1) D := by
    exact hAcontX.comp continuous_fst.continuousOn (fun _ hv => hv.1)
  have hBcomp : ContinuousOn (fun v : ℂ × ℂ => B v.2) D := by
    exact hBcontX.comp continuous_snd.continuousOn (fun _ hv => hv.2)
  let G : ℂ × ℂ → ℂ := fun v => A v.1 - B v.2
  have hGcont : ContinuousOn G D := by
    exact hAcomp.sub hBcomp
  let C : Set (ℂ × ℂ) := D ∩ G ⁻¹' {0}
  have hCclosed : IsClosed C := by
    change IsClosed (D ∩ G ⁻¹' {0})
    exact hGcont.preimage_isClosed_of_isClosed hDclosed isClosed_singleton
  have hCcompact : IsCompact C := hDcompact.of_isClosed_subset hCclosed inter_subset_left
  let Φ : ℂ × ℂ → ℂ × ℂ := fun v => (v.1 * v.2, A v.1)
  have hprodCont : ContinuousOn (fun v : ℂ × ℂ => v.1 * v.2) D := by
    fun_prop
  have hΦcont : ContinuousOn Φ D := by
    exact hprodCont.prodMk hAcomp
  have hwindow : ∀ s' ∈ U₀, ∀ q' ∈ W₀, ∀ v ∈ physicalFiber d s' (q' : OnePoint ℂ),
      v ∈ D ∧ A v.1 = q' ∧ B v.2 = q' := by
    intro s' hs' q' hq' v hv
    rcases v with ⟨z, w⟩
    rcases hv with ⟨hprod, hzval, hwval⟩
    have hzlevel := (logarithmicValue_eq_coe_iff_finiteLogDerivativeLevelSet d).mp hzval
    have hwlevel := (logarithmicValue_eq_coe_iff_finiteLogDerivativeLevelSet e).mp hwval
    rcases hzlevel with ⟨hAz, hgz⟩
    rcases hwlevel with ⟨hBw, hgw⟩
    have hsDist : dist s' s < rs := by simpa [U₀] using hs'
    have hsBound : ‖s'‖ ≤ Sbound := by
      have htriangle : ‖s'‖ ≤ dist s' s + ‖s‖ := by
        calc
          ‖s'‖ = ‖(s' - s) + s‖ := by congr 1; abel
          _ ≤ ‖s' - s‖ + ‖s‖ := norm_add_le _ _
          _ = dist s' s + ‖s‖ := by rw [dist_eq_norm]
      dsimp [Sbound]
      linarith
    have hzLower : δA ≤ ‖z‖ := by
      apply le_of_not_gt
      intro hlt
      have hzball : z ∈ Metric.ball (0 : ℂ) δA := by
        simpa [Metric.mem_ball, dist_eq_norm] using hlt
      exact (havoidA z hzball q' hq') hAz
    have hwLower : δB ≤ ‖w‖ := by
      apply le_of_not_gt
      intro hlt
      have hwball : w ∈ Metric.ball (0 : ℂ) δB := by
        simpa [Metric.mem_ball, dist_eq_norm] using hlt
      exact (havoidB w hwball q' hq') hBw
    have hnormProd : ‖z‖ * ‖w‖ = ‖s'‖ := by rw [← norm_mul, hprod]
    have hzUpper : ‖z‖ ≤ Rz := by
      have hmul : ‖z‖ * δB ≤ ‖s'‖ := by
        calc
          ‖z‖ * δB ≤ ‖z‖ * ‖w‖ := mul_le_mul_of_nonneg_left hwLower (norm_nonneg _)
          _ = ‖s'‖ := hnormProd
      have hdiv := (le_div_iff₀ hδB).2 hmul
      have hdivBound : ‖s'‖ / δB ≤ (‖s‖ + rs) / δB := by
        rw [div_le_div_iff₀ hδB hδB]
        exact mul_le_mul_of_nonneg_right hsBound hδB.le
      calc
        ‖z‖ ≤ ‖s'‖ / δB := hdiv
        _ ≤ (‖s‖ + rs) / δB := hdivBound
        _ ≤ Rz := by dsimp [Rz, Sbound]; linarith
    have hwUpper : ‖w‖ ≤ Rw := by
      have hmul : ‖w‖ * δA ≤ ‖s'‖ := by
        calc
          ‖w‖ * δA ≤ ‖w‖ * ‖z‖ := mul_le_mul_of_nonneg_left hzLower (norm_nonneg _)
          _ = ‖s'‖ := by rw [mul_comm, hnormProd]
      have hdiv := (le_div_iff₀ hδA).2 hmul
      have hdivBound : ‖s'‖ / δA ≤ (‖s‖ + rs) / δA := by
        rw [div_le_div_iff₀ hδA hδA]
        exact mul_le_mul_of_nonneg_right hsBound hδA.le
      calc
        ‖w‖ ≤ ‖s'‖ / δA := hdiv
        _ ≤ (‖s‖ + rs) / δA := hdivBound
        _ ≤ Rw := by dsimp [Rw, Sbound]; linarith
    obtain ⟨hzX, _⟩ := hXzmem z q' hzUpper hgz hq' hAz
    obtain ⟨hwX, _⟩ := hXwmem w q' hwUpper hgw hq' hBw
    exact ⟨⟨hzX, hwX⟩, hAz, hBw⟩
  let Bad : Set (ℂ × ℂ) := C \ V
  have hBadclosed : IsClosed Bad := by
    change IsClosed (C ∩ Vᶜ)
    exact hCclosed.inter (isClosed_compl_iff.mpr hVopen)
  have hBadcompact : IsCompact Bad :=
    hDcompact.of_isClosed_subset hBadclosed (by
      intro v hv
      exact hv.1.1)
  have hΦBad : ContinuousOn Φ Bad :=
    hΦcont.mono (by intro v hv; exact hv.1.1)
  have hΦBadCompact : IsCompact (Φ '' Bad) := hBadcompact.image_of_continuousOn hΦBad
  have hcenterNot : (s, q) ∉ Φ '' Bad := by
    rintro ⟨v, hv, hΦv⟩
    rcases hv with ⟨hvC, hvNotV⟩
    have hvD : v ∈ D := hvC.1
    have hGzero : G v = 0 := by
      change v ∈ D ∧ G v = 0 at hvC
      exact hvC.2
    have hΦeq : v.1 * v.2 = s ∧ A v.1 = q := by simpa [Φ] using hΦv
    have hBq : B v.2 = q := by
      have hbal : A v.1 = B v.2 := sub_eq_zero.mp hGzero
      exact hbal.symm.trans hΦeq.2
    have hznonzero : d.g v.1 ≠ 0 := hXznonzero v.1 hvD.1
    have hwnonzero : e.g v.2 ≠ 0 := hXwnonzero v.2 hvD.2
    have hzlog : logarithmicValue d.multiplicity d.g v.1 = (q : OnePoint ℂ) := by
      rw [logarithmicValue_eq_coe_finiteLogDerivative d hznonzero]
      exact congrArg (fun x : ℂ => (x : OnePoint ℂ)) hΦeq.2
    have hwlog : logarithmicValue d.multiplicity (reflected d.g) v.2 = (q : OnePoint ℂ) := by
      change logarithmicValue e.multiplicity e.g v.2 = (q : OnePoint ℂ)
      rw [logarithmicValue_eq_coe_finiteLogDerivative e hwnonzero]
      exact congrArg (fun x : ℂ => (x : OnePoint ℂ)) hBq
    have hvfiber : v ∈ physicalFiber d s (q : OnePoint ℂ) :=
      ⟨hΦeq.1, hzlog, hwlog⟩
    exact hvNotV (hVfiber hvfiber)
  have hcomplementNhds : (Φ '' Bad)ᶜ ∈ 𝓝 (s, q) :=
    hΦBadCompact.isClosed.isOpen_compl.mem_nhds hcenterNot
  obtain ⟨U, W, hUopen, hsU, hWopen, hqW, hUW⟩ :=
    mem_nhds_prod_iff'.mp hcomplementNhds
  let U' : Set ℂ := U ∩ U₀
  let W' : Set ℂ := W ∩ W₀
  have hU'open : IsOpen U' := by
    exact hUopen.inter (by dsimp [U₀]; exact Metric.isOpen_ball)
  have hW'open : IsOpen W' := by
    exact hWopen.inter (by dsimp [W₀]; exact Metric.isOpen_ball)
  have hsU' : s ∈ U' := ⟨hsU, hsU₀⟩
  have hqW' : q ∈ W' := ⟨hqW, hqW₀⟩
  have hU'nonzero : ∀ s' ∈ U', s' ≠ 0 := by
    intro s' hs' hzero
    have hdist : dist s 0 < rs := by
      simpa [hzero, U₀, Metric.mem_ball, dist_comm] using hs'.2
    dsimp [rs] at hdist
    have : dist s 0 = ‖s‖ := by rw [dist_eq_norm]; simp
    rw [this] at hdist
    linarith
  have hW'neMultiplicity : ∀ q' ∈ W', q' ≠ (d.multiplicity : ℂ) := by
    intro q' hq' heq
    have hdist : dist q (d.multiplicity : ℂ) < r := by
      simpa [heq, W₀, Metric.mem_ball, dist_comm] using hq'.2
    dsimp [r] at hdist
    have hdist' : dist q (d.multiplicity : ℂ) = ‖q - (d.multiplicity : ℂ)‖ := dist_eq_norm _ _
    rw [hdist'] at hdist
    linarith [hqDist]
  have hU'W'sub : U' ×ˢ W' ⊆ (Φ '' Bad)ᶜ := by
    intro v hv
    exact hUW ⟨hv.1.1, hv.2.1⟩
  refine ⟨U', W', hU'open, hW'open, hsU', hqW', hU'nonzero, hW'neMultiplicity, ?_⟩
  intro s' hs' q' hq' v hv
  have hcoords := hwindow s' hs'.2 q' hq'.2 v hv
  have hvC : v ∈ C := by
    refine ⟨hcoords.1, ?_⟩
    change A v.1 - B v.2 = 0
    rw [hcoords.2.1, hcoords.2.2]
    ring
  by_contra hvV
  have hvBad : v ∈ Bad := ⟨hvC, hvV⟩
  have hΦeq : Φ v = (s', q') := by
    rcases hv with ⟨hprod, _, _⟩
    exact Prod.ext hprod hcoords.2.1
  exact (hU'W'sub ⟨hs', hq'⟩) ⟨v, hvBad, hΦeq⟩

private lemma physicalFiber_countable_of_value_ne_multiplicity {f : ℂ → ℂ}
    (d : NormalizedFunction f) (s q : ℂ) (hq : q ≠ (d.multiplicity : ℂ)) :
    (physicalFiber d s (q : OnePoint ℂ)).Countable := by
  have hleft := finiteLogDerivativeLevelSet_countable d hq
  have hright := finiteLogDerivativeLevelSet_countable (reflectedNormalized d) hq
  have hprod : (finiteLogDerivativeLevelSet d q ×ˢ
      finiteLogDerivativeLevelSet (reflectedNormalized d) q).Countable := hleft.prod hright
  apply hprod.mono
  rintro ⟨z, w⟩ ⟨_, hz, hw⟩
  change z ∈ finiteLogDerivativeLevelSet d q ∧
    w ∈ finiteLogDerivativeLevelSet (reflectedNormalized d) q
  · exact ⟨(logarithmicValue_eq_coe_iff_finiteLogDerivativeLevelSet d).mp hz,
      (logarithmicValue_eq_coe_iff_finiteLogDerivativeLevelSet (reflectedNormalized d)).mp hw⟩

private noncomputable def criticalFiberProductsAt {f : ℂ → ℂ}
    (d : NormalizedFunction f) (q : ℂ) : Set ℂ :=
  (fun v : ℂ × ℂ => v.1 * v.2) ''
    (finiteLogDerivativeLevelSet d q ×ˢ finiteLogDerivativeLevelSet (reflectedNormalized d) q)

private noncomputable def criticalFiniteProducts {f : ℂ → ℂ}
    (d : NormalizedFunction f) : Set ℂ :=
  ⋃ q ∈ commonFiniteCriticalValues d \ {(d.multiplicity : ℂ)},
    criticalFiberProductsAt d q

private lemma criticalFiniteProducts_countable {f : ℂ → ℂ}
    (d : NormalizedFunction f) : (criticalFiniteProducts d).Countable := by
  have hvalues :
      (commonFiniteCriticalValues d \ {(d.multiplicity : ℂ)}).Countable :=
    (commonFiniteCriticalValues_countable d).mono (by
      intro q hq
      exact hq.1)
  apply hvalues.biUnion
  intro q hq
  have hqne : q ≠ (d.multiplicity : ℂ) := by
    intro heq
    apply hq.2
    simpa [heq]
  simpa [criticalFiberProductsAt] using
    ((finiteLogDerivativeLevelSet_countable d hqne).prod
      (finiteLogDerivativeLevelSet_countable (reflectedNormalized d) hqne)).image
      (fun v : ℂ × ℂ => v.1 * v.2)

private lemma finiteLogDerivativeLevelNumerator_eq_zero_of_mem_levelSet {f : ℂ → ℂ}
    (d : NormalizedFunction f) {q z : ℂ}
    (hz : z ∈ finiteLogDerivativeLevelSet d q) :
    finiteLogDerivativeLevelNumerator d q z = 0 := by
  rcases hz with ⟨hval, hgz⟩
  have hratio : z * deriv d.g z / d.g z = q - (d.multiplicity : ℂ) := by
    dsimp [finiteLogDerivative] at hval
    linear_combination hval
  have hmul := (div_eq_iff hgz).mp hratio
  dsimp [finiteLogDerivativeLevelNumerator]
  rw [hmul]
  ring

private lemma physicalFiber_finite_of_value_ne_multiplicity {f : ℂ → ℂ}
    (d : NormalizedFunction f) (s q : ℂ) (hs : s ≠ 0)
    (hq : q ≠ (d.multiplicity : ℂ)) :
    (physicalFiber d s (q : OnePoint ℂ)).Finite := by
  obtain ⟨δA, hδA, hAavoid⟩ := exists_ball_avoiding_level_value d hq
  obtain ⟨δB, hδB, hBavoid⟩ :=
    exists_ball_avoiding_level_value (reflectedNormalized d) hq
  let M : ℝ := ‖s‖ / δB + 1
  let K : Set ℂ :=
    Metric.closedBall (0 : ℂ) M ∩ (Metric.ball (0 : ℂ) δA)ᶜ
  have hKcompact : IsCompact K := by
    exact (isCompact_closedBall (0 : ℂ) M).inter_right
      (isClosed_compl_iff.mpr Metric.isOpen_ball)
  let T : Set ℂ := K ∩ {z | finiteLogDerivativeLevelNumerator d q z = 0}
  have hTdiscrete : IsDiscrete T := by
    have hzeros := zeroSet_isDiscrete_of_entire_nonzero
      (finiteLogDerivativeLevelNumerator_differentiable d q)
      (finiteLogDerivativeLevelNumerator_not_zero d hq)
    rw [isDiscrete_iff_forall_mem_exists_isOpen] at hzeros ⊢
    intro z hz
    obtain ⟨U, hUopen, hUeq⟩ := hzeros z hz.2
    refine ⟨U, hUopen, ?_⟩
    ext w
    constructor
    · rintro ⟨hwU, hwT⟩
      have hmem : w ∈ U ∩ {z | finiteLogDerivativeLevelNumerator d q z = 0} :=
        ⟨hwU, hwT.2⟩
      rw [hUeq] at hmem
      simpa using hmem
    · intro hw
      have hwz : w = z := by simpa using hw
      subst w
      have hzSingle : z ∈ ({z} : Set ℂ) := by simp
      rw [← hUeq] at hzSingle
      exact ⟨hzSingle.1, hz⟩
  have hzerosClosed : IsClosed {z | finiteLogDerivativeLevelNumerator d q z = 0} :=
    isClosed_eq (finiteLogDerivativeLevelNumerator_differentiable d q).continuous continuous_const
  have hTcompact : IsCompact T := by
    exact hKcompact.inter_right hzerosClosed
  have hTfinite : T.Finite := hTcompact.finite hTdiscrete
  let Z : Set ℂ := Prod.fst '' physicalFiber d s (q : OnePoint ℂ)
  have hZsubset : Z ⊆ T := by
    rintro x ⟨⟨z, w⟩, hv, rfl⟩
    rcases hv with ⟨hprod, hzval, hwval⟩
    have hzlevel : z ∈ finiteLogDerivativeLevelSet d q :=
      (logarithmicValue_eq_coe_iff_finiteLogDerivativeLevelSet d).mp hzval
    have hwlevel : w ∈ finiteLogDerivativeLevelSet (reflectedNormalized d) q :=
      (logarithmicValue_eq_coe_iff_finiteLogDerivativeLevelSet (reflectedNormalized d)).mp hwval
    have hznot : z ∉ Metric.ball (0 : ℂ) δA := by
      intro hzball
      exact (hAavoid z hzball) hzlevel.1
    have hwnot : w ∉ Metric.ball (0 : ℂ) δB := by
      intro hwball
      exact (hBavoid w hwball) hwlevel.1
    have hzlower : δA ≤ ‖z‖ := by
      apply le_of_not_gt
      intro hlt
      apply hznot
      simpa [Metric.mem_ball, dist_eq_norm] using hlt
    have hwlower : δB ≤ ‖w‖ := by
      apply le_of_not_gt
      intro hlt
      apply hwnot
      simpa [Metric.mem_ball, dist_eq_norm] using hlt
    have hnormProd : ‖z‖ * ‖w‖ = ‖s‖ := by
      rw [← norm_mul, hprod]
    have hmulBound : ‖z‖ * δB ≤ ‖s‖ := by
      calc
        ‖z‖ * δB ≤ ‖z‖ * ‖w‖ := mul_le_mul_of_nonneg_left hwlower (norm_nonneg _)
        _ = ‖s‖ := hnormProd
    have hzupper : ‖z‖ ≤ M := by
      have hdiv := (le_div_iff₀ hδB).2 hmulBound
      dsimp [M]
      linarith
    change z ∈ K ∩ {z | finiteLogDerivativeLevelNumerator d q z = 0}
    constructor
    · constructor
      · simpa [Metric.mem_closedBall, dist_eq_norm] using hzupper
      · simpa [Metric.mem_ball, dist_eq_norm] using hzlower
    · exact finiteLogDerivativeLevelNumerator_eq_zero_of_mem_levelSet d hzlevel
  have hZfinite : Z.Finite := hTfinite.subset hZsubset
  have hmaps : MapsTo Prod.fst (physicalFiber d s (q : OnePoint ℂ)) Z := by
    intro v hv
    exact ⟨v, hv, rfl⟩
  have hinj : InjOn Prod.fst (physicalFiber d s (q : OnePoint ℂ)) := by
    intro v hv v' hv' hfirst
    rcases v with ⟨z, w⟩
    rcases v' with ⟨z', w'⟩
    change z = z' at hfirst
    subst z'
    rcases hv with ⟨hprod, _, _⟩
    rcases hv' with ⟨hprod', _, _⟩
    change z * w = s at hprod
    change z * w' = s at hprod'
    have hz : z ≠ 0 := by
      intro hz0
      apply hs
      rw [← hprod, hz0]
      simp
    have hww : w = w' := mul_left_cancel₀ hz (hprod.trans hprod'.symm)
    subst w'
    rfl
  exact Set.Finite.of_injOn hmaps hinj hZfinite

private structure InverseChart (A : ℂ → ℂ) (center : ℂ) where
  U : Set ℂ
  W : Set ℂ
  ψ : ℂ → ℂ
  isOpen_U : IsOpen U
  isOpen_W : IsOpen W
  center_mem : center ∈ U
  value_mem : A center ∈ W
  mapsToFunction : MapsTo A U W
  mapsTo : MapsTo ψ W U
  leftInverse : ∀ z ∈ U, ψ (A z) = z
  rightInverse : ∀ q ∈ W, A (ψ q) = q
  differentiable : DifferentiableOn ℂ ψ W

private def forwardRegularDomain {f : ℂ → ℂ} (d : NormalizedFunction f) : Set ℂ :=
  {z | d.g z ≠ 0 ∧ deriv (finiteLogDerivative d) z ≠ 0}

private def reflectedRegularDomain {f : ℂ → ℂ} (d : NormalizedFunction f) : Set ℂ :=
  {z | reflected d.g z ≠ 0 ∧
    deriv (finiteLogDerivative (reflectedNormalized d)) z ≠ 0}

private noncomputable def forwardInverseChartAt {f : ℂ → ℂ} (d : NormalizedFunction f)
    (z : {z // z ∈ forwardRegularDomain d}) :
    InverseChart (finiteLogDerivative d) z.1 := by
  classical
  have hExists : ∃ c : InverseChart (finiteLogDerivative d) z.1, True := by
    obtain ⟨U, W, ψ, hU, hW, hz, hq, hAmap, hmaps, hleft, hright, hdiff⟩ :=
      finiteLogDerivative_localInverse_chart d z.2.1 z.2.2
    exact ⟨⟨U, W, ψ, hU, hW, hz, hq, hAmap, hmaps, hleft, hright, hdiff⟩, trivial⟩
  exact Classical.choose hExists

private noncomputable def reflectedInverseChartAt {f : ℂ → ℂ}
    (d : NormalizedFunction f)
    (z : {z // z ∈ reflectedRegularDomain d}) :
    InverseChart (finiteLogDerivative (reflectedNormalized d)) z.1 := by
  classical
  have hExists : ∃ c : InverseChart (finiteLogDerivative (reflectedNormalized d)) z.1, True := by
    obtain ⟨U, W, ψ, hU, hW, hz, hq, hAmap, hmaps, hleft, hright, hdiff⟩ :=
      finiteLogDerivative_localInverse_chart (reflectedNormalized d) z.2.1 z.2.2
    exact ⟨⟨U, W, ψ, hU, hW, hz, hq, hAmap, hmaps, hleft, hright, hdiff⟩, trivial⟩
  exact Classical.choose hExists

private lemma countable_forward_inverse_chart_cover {f : ℂ → ℂ}
    (d : NormalizedFunction f) :
    ∃ C : Set {z // z ∈ forwardRegularDomain d}, C.Countable ∧
      forwardRegularDomain d ⊆ ⋃ z ∈ C, (forwardInverseChartAt d z).U := by
  have hL : IsLindelof (forwardRegularDomain d) :=
    isLindelof_iff_lindelofSpace.mpr inferInstance
  obtain ⟨C, hcount, hcover⟩ := hL.elim_countable_subcover
    (fun z => (forwardInverseChartAt d z).U)
    (fun z => (forwardInverseChartAt d z).isOpen_U)
    (by
      intro z hz
      exact mem_iUnion.2 ⟨⟨z, hz⟩, (forwardInverseChartAt d ⟨z, hz⟩).center_mem⟩)
  exact ⟨C, hcount, hcover⟩

private lemma countable_reflected_inverse_chart_cover {f : ℂ → ℂ}
    (d : NormalizedFunction f) :
    ∃ C : Set {z // z ∈ reflectedRegularDomain d}, C.Countable ∧
      reflectedRegularDomain d ⊆ ⋃ z ∈ C, (reflectedInverseChartAt d z).U := by
  have hL : IsLindelof (reflectedRegularDomain d) :=
    isLindelof_iff_lindelofSpace.mpr inferInstance
  obtain ⟨C, hcount, hcover⟩ := hL.elim_countable_subcover
    (fun z => (reflectedInverseChartAt d z).U)
    (fun z => (reflectedInverseChartAt d z).isOpen_U)
    (by
      intro z hz
      exact mem_iUnion.2 ⟨⟨z, hz⟩, (reflectedInverseChartAt d ⟨z, hz⟩).center_mem⟩)
  exact ⟨C, hcount, hcover⟩

private noncomputable def forwardChartCenters {f : ℂ → ℂ} (d : NormalizedFunction f) :
    Set {z // z ∈ forwardRegularDomain d} :=
  Classical.choose (countable_forward_inverse_chart_cover d)

private lemma forwardChartCenters_countable {f : ℂ → ℂ} (d : NormalizedFunction f) :
    (forwardChartCenters d).Countable := (Classical.choose_spec
      (countable_forward_inverse_chart_cover d)).1

private lemma forwardChartCenters_cover {f : ℂ → ℂ} (d : NormalizedFunction f) :
    forwardRegularDomain d ⊆
      ⋃ z ∈ forwardChartCenters d, (forwardInverseChartAt d z).U :=
  (Classical.choose_spec (countable_forward_inverse_chart_cover d)).2

private noncomputable def reflectedChartCenters {f : ℂ → ℂ}
    (d : NormalizedFunction f) : Set {z // z ∈ reflectedRegularDomain d} :=
  Classical.choose (countable_reflected_inverse_chart_cover d)

private lemma reflectedChartCenters_countable {f : ℂ → ℂ} (d : NormalizedFunction f) :
    (reflectedChartCenters d).Countable := (Classical.choose_spec
      (countable_reflected_inverse_chart_cover d)).1

private lemma reflectedChartCenters_cover {f : ℂ → ℂ} (d : NormalizedFunction f) :
    reflectedRegularDomain d ⊆
      ⋃ z ∈ reflectedChartCenters d, (reflectedInverseChartAt d z).U :=
  (Classical.choose_spec (countable_reflected_inverse_chart_cover d)).2

private noncomputable def productChartDomain {f : ℂ → ℂ} (d : NormalizedFunction f)
    (i : {z // z ∈ forwardRegularDomain d} × {z // z ∈ reflectedRegularDomain d}) : Set ℂ :=
  (forwardInverseChartAt d i.1).W ∩ (reflectedInverseChartAt d i.2).W

private noncomputable def productChartValue {f : ℂ → ℂ} (d : NormalizedFunction f)
    (i : {z // z ∈ forwardRegularDomain d} × {z // z ∈ reflectedRegularDomain d})
    (q : ℂ) : ℂ :=
  (forwardInverseChartAt d i.1).ψ q * (reflectedInverseChartAt d i.2).ψ q

private lemma exists_selected_product_chart_at_fiber_point {f : ℂ → ℂ}
    (d : NormalizedFunction f) (s q : ℂ)
    (hqnot : q ∉ commonFiniteCriticalValues d) (v : ℂ × ℂ)
    (hv : v ∈ physicalFiber d s (q : OnePoint ℂ)) :
    ∃ i : {z // z ∈ forwardRegularDomain d} × {z // z ∈ reflectedRegularDomain d},
      i.1 ∈ forwardChartCenters d ∧ i.2 ∈ reflectedChartCenters d ∧
      v.1 ∈ (forwardInverseChartAt d i.1).U ∧
      v.2 ∈ (reflectedInverseChartAt d i.2).U ∧ q ∈ productChartDomain d i ∧
      productChartValue d i q = s := by
  rcases hv with ⟨hprod, hzval, hwval⟩
  have hzlevel := (logarithmicValue_eq_coe_iff_finiteLogDerivativeLevelSet d).mp hzval
  have hwlevel := (logarithmicValue_eq_coe_iff_finiteLogDerivativeLevelSet
    (reflectedNormalized d)).mp hwval
  rcases hzlevel with ⟨hAq, hgz⟩
  rcases hwlevel with ⟨hBq, hgw⟩
  have hAnot : finiteLogDerivative d v.1 ∉ commonFiniteCriticalValues d := by
    intro hmem
    exact hqnot (by simpa [hAq] using hmem)
  have hBnot : finiteLogDerivative (reflectedNormalized d) v.2 ∉
      commonFiniteCriticalValues d := by
    intro hmem
    exact hqnot (by simpa [hBq] using hmem)
  have hAderiv := finiteLogDerivative_deriv_ne_zero_of_not_common_critical d hgz hAnot
  have hBderiv := reflectedLogDerivative_deriv_ne_zero_of_not_common_critical d hgw hBnot
  let zReg : {z // z ∈ forwardRegularDomain d} := ⟨v.1, hgz, hAderiv⟩
  let wReg : {z // z ∈ reflectedRegularDomain d} := ⟨v.2, hgw, hBderiv⟩
  have hzcover := forwardChartCenters_cover d zReg.2
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hzcover
  obtain ⟨hiCenter, hiSource⟩ := Set.mem_iUnion.mp hi
  have hwcover := reflectedChartCenters_cover d wReg.2
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hwcover
  obtain ⟨hjCenter, hjSource⟩ := Set.mem_iUnion.mp hj
  let ij : {z // z ∈ forwardRegularDomain d} × {z // z ∈ reflectedRegularDomain d} :=
    (i, j)
  have hiSource' : v.1 ∈ (forwardInverseChartAt d i).U := by
    simpa [zReg] using hiSource
  have hjSource' : v.2 ∈ (reflectedInverseChartAt d j).U := by
    simpa [wReg] using hjSource
  have hqA : q ∈ (forwardInverseChartAt d i).W := by
    have := (forwardInverseChartAt d i).mapsToFunction hiSource'
    simpa [hAq] using this
  have hqB : q ∈ (reflectedInverseChartAt d j).W := by
    have := (reflectedInverseChartAt d j).mapsToFunction hjSource'
    simpa [hBq] using this
  have hψA : (forwardInverseChartAt d i).ψ q = v.1 := by
    have h := (forwardInverseChartAt d i).leftInverse v.1 hiSource'
    rw [hAq] at h
    exact h
  have hψB : (reflectedInverseChartAt d j).ψ q = v.2 := by
    have h := (reflectedInverseChartAt d j).leftInverse v.2 hjSource'
    rw [hBq] at h
    exact h
  refine ⟨ij, hiCenter, hjCenter, hiSource', hjSource', ⟨hqA, hqB⟩, ?_⟩
  simp [productChartValue, ij, hψA, hψB, hprod]

private noncomputable def productChartOverlap {f : ℂ → ℂ} (d : NormalizedFunction f)
    (i j : {z // z ∈ forwardRegularDomain d} ×
      {z // z ∈ reflectedRegularDomain d}) : Set ℂ :=
  productChartDomain d i ∩ productChartDomain d j

private noncomputable def productChartDifference {f : ℂ → ℂ} (d : NormalizedFunction f)
    (i j : {z // z ∈ forwardRegularDomain d} ×
      {z // z ∈ reflectedRegularDomain d}) (q : ℂ) : ℂ :=
  productChartValue d i q - productChartValue d j q

private lemma productChartValue_differentiableOn {f : ℂ → ℂ}
    (d : NormalizedFunction f)
    (i : {z // z ∈ forwardRegularDomain d} × {z // z ∈ reflectedRegularDomain d}) :
    DifferentiableOn ℂ (productChartValue d i) (productChartDomain d i) := by
  exact (forwardInverseChartAt d i.1).differentiable.mono inter_subset_left |>.mul
    ((reflectedInverseChartAt d i.2).differentiable.mono inter_subset_right)

private lemma productChartDifference_analyticOnNhd {f : ℂ → ℂ}
    (d : NormalizedFunction f)
    (i j : {z // z ∈ forwardRegularDomain d} × {z // z ∈ reflectedRegularDomain d}) :
    AnalyticOnNhd ℂ (productChartDifference d i j) (productChartOverlap d i j) := by
  have hi := (productChartValue_differentiableOn d i).mono (by
    intro q hq
    change q ∈ productChartDomain d i ∩ productChartDomain d j at hq
    exact hq.1)
  have hj := (productChartValue_differentiableOn d j).mono (by
    intro q hq
    change q ∈ productChartDomain d i ∩ productChartDomain d j at hq
    exact hq.2)
  have hdiff : DifferentiableOn ℂ (productChartDifference d i j)
      (productChartOverlap d i j) := by
    exact hi.sub hj
  have hopen : IsOpen (productChartOverlap d i j) := by
    exact ((forwardInverseChartAt d i.1).isOpen_W.inter
      (reflectedInverseChartAt d i.2).isOpen_W).inter
        ((forwardInverseChartAt d j.1).isOpen_W.inter
          (reflectedInverseChartAt d j.2).isOpen_W)
  exact hdiff.analyticOnNhd hopen

private noncomputable def productBranchCrossings {f : ℂ → ℂ}
    (d : NormalizedFunction f)
    (i j : {z // z ∈ forwardRegularDomain d} × {z // z ∈ reflectedRegularDomain d}) :
    Set ℂ := isolatedZerosIn (productChartOverlap d i j) (productChartDifference d i j)

private lemma productBranchCrossings_countable {f : ℂ → ℂ}
    (d : NormalizedFunction f)
    (i j : {z // z ∈ forwardRegularDomain d} × {z // z ∈ reflectedRegularDomain d}) :
    (productBranchCrossings d i j).Countable := by
  exact isolatedZerosIn_countable _ _ (productChartDifference_analyticOnNhd d i j)

private noncomputable def productChartCenters {f : ℂ → ℂ}
    (d : NormalizedFunction f) :
    Set ({z // z ∈ forwardRegularDomain d} × {z // z ∈ reflectedRegularDomain d}) :=
  forwardChartCenters d ×ˢ reflectedChartCenters d

private lemma productChartCenters_countable {f : ℂ → ℂ}
    (d : NormalizedFunction f) : (productChartCenters d).Countable :=
  (forwardChartCenters_countable d).prod (reflectedChartCenters_countable d)

private noncomputable def productBranchCrossingProductsAt {f : ℂ → ℂ}
    (d : NormalizedFunction f)
    (i j : {z // z ∈ forwardRegularDomain d} × {z // z ∈ reflectedRegularDomain d}) :
    Set ℂ := (productChartValue d i) '' productBranchCrossings d i j

private noncomputable def productBranchCrossingProducts {f : ℂ → ℂ}
    (d : NormalizedFunction f) : Set ℂ :=
  ⋃ i ∈ productChartCenters d, ⋃ j ∈ productChartCenters d,
    productBranchCrossingProductsAt d i j

private lemma productBranchCrossingProducts_countable {f : ℂ → ℂ}
    (d : NormalizedFunction f) : (productBranchCrossingProducts d).Countable := by
  apply (productChartCenters_countable d).biUnion
  intro i hi
  apply (productChartCenters_countable d).biUnion
  intro j hj
  exact (productBranchCrossings_countable d i j).image (productChartValue d i)

private lemma exists_neighborhood_product_branches_equal {f : ℂ → ℂ}
    (d : NormalizedFunction f) (s q : ℂ)
    (hnot : s ∉ productBranchCrossingProducts d)
    (i j : {z // z ∈ forwardRegularDomain d} × {z // z ∈ reflectedRegularDomain d})
    (hi : i ∈ productChartCenters d) (hj : j ∈ productChartCenters d)
    (hq : q ∈ productChartOverlap d i j)
    (hpi : productChartValue d i q = s) (hpj : productChartValue d j q = s) :
    ∃ W : Set ℂ, IsOpen W ∧ q ∈ W ∧
      ∀ q' ∈ W, productChartValue d i q' = productChartValue d j q' := by
  have hnotZeros : q ∉ productBranchCrossings d i j := by
    intro hmem
    have hAt : s ∈ productBranchCrossingProductsAt d i j := by
      rw [← hpi]
      exact ⟨q, hmem, rfl⟩
    have hglobal : s ∈ productBranchCrossingProducts d := by
      refine Set.mem_iUnion.2 ⟨i, ?_⟩
      refine Set.mem_iUnion.2 ⟨hi, ?_⟩
      refine Set.mem_iUnion.2 ⟨j, ?_⟩
      exact Set.mem_iUnion.2 ⟨hj, hAt⟩
    exact hnot hglobal
  have hdiffzero : productChartDifference d i j q = 0 := by
    simp [productChartDifference, hpi, hpj]
  have hevent : ∀ᶠ q' : ℂ in 𝓝 q,
      productChartDifference d i j q' = 0 := by
    by_contra h
    apply hnotZeros
    exact ⟨hq, hdiffzero, h⟩
  obtain ⟨W, hWsub, hWopen, hqW⟩ := mem_nhds_iff.mp hevent
  refine ⟨W, hWopen, hqW, ?_⟩
  intro q' hq'
  exact sub_eq_zero.mp (hWsub hq')

private lemma regularTarget_of_product_not_exceptional {f : ℂ → ℂ}
    (d : NormalizedFunction f) (s q : ℂ) (hs : s ≠ 0)
    (hq : q ≠ (d.multiplicity : ℂ))
    (hqnot : q ∉ commonFiniteCriticalValues d)
    (hcross : s ∉ productBranchCrossingProducts d)
    (hfiber : (physicalFiber d s (q : OnePoint ℂ)).Nonempty) :
    RegularTarget d s q := by
  classical
  let e := reflectedNormalized d
  let A := finiteLogDerivative d
  let B := finiteLogDerivative e
  let FiberSet : Set (ℂ × ℂ) := physicalFiber d s (q : OnePoint ℂ)
  have hFiberFinite : FiberSet.Finite := by
    exact physicalFiber_finite_of_value_ne_multiplicity d s q hs hq
  let FiberPoint := {v // v ∈ FiberSet}
  letI : Finite FiberPoint := finite_coe_iff.mpr hFiberFinite
  letI : Fintype FiberPoint := Fintype.ofFinite FiberPoint
  rcases hfiber with ⟨v₀, hv₀⟩
  let p₀ : FiberPoint := ⟨v₀, hv₀⟩
  let pick : FiberPoint →
      {z // z ∈ forwardRegularDomain d} × {z // z ∈ reflectedRegularDomain d} :=
    fun p => Classical.choose
      (exists_selected_product_chart_at_fiber_point d s q hqnot p.1 p.2)
  have hpick (p : FiberPoint) :=
    Classical.choose_spec (exists_selected_product_chart_at_fiber_point d s q hqnot p.1 p.2)
  let I : Finset
      ({z // z ∈ forwardRegularDomain d} × {z // z ∈ reflectedRegularDomain d}) :=
    Finset.univ.image pick
  let i₀ := pick p₀
  have hi₀ : i₀ ∈ I := Finset.mem_image.mpr ⟨p₀, Finset.mem_univ _, rfl⟩
  obtain ⟨hi₀F, hi₀R, hi₀z, hi₀w, hqdom₀, hp₀q⟩ := hpick p₀
  let V : Set (ℂ × ℂ) :=
    ⋃ i ∈ (I : Set ({z // z ∈ forwardRegularDomain d} ×
      {z // z ∈ reflectedRegularDomain d})),
        (forwardInverseChartAt d i.1).U ×ˢ (reflectedInverseChartAt d i.2).U
  have hVopen : IsOpen V := by
    exact isOpen_biUnion (fun i hi =>
      (forwardInverseChartAt d i.1).isOpen_U.prod
        (reflectedInverseChartAt d i.2).isOpen_U)
  have hVfiber : FiberSet ⊆ V := by
    intro v hv
    let p : FiberPoint := ⟨v, hv⟩
    let i := pick p
    obtain ⟨_, _, hzU, hwU, _, _⟩ := hpick p
    have hi : i ∈ I := Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
    exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨hi, ⟨hzU, hwU⟩⟩⟩
  obtain ⟨Ubase, Wbase, hUbaseOpen, hWbaseOpen, hsUbase, hqWbase,
      hUbaseNonzero, hWbaseNeMultiplicity, hproper⟩ :=
    physicalFiber_locally_in_source d s q hs hq V hVopen hVfiber
  have hEqExists (i : {z // z ∈ forwardRegularDomain d} ×
      {z // z ∈ reflectedRegularDomain d}) (hi : i ∈ (I : Set _)) :
      ∃ N : Set ℂ, IsOpen N ∧ q ∈ N ∧
        ∀ q' ∈ N, productChartValue d i q' = productChartValue d i₀ q' := by
    have hi' : i ∈ I := by simpa using hi
    rcases Finset.mem_image.mp hi' with ⟨p, hp, rfl⟩
    obtain ⟨hiF, hiR, _, _, hqdom, hpiq⟩ := hpick p
    have hipair : pick p ∈ productChartCenters d := ⟨hiF, hiR⟩
    have hi₀pair : i₀ ∈ productChartCenters d := ⟨hi₀F, hi₀R⟩
    exact exists_neighborhood_product_branches_equal d s q hcross (pick p) i₀
      hipair hi₀pair ⟨hqdom, hqdom₀⟩ hpiq hp₀q
  choose N hNopen hNq hNeq using hEqExists
  let Index := {i : {z // z ∈ forwardRegularDomain d} ×
      {z // z ∈ reflectedRegularDomain d} // i ∈ (I : Set _)}
  letI : Finite Index := finite_coe_iff.mpr I.finite_toSet
  letI : Fintype Index := Fintype.ofFinite Index
  let Wbranches : Set ℂ := ⋂ k : Index, N k.1 k.2
  have hWbranchesOpen : IsOpen Wbranches :=
    isOpen_iInter_of_finite fun k => hNopen k.1 k.2
  have hqWbranches : q ∈ Wbranches :=
    Set.mem_iInter.mpr fun k => hNq k.1 k.2
  have hbranchEq (i : {z // z ∈ forwardRegularDomain d} ×
      {z // z ∈ reflectedRegularDomain d}) (hi : i ∈ (I : Set _))
      (q' : ℂ) (hq' : q' ∈ Wbranches) :
      productChartValue d i q' = productChartValue d i₀ q' :=
    hNeq i hi q' (Set.mem_iInter.mp hq' ⟨i, hi⟩)
  have hbaseDomainOpen : IsOpen (productChartDomain d i₀) := by
    exact (forwardInverseChartAt d i₀.1).isOpen_W.inter
      (reflectedInverseChartAt d i₀.2).isOpen_W
  have hbaseValueCont : ContinuousOn (productChartValue d i₀) (productChartDomain d i₀) :=
    (productChartValue_differentiableOn d i₀).continuousOn
  let Wimage : Set ℂ := productChartDomain d i₀ ∩
    (productChartValue d i₀) ⁻¹' Ubase
  have hWimageOpen : IsOpen Wimage :=
    hbaseValueCont.isOpen_inter_preimage hbaseDomainOpen hUbaseOpen
  have hqWimage : q ∈ Wimage := by
    constructor
    · exact hqdom₀
    · change productChartValue d i₀ q ∈ Ubase
      rw [hp₀q]
      exact hsUbase
  let Wfinal : Set ℂ := Wbase ∩ Wbranches ∩ Wimage
  have hWfinalOpen : IsOpen Wfinal := by
    exact (hWbaseOpen.inter hWbranchesOpen).inter hWimageOpen
  have hqWfinal : q ∈ Wfinal := ⟨⟨hqWbase, hqWbranches⟩, hqWimage⟩
  let ψ : ℂ → ℂ := productChartValue d i₀
  have hψdiff : DifferentiableOn ℂ ψ Wfinal := by
    exact (productChartValue_differentiableOn d i₀).mono (by
      intro q' hq'
      change q' ∈ (Wbase ∩ Wbranches) ∩ Wimage at hq'
      exact hq'.2.1)
  have hψmaps : MapsTo ψ Wfinal Ubase := by
    intro q' hq'
    change q' ∈ (Wbase ∩ Wbranches) ∩ Wimage at hq'
    exact hq'.2.2
  refine ⟨Ubase, Wfinal, ψ, hUbaseOpen, hWfinalOpen, hsUbase, hqWfinal,
    hUbaseNonzero, ?_, hψdiff, hψmaps, ?_⟩
  · intro q' hq'
    exact hWbaseNeMultiplicity q' hq'.1.1
  · intro s' hs' q' hq'
    constructor
    · intro hfiber
      rcases hfiber with ⟨v, hv⟩
      have hvV : v ∈ V := hproper s' hs' q' hq'.1.1 hv
      rcases Set.mem_iUnion.mp hvV with ⟨i, hi⟩
      rcases Set.mem_iUnion.mp hi with ⟨hiI, hvU⟩
      rcases hvU with ⟨hzUi, hwUi⟩
      rcases hv with ⟨hprod, hzval, hwval⟩
      have hAz : A v.1 = q' := by
        simpa [A] using
          ((logarithmicValue_eq_coe_iff_finiteLogDerivativeLevelSet d).mp hzval).1
      have hBw : B v.2 = q' := by
        simpa [B] using
          ((logarithmicValue_eq_coe_iff_finiteLogDerivativeLevelSet e).mp hwval).1
      have hqdom : q' ∈ productChartDomain d i := by
        have hqA : q' ∈ (forwardInverseChartAt d i.1).W := by
          have h := (forwardInverseChartAt d i.1).mapsToFunction hzUi
          change A v.1 ∈ (forwardInverseChartAt d i.1).W at h
          rw [hAz] at h
          exact h
        have hqB : q' ∈ (reflectedInverseChartAt d i.2).W := by
          have h := (reflectedInverseChartAt d i.2).mapsToFunction hwUi
          change B v.2 ∈ (reflectedInverseChartAt d i.2).W at h
          rw [hBw] at h
          exact h
        exact ⟨hqA, hqB⟩
      have hψA : (forwardInverseChartAt d i.1).ψ q' = v.1 := by
        have h := (forwardInverseChartAt d i.1).leftInverse v.1 hzUi
        change (forwardInverseChartAt d i.1).ψ (A v.1) = v.1 at h
        rw [hAz] at h
        exact h
      have hψB : (reflectedInverseChartAt d i.2).ψ q' = v.2 := by
        have h := (reflectedInverseChartAt d i.2).leftInverse v.2 hwUi
        change (reflectedInverseChartAt d i.2).ψ (B v.2) = v.2 at h
        rw [hBw] at h
        exact h
      have hbranch : productChartValue d i q' = s' := by
        simp [productChartValue, hψA, hψB, hprod]
      have heq : productChartValue d i q' = productChartValue d i₀ q' :=
        hbranchEq i hiI q' hq'.1.2
      calc
        s' = productChartValue d i q' := hbranch.symm
        _ = productChartValue d i₀ q' := heq
    · intro hsequal
      let z : ℂ := (forwardInverseChartAt d i₀.1).ψ q'
      let w : ℂ := (reflectedInverseChartAt d i₀.2).ψ q'
      have hqdom : q' ∈ productChartDomain d i₀ := hq'.2.1
      have hAz : A z = q' := (forwardInverseChartAt d i₀.1).rightInverse q' hqdom.1
      have hBw : B w = q' := (reflectedInverseChartAt d i₀.2).rightInverse q' hqdom.2
      have hznonzero : d.g z ≠ 0 := by
        intro hzero
        have hAm : A z = (d.multiplicity : ℂ) := by simp [A, finiteLogDerivative, hzero]
        exact (hWbaseNeMultiplicity q' hq'.1.1) (hAz.symm.trans hAm)
      have hwnonzero : e.g w ≠ 0 := by
        intro hzero
        have heMultiplicity : e.multiplicity = d.multiplicity := rfl
        have hBm : B w = (d.multiplicity : ℂ) := by
          simp [B, finiteLogDerivative, hzero, heMultiplicity]
        exact (hWbaseNeMultiplicity q' hq'.1.1) (hBw.symm.trans hBm)
      have hzlog : logarithmicValue d.multiplicity d.g z = (q' : OnePoint ℂ) := by
        rw [logarithmicValue_eq_coe_finiteLogDerivative d hznonzero]
        exact congrArg (fun x : ℂ => (x : OnePoint ℂ)) hAz
      have hwlog : logarithmicValue d.multiplicity (reflected d.g) w = (q' : OnePoint ℂ) := by
        change logarithmicValue e.multiplicity e.g w = (q' : OnePoint ℂ)
        rw [logarithmicValue_eq_coe_finiteLogDerivative e hwnonzero]
        exact congrArg (fun x : ℂ => (x : OnePoint ℂ)) hBw
      have hprod : z * w = s' := by
        calc
          z * w = productChartValue d i₀ q' := by simp [z, w, productChartValue]
          _ = s' := hsequal.symm
      exact ⟨⟨z, w⟩, hprod, hzlog, hwlog⟩

private noncomputable def nonregularProductValues {f : ℂ → ℂ}
    (d : NormalizedFunction f) : Set ℂ :=
  criticalFiniteProducts d ∪ productBranchCrossingProducts d

private lemma nonregularProductValues_countable {f : ℂ → ℂ}
    (d : NormalizedFunction f) : (nonregularProductValues d).Countable :=
  (criticalFiniteProducts_countable d).union (productBranchCrossingProducts_countable d)

private noncomputable def exceptionalRadiusSet {f : ℂ → ℂ}
    (d : NormalizedFunction f) : Set ℝ :=
  {r | 0 < r ∧ ((r : ℂ) ^ 2) ∈ nonregularProductValues d}

private lemma exceptionalRadiusSet_countable {f : ℂ → ℂ}
    (d : NormalizedFunction f) : (exceptionalRadiusSet d).Countable := by
  apply countable_of_injective_of_countable_image
    (f := fun r : ℝ => (r : ℂ) ^ 2)
  · intro r hr s hs hrs
    have hrsSq : r ^ 2 = s ^ 2 := by
      have h := congrArg Complex.re hrs
      simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using h
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hrsSq with hrs | hrs
    · exact hrs
    · rcases hr with ⟨hrpos, _⟩
      rcases hs with ⟨hspos, _⟩
      linarith
  · apply (nonregularProductValues_countable d).mono
    rintro s ⟨r, ⟨_, hs⟩, rfl⟩
    exact hs

theorem exceptional_radii_proof {f : ℂ → ℂ} (d : NormalizedFunction f) :
    ∃ Q : Set ℝ, ExceptionalRadii d Q := by
  refine ⟨exceptionalRadiusSet d, exceptionalRadiusSet_countable d, ?_⟩
  intro r hr hrnot q hmq hfiber
  have hs : ((r : ℂ) ^ 2) ≠ 0 := by
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    exact pow_ne_zero 2 hrC
  have qCne : (q : ℂ) ≠ (d.multiplicity : ℂ) := by
    exact_mod_cast (ne_of_gt hmq)
  have hsnot : ((r : ℂ) ^ 2) ∉ nonregularProductValues d := by
    intro hmem
    apply hrnot
    exact ⟨hr, hmem⟩
  have hqnot : (q : ℂ) ∉ commonFiniteCriticalValues d := by
    intro hqmem
    rcases hfiber with ⟨v, hv⟩
    rcases hv with ⟨hprod, hzval, hwval⟩
    have hzlevel :=
      (logarithmicValue_eq_coe_iff_finiteLogDerivativeLevelSet d).mp hzval
    have hwlevel :=
      (logarithmicValue_eq_coe_iff_finiteLogDerivativeLevelSet (reflectedNormalized d)).mp hwval
    have hpairs : v ∈
        finiteLogDerivativeLevelSet d (q : ℂ) ×ˢ
          finiteLogDerivativeLevelSet (reflectedNormalized d) (q : ℂ) :=
      ⟨hzlevel, hwlevel⟩
    have hsCriticalAt : (r : ℂ) ^ 2 ∈ criticalFiberProductsAt d (q : ℂ) := by
      exact ⟨v, hpairs, hprod⟩
    have hqSet : (q : ℂ) ∈
        commonFiniteCriticalValues d \ {(d.multiplicity : ℂ)} := ⟨hqmem, qCne⟩
    have hsCritical : (r : ℂ) ^ 2 ∈ criticalFiniteProducts d := by
      exact Set.mem_iUnion.2 ⟨(q : ℂ), Set.mem_iUnion.2 ⟨hqSet, hsCriticalAt⟩⟩
    exact hsnot (Or.inl hsCritical)
  have hcross : (r : ℂ) ^ 2 ∉ productBranchCrossingProducts d := by
    intro hmem
    exact hsnot (Or.inr hmem)
  exact regularTarget_of_product_not_exceptional d ((r : ℂ) ^ 2) (q : ℂ)
    hs qCne hqnot hcross hfiber 

theorem radial_envelope_proof {f : ℂ → ℂ} (d : NormalizedFunction f) (Q : Set ℝ)
    (hQ : Q.Countable) : GoodRadii d Q := by
  intro a b ha hab
  obtain ⟨K, hLip⟩ := MaxModulusPoints.Liminf.radialEnvelope_lipschitzOn d ha hab.le
  have hLipU : LipschitzOnWith K (MaxModulusPoints.Liminf.radialEnvelope d) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact hLip
  have hF : AbsolutelyContinuousOnInterval (MaxModulusPoints.Liminf.radialEnvelope d) a b :=
    hLipU.absolutelyContinuousOnInterval
  have hinc := MaxModulusPoints.Liminf.radialEnvelope_strictMono d ha hab
  obtain ⟨r, har, hrb, hrnotQ, hderivPos⟩ :=
    MaxModulusPoints.Liminf.exists_deriv_pos_away_countable hF hab hinc hQ
  have hrpos : 0 < r := lt_trans ha har
  have hFdiff := MaxModulusPoints.Liminf.radialEnvelope_differentiableAt_of_deriv_pos d hderivPos
  obtain ⟨z₀, hz₀, hz₀val, hz₀max⟩ := MaxModulusPoints.Liminf.radialEnvelope_spec d hrpos
  have hhalf : 0 < r / 2 := by linarith
  have hhalf_lt : r / 2 < r := by linarith
  obtain ⟨w₀, hw₀, hw₀val, _⟩ := MaxModulusPoints.Liminf.radialEnvelope_spec d hhalf
  have hFhalf : 0 ≤ MaxModulusPoints.Liminf.radialEnvelope d (r / 2) := by
    rw [← hw₀val]
    exact Complex.normSq_nonneg _
  have hFpos : 0 < MaxModulusPoints.Liminf.radialEnvelope d r :=
    lt_of_le_of_lt hFhalf (MaxModulusPoints.Liminf.radialEnvelope_strictMono d hhalf hhalf_lt)
  have hg₀ : d.g z₀ ≠ 0 := by
    intro hz
    rw [hz] at hz₀val
    simp at hz₀val
    linarith
  have hmax₀ (w : ℂ) (hw : ‖w‖ = r) : ‖d.g w‖ ≤ ‖d.g z₀‖ := by
    have hsq := hz₀max w hw
    rw [Complex.normSq_eq_norm_sq] at hsq hz₀val
    exact le_of_sq_le_sq (hsq.trans_eq hz₀val.symm) (norm_nonneg _)
  have hz₀f : z₀ ∈ MaxModulusPoints.maximumPoints f r := by
    refine ⟨hz₀, ?_⟩
    intro w hw
    calc
      ‖f w‖ = r ^ d.multiplicity * ‖d.g w‖ := norm_factor_on_circle d w hw
      _ ≤ r ^ d.multiplicity * ‖d.g z₀‖ :=
        mul_le_mul_of_nonneg_left (hmax₀ w hw) (by positivity)
      _ = ‖f z₀‖ := (norm_factor_on_circle d z₀ hz₀).symm
  let A₀ : ℂ := z₀ * deriv d.g z₀ / d.g z₀
  have hA₀im : A₀.im = 0 :=
    angular_logarithmic_value_real d z₀ (by rw [hz₀]; exact hrpos.ne')
      (fun w hw => hmax₀ w (by simpa [hz₀] using hw)) hg₀
  have hrad₀ :
      deriv (MaxModulusPoints.Liminf.radialEnvelope d) r =
        2 * MaxModulusPoints.Liminf.radialEnvelope d r * (A₀.re / r) := by
    have hsupp := MaxModulusPoints.Liminf.radialSupport_deriv_eq_envelope_deriv
      d hrpos z₀ hz₀ hz₀val hFdiff
    rw [(MaxModulusPoints.Liminf.radialSupport_hasDerivAt d hrpos z₀).deriv] at hsupp
    calc
      _ = 2 * (star (d.g z₀) * (deriv d.g z₀ * (z₀ / (r : ℂ)))).re := hsupp.symm
      _ = 2 * MaxModulusPoints.Liminf.radialEnvelope d r * (A₀.re / r) := by
        rw [radial_ratio_realpart_identity d hrpos z₀ hg₀, hz₀val]
        simp [A₀]
        ring
  have hscaled₀ : r * deriv (MaxModulusPoints.Liminf.radialEnvelope d) r =
      2 * MaxModulusPoints.Liminf.radialEnvelope d r * A₀.re := by
    rw [hrad₀]
    field_simp [hrpos.ne']
  have hA₀value : A₀.re =
      r * deriv (MaxModulusPoints.Liminf.radialEnvelope d) r /
        (2 * MaxModulusPoints.Liminf.radialEnvelope d r) := by
    rw [hscaled₀]
    field_simp [hFpos.ne']
  have hA₀pos : 0 < A₀.re := by rw [hA₀value]; positivity
  let q : ℝ := (d.multiplicity : ℝ) + A₀.re
  have hmq : (d.multiplicity : ℝ) < q := by
    dsimp [q]
    linarith
  refine ⟨r, q, har, hrb, hrnotQ, hmq, ?_⟩
  intro x hx
  change ‖x‖ = r ∧ (∀ w, ‖w‖ = r → ‖f w‖ ≤ ‖f x‖) at hx
  rcases hx with ⟨hxnorm, hxmax⟩
  have hxgmax (w : ℂ) (hw : ‖w‖ = r) : ‖d.g w‖ ≤ ‖d.g x‖ := by
    have hfw := hxmax w hw
    rw [norm_factor_on_circle d w hw, norm_factor_on_circle d x hxnorm] at hfw
    exact (mul_le_mul_iff_of_pos_left (pow_pos hrpos d.multiplicity)).1 hfw
  have hxgEq : ‖d.g x‖ = ‖d.g z₀‖ := le_antisymm (hmax₀ x hxnorm) (hxgmax z₀ hz₀)
  have hxval : Complex.normSq (d.g x) = MaxModulusPoints.Liminf.radialEnvelope d r := by
    calc
      Complex.normSq (d.g x) = ‖d.g x‖ ^ 2 := Complex.normSq_eq_norm_sq _
      _ = ‖d.g z₀‖ ^ 2 := by rw [hxgEq]
      _ = Complex.normSq (d.g z₀) := (Complex.normSq_eq_norm_sq _).symm
      _ = MaxModulusPoints.Liminf.radialEnvelope d r := hz₀val
  have hxg : d.g x ≠ 0 := by
    intro hxzero
    rw [hxzero] at hxval
    simp at hxval
    linarith
  let Ax : ℂ := x * deriv d.g x / d.g x
  have hAxIm : Ax.im = 0 := by
    apply angular_logarithmic_value_real d x (by rw [hxnorm]; exact hrpos.ne')
      (fun w hw => hxgmax w (by simpa [hxnorm] using hw)) hxg
  have hradx :
      deriv (MaxModulusPoints.Liminf.radialEnvelope d) r =
        2 * MaxModulusPoints.Liminf.radialEnvelope d r * (Ax.re / r) := by
    have hsupp := MaxModulusPoints.Liminf.radialSupport_deriv_eq_envelope_deriv
      d hrpos x hxnorm hxval hFdiff
    rw [(MaxModulusPoints.Liminf.radialSupport_hasDerivAt d hrpos x).deriv] at hsupp
    calc
      _ = 2 * (star (d.g x) * (deriv d.g x * (x / (r : ℂ)))).re := hsupp.symm
      _ = 2 * MaxModulusPoints.Liminf.radialEnvelope d r * (Ax.re / r) := by
        rw [radial_ratio_realpart_identity d hrpos x hxg, hxval]
        simp [Ax]
        ring
  have hscaledx : r * deriv (MaxModulusPoints.Liminf.radialEnvelope d) r =
      2 * MaxModulusPoints.Liminf.radialEnvelope d r * Ax.re := by
    rw [hradx]
    field_simp [hrpos.ne']
  have hAxValue : Ax.re =
      r * deriv (MaxModulusPoints.Liminf.radialEnvelope d) r /
        (2 * MaxModulusPoints.Liminf.radialEnvelope d r) := by
    rw [hscaledx]
    field_simp [hFpos.ne']
  have hAxRe : Ax.re = A₀.re := by rw [hAxValue, hA₀value]
  have hAxEq : Ax = (A₀.re : ℂ) := by
    apply Complex.ext
    · simpa [hAxRe]
    · simpa [hAxIm]
  have hfirstComplex : (d.multiplicity : ℂ) + Ax = (q : ℂ) := by
    rw [hAxEq]
    simp [q]
  have hfirst : logarithmicValue d.multiplicity d.g x = (q : ℂ) := by
    simpa only [logarithmicValue, if_neg hxg] using
      congrArg (fun c : ℂ => (c : OnePoint ℂ)) hfirstComplex
  have hrefval : MaxModulusPoints.Liminf.reflected d.g (star x) = star (d.g x) := by
    simp [MaxModulusPoints.Liminf.reflected]
  have hrefderiv :
      deriv (MaxModulusPoints.Liminf.reflected d.g) (star x) = star (deriv d.g x) := by
    unfold MaxModulusPoints.Liminf.reflected
    simpa [Function.comp_def] using
      congrFun (deriv_conj_conj (f := d.g)) (star x)
  have hrefnonzero : MaxModulusPoints.Liminf.reflected d.g (star x) ≠ 0 := by
    rw [hrefval]
    exact star_ne_zero.mpr hxg
  have hrefRatio :
      star x * deriv (MaxModulusPoints.Liminf.reflected d.g) (star x) /
        MaxModulusPoints.Liminf.reflected d.g (star x) = star Ax := by
    rw [hrefval, hrefderiv]
    simp [Ax, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  have hsecondComplex : (d.multiplicity : ℂ) + star Ax = (q : ℂ) := by
    rw [hAxEq]
    simp [q]
  have hsecond :
      logarithmicValue d.multiplicity (MaxModulusPoints.Liminf.reflected d.g) (star x) = (q : ℂ) := by
    simpa only [logarithmicValue, if_neg hrefnonzero, hrefRatio] using
      congrArg (fun c : ℂ => (c : OnePoint ℂ)) hsecondComplex
  have hprod : x * star x = (r : ℂ) ^ 2 := by
    calc
      x * star x = star x * x := mul_comm _ _
      _ = (Complex.normSq x : ℂ) := Complex.normSq_eq_conj_mul_self.symm
      _ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.normSq_eq_norm_sq]
      _ = (r : ℂ) ^ 2 := by rw [hxnorm]; norm_cast
  exact ⟨hprod, hfirst, hsecond⟩

theorem normalize_proof (f : ℂ → ℂ) (hf : MaxModulusPoints.Entire f)
    (hn : ¬ MaxModulusPoints.IsMonomial f) :
    Nonempty (MaxModulusPoints.Blueprint.NormalizedFunction f) := by
  have hfnz : ∃ z, f z ≠ 0 := by
    by_contra hfnz
    have hfzero (z : ℂ) : f z = 0 := by
      by_contra hz
      exact hfnz ⟨z, hz⟩
    apply hn
    refine ⟨0, 0, ?_⟩
    funext z
    simp [hfzero z]
  obtain ⟨m, g, hg, hg0, hfactor⟩ :=
    MaxModulusPoints.Liminf.exists_factorization_at_origin f hf hfnz
  have hgnc : ¬ ∃ c : ℂ, ∀ z, g z = c := by
    rintro ⟨c, hc⟩
    apply hn
    refine ⟨c, m, ?_⟩
    funext z
    rw [hfactor z, hc z]
    ring
  exact ⟨⟨m, g, hg, hg0, hgnc, hfactor⟩⟩

theorem nonconstant_products_proof {f : ℂ → ℂ} (d : NormalizedFunction f) :
    NonconstantProducts d := by
  intro s hs
  simpa [MaxModulusPoints.Blueprint.reflected, MaxModulusPoints.Liminf.reflected] using
    (MaxModulusPoints.Liminf.reflected_product_nonconstant
      d.g d.entire d.at_zero d.nonconstant s)

private lemma encard_pow_fiber_le (k : ℕ) (hk : 0 < k) (c : ℂ) :
    ({z : ℂ | z ^ k = c} : Set ℂ).encard ≤ k := by
  classical
  let p : Polynomial ℂ := Polynomial.X ^ k - Polynomial.C c
  have hp : p ≠ 0 := by
    simpa [p] using Polynomial.X_pow_sub_C_ne_zero hk c
  let S : Finset ℂ := p.roots.toFinset
  have hset : {z : ℂ | z ^ k = c} = (S : Set ℂ) := by
    ext z
    simp [S, Polynomial.mem_roots hp, Polynomial.IsRoot, p]
    exact sub_eq_zero.symm
  rw [hset, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (calc
    S.card ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ k := Polynomial.card_roots_X_pow_sub_C hk c)

private lemma finiteLogDerivative_local_order {f : ℂ → ℂ}
    (d : NormalizedFunction f) :
    ∃ k : ℕ, 0 < k ∧ ∃ u : ℂ → ℂ,
      AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ z : ℂ in 𝓝 0,
        finiteLogDerivative d z - (d.multiplicity : ℂ) = z ^ k * u z := by
  let H : ℂ → ℂ := fun z => finiteLogDerivative d z - (d.multiplicity : ℂ)
  have hHanalytic : AnalyticAt ℂ H 0 := by
    exact (finiteLogDerivative_analyticAt d d.at_zero).sub analyticAt_const
  have hHzero : H 0 = 0 := by simp [H, finiteLogDerivative]
  have hnot : ¬ ∀ᶠ z : ℂ in 𝓝 0, H z = 0 := by
    intro hzero
    have hG : ∀ᶠ z : ℂ in 𝓝 0, d.g z ≠ 0 :=
      d.entire.continuous.continuousAt.eventually_ne d.at_zero
    have hderiv : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), deriv d.g z = 0 := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hzero, hG] with z hzA hgz hz0
      have hz0' : z ≠ 0 := by simpa using hz0
      have hzA' : finiteLogDerivative d z = (d.multiplicity : ℂ) := by
        dsimp [H] at hzA
        exact sub_eq_zero.mp hzA
      have hratio : z * deriv d.g z / d.g z = 0 := by
        have hsum : (d.multiplicity : ℂ) + z * deriv d.g z / d.g z =
            (d.multiplicity : ℂ) + 0 := by
          simpa [finiteLogDerivative] using hzA'
        exact add_left_cancel hsum
      have hnum : z * deriv d.g z = 0 :=
        (div_eq_zero_iff).mp hratio |>.resolve_right hgz
      exact (mul_eq_zero.mp hnum).resolve_left hz0'
    have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), deriv d.g z = 0 := hderiv.frequently
    have hwhole : AnalyticOnNhd ℂ (deriv d.g) Set.univ :=
      d.entire.deriv.differentiableOn.analyticOnNhd isOpen_univ
    have hderivZero := hwhole.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ (0 : ℂ)) hfreq
    have hconst : ∀ z, d.g z = d.g 0 := by
      intro z
      exact is_const_of_deriv_eq_zero d.entire
        (fun w => hderivZero (Set.mem_univ w)) z 0
    exact d.nonconstant ⟨d.g 0, fun z => hconst z⟩
  obtain ⟨k, u, hu, hu0, hfactor⟩ :=
    (hHanalytic.exists_eventuallyEq_pow_smul_nonzero_iff).2 hnot
  have hk : 0 < k := by
    by_contra hk
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    have hval := hfactor.self_of_nhds
    have hval0 : H 0 = u 0 := by simpa [hk0] using hval
    rw [hHzero] at hval0
    exact hu0 hval0.symm
  refine ⟨k, hk, u, hu, hu0, ?_⟩
  filter_upwards [hfactor] with z hz
  simpa using hz

private lemma finiteLogDerivative_small_fiber_bound {f : ℂ → ℂ}
    (d : NormalizedFunction f) :
    ∃ ε : ℝ, ∃ k : ℕ, 0 < ε ∧ 0 < k ∧
      ∀ q : OnePoint ℂ,
        ({z : ℂ | ‖z‖ < ε ∧
          logarithmicValue d.multiplicity d.g z = q} : Set ℂ).encard ≤ k := by
  obtain ⟨k, hk, u, hu, hu0, hfactor⟩ := finiteLogDerivative_local_order d
  let ρ : ℂ → ℂ := fun z => u z / u 0
  let ℓ : ℂ → ℂ := fun z => Complex.log (ρ z) / (k : ℂ)
  let R : ℂ → ℂ := fun z => Complex.exp (ℓ z)
  let e : ℂ → ℂ := fun z => z * R z
  have hρanalytic : AnalyticAt ℂ ρ 0 := by
    dsimp [ρ]
    exact hu.div_const
  have hρzero : ρ 0 = 1 := by simp [ρ, hu0]
  have hρslit0 : ρ 0 ∈ Complex.slitPlane := by
    rw [hρzero]
    exact Complex.one_mem_slitPlane
  have hρslit : ∀ᶠ z : ℂ in 𝓝 0, ρ z ∈ Complex.slitPlane :=
    hρanalytic.continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds hρslit0)
  have hℓanalytic : AnalyticAt ℂ ℓ 0 := by
    dsimp [ℓ]
    exact (hρanalytic.clog hρslit0).div_const
  have hRanalytic : AnalyticAt ℂ R 0 := by
    dsimp [R]
    exact analyticAt_cexp.comp hℓanalytic
  have hRzero : R 0 = 1 := by simp [R, ℓ, hρzero]
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hRpow (z : ℂ) (hz : ρ z ∈ Complex.slitPlane) : R z ^ k = ρ z := by
    have harg : (k : ℂ) * ℓ z = Complex.log (ρ z) := by
      dsimp [ℓ]
      field_simp [hkC]
    calc
      R z ^ k = Complex.exp ((k : ℂ) * ℓ z) := by
        change (Complex.exp (ℓ z)) ^ k = _
        rw [← Complex.exp_nat_mul (ℓ z) k]
      _ = Complex.exp (Complex.log (ρ z)) := by rw [harg]
      _ = ρ z := Complex.exp_log (Complex.slitPlane_ne_zero hz)
  have heanalytic : AnalyticAt ℂ e 0 := by
    change AnalyticAt ℂ (fun z : ℂ => z * R z) 0
    exact analyticAt_id.mul hRanalytic
  have hederiv : deriv e 0 = 1 := by
    change deriv (fun z : ℂ => z * R z) 0 = 1
    simpa [Function.id_def, hRzero] using
      (deriv_fun_mul (c := id) (d := R) differentiableAt_id hRanalytic.differentiableAt)
  have hederiv_ne : deriv e 0 ≠ 0 := by rw [hederiv]; exact one_ne_zero
  let hstrict := heanalytic.hasStrictDerivAt
  let hstrictF := hstrict.hasStrictFDerivAt_equiv hederiv_ne
  let chart := hstrictF.toOpenPartialHomeomorph e
  have hsource0 : (0 : ℂ) ∈ chart.source := hstrictF.mem_toOpenPartialHomeomorph_source
  obtain ⟨εc, hεc, hballc⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp (chart.open_source.mem_nhds hsource0)
  have hG : ∀ᶠ z : ℂ in 𝓝 0, d.g z ≠ 0 :=
    d.entire.continuous.continuousAt.eventually_ne d.at_zero
  have hevent : ∀ᶠ z : ℂ in 𝓝 0,
      (finiteLogDerivative d z - (d.multiplicity : ℂ) = z ^ k * u z) ∧
        d.g z ≠ 0 ∧ ρ z ∈ Complex.slitPlane := by
    filter_upwards [hfactor, hG, hρslit] with z hzFactor hzG hzR
    exact ⟨hzFactor, hzG, hzR⟩
  obtain ⟨εf, hεf, hballf⟩ := Metric.nhds_basis_ball.mem_iff.mp hevent
  let ε : ℝ := min εc εf
  have hε : 0 < ε := lt_min hεc hεf
  have hballSource : Metric.ball (0 : ℂ) ε ⊆ chart.source := by
    exact Subset.trans (Metric.ball_subset_ball (min_le_left _ _)) hballc
  have hballFactor : ∀ z ∈ Metric.ball (0 : ℂ) ε,
      (finiteLogDerivative d z - (d.multiplicity : ℂ) = z ^ k * u z) ∧
        d.g z ≠ 0 ∧ ρ z ∈ Complex.slitPlane := by
    intro z hz
    exact hballf (Metric.ball_subset_ball (min_le_right _ _) hz)
  have heInjective : InjOn e (Metric.ball (0 : ℂ) ε) := by
    intro x hx y hy hxy
    have hxsource := hballSource hx
    have hysource := hballSource hy
    calc
      x = chart.symm (e x) := (chart.left_inv hxsource).symm
      _ = chart.symm (e y) := congrArg chart.symm hxy
      _ = y := chart.left_inv hysource
  have hlocal (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) ε) :
      finiteLogDerivative d z - (d.multiplicity : ℂ) =
        u 0 * e z ^ k := by
    rcases hballFactor z hz with ⟨hzFactor, _, hzR⟩
    rw [hzFactor]
    calc
      z ^ k * u z = u 0 * (z ^ k * (u z / u 0)) := by field_simp [hu0]
      _ = u 0 * (z ^ k * R z ^ k) := by rw [hRpow z hzR]
      _ = u 0 * (z * R z) ^ k := by rw [mul_pow]
      _ = u 0 * e z ^ k := rfl
  have hcoord (q : OnePoint ℂ) :
      ({z : ℂ | ‖z‖ < ε ∧
        logarithmicValue d.multiplicity d.g z = q} : Set ℂ).encard ≤ k := by
    by_cases hq : q = OnePoint.infty
    · subst q
      have hempty : {z : ℂ | ‖z‖ < ε ∧
          logarithmicValue d.multiplicity d.g z = OnePoint.infty} = ∅ := by
        ext z
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hz
        have hg := (hballFactor z (by simpa [Metric.mem_ball, dist_eq_norm] using hz)).2.1
        simp [logarithmicValue, hg]
      rw [hempty]
      simp
    · obtain ⟨c, hq⟩ := OnePoint.ne_infty_iff_exists.mp hq
      let S : Set ℂ := {z : ℂ | z ∈ Metric.ball (0 : ℂ) ε ∧
        logarithmicValue d.multiplicity d.g z = (c : OnePoint ℂ)}
      let T : Set ℂ := {w : ℂ | w ^ k = (c - (d.multiplicity : ℂ)) / u 0}
      have hmap : MapsTo e S T := by
        intro z hz
        have hzFactor := hballFactor z hz.1
        have hzG : d.g z ≠ 0 := hzFactor.2.1
        have hAcoe :
            (((d.multiplicity : ℂ) + z * deriv d.g z / d.g z : ℂ) : OnePoint ℂ) =
              (c : OnePoint ℂ) := by
          simpa [logarithmicValue, hzG] using hz.2
        have hA : finiteLogDerivative d z = c := by
          change (d.multiplicity : ℂ) + z * deriv d.g z / d.g z = c
          exact OnePoint.coe_injective hAcoe
        have hEq : u 0 * e z ^ k = c - (d.multiplicity : ℂ) := by
          rw [← hlocal z hz.1]
          rw [hA]
        have hzroot : e z ^ k = (c - (d.multiplicity : ℂ)) / u 0 := by
          apply (eq_div_iff hu0).2
          simpa [mul_comm] using hEq
        exact hzroot
      have hinj : InjOn e S := by
        intro x hx y hy hxy
        exact heInjective hx.1 hy.1 hxy
      have hbound : T.encard ≤ k := by
        simpa [T] using encard_pow_fiber_le k hk
          ((c - (d.multiplicity : ℂ)) / u 0)
      have hencard := Set.encard_le_encard_of_injOn hmap hinj
      have hS : S.encard ≤ k := hencard.trans hbound
      have hSset : {z : ℂ | ‖z‖ < ε ∧
          logarithmicValue d.multiplicity d.g z = q} = S := by
        ext z
        constructor
        · rintro ⟨hz, hqz⟩
          refine ⟨?_, ?_⟩
          · simpa [Metric.mem_ball, dist_eq_norm] using hz
          · simpa [hq] using hqz
        · rintro ⟨hz, hqz⟩
          refine ⟨?_, ?_⟩
          · simpa [Metric.mem_ball, dist_eq_norm] using hz
          · simpa [hq] using hqz
      rw [hSset]
      exact hS
  refine ⟨ε, k, hε, hk, ?_⟩
  intro q
  simpa [Metric.mem_ball, dist_eq_norm] using hcoord q

theorem small_coordinate_bound_proof {f : ℂ → ℂ} (d : NormalizedFunction f) :
    ∃ L : ℕ, SmallCoordinateBound d L := by
  obtain ⟨ε₁, k₁, hε₁, hk₁, hbound₁⟩ := finiteLogDerivative_small_fiber_bound d
  let d₂ := reflectedNormalized d
  obtain ⟨ε₂, k₂, hε₂, hk₂, hbound₂⟩ := finiteLogDerivative_small_fiber_bound d₂
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  refine ⟨k₁ + k₂, ε, hε, ?_⟩
  intro s q hs
  let Z₁ : Set ℂ := {z | ‖z‖ < ε₁ ∧
    logarithmicValue d.multiplicity d.g z = q}
  let Z₂ : Set ℂ := {w | ‖w‖ < ε₂ ∧
    logarithmicValue d₂.multiplicity d₂.g w = q}
  let A : Set (ℂ × ℂ) :=
    {v | v ∈ physicalFiber d s q ∧ ‖v.1‖ < ε}
  let B : Set (ℂ × ℂ) :=
    {v | v ∈ physicalFiber d s q ∧ ‖v.2‖ < ε}
  let S : Set (ℂ × ℂ) :=
    {v | v ∈ physicalFiber d s q ∧ (‖v.1‖ < ε ∨ ‖v.2‖ < ε)}
  have hAmap : MapsTo Prod.fst A Z₁ := by
    intro v hv
    change v ∈ physicalFiber d s q ∧ ‖v.1‖ < ε at hv
    rcases hv with ⟨hvFiber, hvsmall⟩
    change ‖v.1‖ < ε₁ ∧ logarithmicValue d.multiplicity d.g v.1 = q
    change v.1 * v.2 = s ∧
      logarithmicValue d.multiplicity d.g v.1 = q ∧
      logarithmicValue d.multiplicity (MaxModulusPoints.Blueprint.reflected d.g) v.2 = q
      at hvFiber
    exact ⟨lt_of_lt_of_le hvsmall (min_le_left _ _), hvFiber.2.1⟩
  have hAinj : InjOn Prod.fst A := by
    intro v hv w hw hfst
    change v ∈ physicalFiber d s q ∧ ‖v.1‖ < ε at hv
    change w ∈ physicalFiber d s q ∧ ‖w.1‖ < ε at hw
    rcases hv with ⟨hvFiber, _⟩
    rcases hw with ⟨hwFiber, _⟩
    change v.1 * v.2 = s ∧ _ ∧ _ at hvFiber
    change w.1 * w.2 = s ∧ _ ∧ _ at hwFiber
    have hvne : v.1 ≠ 0 := by
      intro hz
      have hzero := hvFiber.1
      rw [hz, zero_mul] at hzero
      exact hs hzero.symm
    have hprod : v.1 * v.2 = v.1 * w.2 := by
      calc
        v.1 * v.2 = s := hvFiber.1
        _ = w.1 * w.2 := hwFiber.1.symm
        _ = v.1 * w.2 := by rw [← hfst]
    have hsecond : v.2 = w.2 := mul_left_cancel₀ hvne hprod
    exact Prod.ext hfst hsecond
  have hAenc : A.encard ≤ k₁ := by
    calc
      A.encard ≤ Z₁.encard := Set.encard_le_encard_of_injOn hAmap hAinj
      _ ≤ k₁ := by simpa [Z₁] using hbound₁ q
  have hBmap : MapsTo Prod.snd B Z₂ := by
    intro v hv
    change v ∈ physicalFiber d s q ∧ ‖v.2‖ < ε at hv
    rcases hv with ⟨hvFiber, hvsmall⟩
    change ‖v.2‖ < ε₂ ∧ logarithmicValue d₂.multiplicity d₂.g v.2 = q
    change v.1 * v.2 = s ∧
      logarithmicValue d.multiplicity d.g v.1 = q ∧
      logarithmicValue d.multiplicity (MaxModulusPoints.Blueprint.reflected d.g) v.2 = q
      at hvFiber
    have hlog : logarithmicValue d₂.multiplicity d₂.g v.2 = q := by
      simpa [d₂, reflectedNormalized, MaxModulusPoints.Blueprint.reflected,
        MaxModulusPoints.Liminf.reflected] using hvFiber.2.2
    exact ⟨lt_of_lt_of_le hvsmall (min_le_right _ _), hlog⟩
  have hBinj : InjOn Prod.snd B := by
    intro v hv w hw hsnd
    change v ∈ physicalFiber d s q ∧ ‖v.2‖ < ε at hv
    change w ∈ physicalFiber d s q ∧ ‖w.2‖ < ε at hw
    rcases hv with ⟨hvFiber, _⟩
    rcases hw with ⟨hwFiber, _⟩
    change v.1 * v.2 = s ∧ _ ∧ _ at hvFiber
    change w.1 * w.2 = s ∧ _ ∧ _ at hwFiber
    have hvne : v.2 ≠ 0 := by
      intro hz
      have hzero := hvFiber.1
      rw [hz, mul_zero] at hzero
      exact hs hzero.symm
    have hprod : v.2 * v.1 = v.2 * w.1 := by
      calc
        v.2 * v.1 = v.1 * v.2 := mul_comm _ _
        _ = s := hvFiber.1
        _ = w.1 * w.2 := hwFiber.1.symm
        _ = w.2 * w.1 := mul_comm _ _
        _ = v.2 * w.1 := by rw [← hsnd]
    have hfirst : v.1 = w.1 := mul_left_cancel₀ hvne hprod
    exact Prod.ext hfirst hsnd
  have hBenc : B.encard ≤ k₂ := by
    calc
      B.encard ≤ Z₂.encard := Set.encard_le_encard_of_injOn hBmap hBinj
      _ ≤ k₂ := by simpa [Z₂] using hbound₂ q
  have hSsub : S ⊆ A ∪ B := by
    intro v hv
    change v ∈ physicalFiber d s q ∧ (‖v.1‖ < ε ∨ ‖v.2‖ < ε) at hv
    rcases hv.2 with h | h
    · exact Or.inl ⟨hv.1, h⟩
    · exact Or.inr ⟨hv.1, h⟩
  calc
    S.encard ≤ (A ∪ B).encard := Set.encard_le_encard hSsub
    _ ≤ A.encard + B.encard := Set.encard_union_le _ _
    _ ≤ (k₁ : ℕ∞) + (k₂ : ℕ∞) := add_le_add hAenc hBenc
    _ = ((k₁ + k₂ : ℕ) : ℕ∞) := by simp

end MaxModulusPoints.Blueprint.Packages


end

-- ===== source module MaxModulusPoints.Blueprint.Interfaces.ExceptionalRadii =====

section

/-!
# `exceptional_radii`

One declaration of `MaxModulusPoints.Blueprint.Interfaces`, in its own module so that it can import the module that proves it.
-/


noncomputable section

namespace MaxModulusPoints.Blueprint

open Set Filter
open scoped Topology

namespace Packages

/-- Exact local finite covers give countably many exceptional positive radii.
Li, §9: li-v2.txt:383–394. -/
theorem exceptional_radii {f : ℂ → ℂ} (d : NormalizedFunction f) :
    ∃ Q : Set ℝ, ExceptionalRadii d Q := _root_.MaxModulusPoints.Blueprint.Packages.exceptional_radii_proof ..

end Packages
end MaxModulusPoints.Blueprint
end

end

-- ===== source module MaxModulusPoints.FiberContinuation.Basic =====

section

/-!
# The excluded small-product cylinder

A uniform small-coordinate bound excludes high-count fibers near product zero.
The exclusion persists under closure, and compactness of the spherical value
space makes the product projection closed.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set
open MaxModulusPoints.Blueprint

variable {f : ℂ → ℂ} (d : NormalizedFunction f) (L : ℕ)

/-- If the product is small, every pair has a small coordinate. -/
theorem fiber_subset_small_coordinates (ε : ℝ) (hε : 0 < ε)
    (s : ℂ) (q : OnePoint ℂ) (hs : ‖s‖ < ε ^ 2) :
    physicalFiber d s q ⊆
      {v ∈ physicalFiber d s q | ‖v.1‖ < ε ∨ ‖v.2‖ < ε} := by
  intro v hv
  refine ⟨hv, ?_⟩
  by_contra h
  have hz : ε ≤ ‖v.1‖ := le_of_not_gt (fun hz => h (Or.inl hz))
  have hw : ε ≤ ‖v.2‖ := le_of_not_gt (fun hw => h (Or.inr hw))
  have hprod : ε ^ 2 ≤ ‖s‖ := by
    rw [← hv.1, norm_mul, pow_two]
    exact mul_le_mul hz hw hε.le (norm_nonneg _)
  exact (not_lt_of_ge hprod) hs

/-- Li's small-product bound, uniformly in every spherical common value. -/
theorem exists_small_product_bound (hsmall : SmallCoordinateBound d L) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (s : ℂ) (q : OnePoint ℂ), s ≠ 0 → ‖s‖ < ρ →
      (physicalFiber d s q).encard ≤ (L : ℕ∞) := by
  obtain ⟨ε, hε, hbound⟩ := hsmall
  refine ⟨ε ^ 2, sq_pos_of_pos hε, ?_⟩
  intro s q hs hnorm
  exact (encard_mono (fiber_subset_small_coordinates d ε hε s q hnorm)).trans
    (hbound s q hs)

/-- The entire closure of high-count regular targets misses a product cylinder. -/
theorem exists_product_norm_lower_bound (hsmall : SmallCoordinateBound d L) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ v ∈ closure (highRegularTargets d L), ρ ≤ ‖v.1‖ := by
  obtain ⟨ρ, hρ, hbound⟩ := exists_small_product_bound d L hsmall
  refine ⟨ρ, hρ, ?_⟩
  apply closure_minimal
  · intro v hv
    by_contra h
    exact (not_le_of_gt hv.2.choose_spec.2.2.2)
      (hbound v.1 v.2 hv.1 (lt_of_not_ge h))
  · exact isClosed_le continuous_const (continuous_fst.norm)

/-- Zero cannot be in the product projection, even after spherical closure. -/
theorem zero_not_mem_high_count_projection (hsmall : SmallCoordinateBound d L) :
    (0 : ℂ) ∉ Prod.fst '' closure (highRegularTargets d L) := by
  obtain ⟨ρ, hρ, hbound⟩ := exists_product_norm_lower_bound d L hsmall
  rintro ⟨v, hv, hzero⟩
  have := hbound v hv
  rw [hzero, norm_zero] at this
  exact (not_le_of_gt hρ) this

/-- The spherical value factor is compact, so the product projection is closed. -/
theorem isClosed_high_count_projection :
    IsClosed (Prod.fst '' closure (highRegularTargets d L)) :=
  isClosedMap_fst_of_compactSpace _ isClosed_closure

/-- An open high-count projection would be clopen and omit zero, hence empty. -/
theorem high_count_projection_eq_empty (hsmall : SmallCoordinateBound d L)
    (hopen : IsOpen (Prod.fst '' closure (highRegularTargets d L))) :
    Prod.fst '' closure (highRegularTargets d L) = ∅ := by
  have hclopen : IsClopen (Prod.fst '' closure (highRegularTargets d L)) :=
    ⟨isClosed_high_count_projection d L, hopen⟩
  rcases isClopen_iff.mp hclopen with hempty | huniv
  · exact hempty
  · exact False.elim (zero_not_mem_high_count_projection d L hsmall
      (huniv.symm ▸ mem_univ 0))

/-- The excluded cylinder and an open projection rule out every high target. -/
theorem high_regular_targets_eq_empty (hsmall : SmallCoordinateBound d L)
    (hopen : IsOpen (Prod.fst '' closure (highRegularTargets d L))) :
    highRegularTargets d L = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  have hmem : v.1 ∈ Prod.fst '' closure (highRegularTargets d L) :=
    ⟨v, subset_closure hv, rfl⟩
  rw [high_count_projection_eq_empty d L hsmall hopen] at hmem
  exact hmem

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.LogarithmicValues =====

section

/-!
# Spherical logarithmic-derivative values

The logarithmic derivative of a nonzero entire function has a simple genuine
pole at each of its zeros away from the origin. Assigning infinity there gives
a continuous spherical-valued function.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter
open scoped Topology
open MaxModulusPoints.Blueprint

/-- The finite formula underlying the spherical logarithmic derivative. -/
def finiteLogarithmicValue (m : ℕ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (m : ℂ) + z * deriv g z / g z

theorem entire_reflected {g : ℂ → ℂ} (hg : Entire g) : Entire (reflected g) := by
  change Differentiable ℂ (fun z : ℂ => star (g (star z)))
  intro z
  simpa [reflected, Function.comp_def] using (hg (star z)).conj_conj

theorem reflected_zero_ne {g : ℂ → ℂ} (hg0 : g 0 ≠ 0) : reflected g 0 ≠ 0 := by
  simpa [reflected] using star_ne_zero.mpr hg0

/-- A function nonzero at zero cannot vanish as a germ anywhere in the plane. -/
theorem not_eventually_zero_of_entire {g : ℂ → ℂ} (hg : Entire g)
    (hg0 : g 0 ≠ 0) (a : ℂ) : ¬ ∀ᶠ z in 𝓝 a, g z = 0 := by
  intro heq
  have hglobal : g = fun _ => (0 : ℂ) :=
    (show AnalyticOnNhd ℂ g univ from fun z _ => hg.analyticAt z).eq_of_eventuallyEq
      analyticOnNhd_const heq
  exact hg0 (congrFun hglobal 0)

theorem analyticAt_finiteLogarithmicValue {g : ℂ → ℂ} (hg : Entire g)
    (m : ℕ) {a : ℂ} (hga : g a ≠ 0) :
    AnalyticAt ℂ (finiteLogarithmicValue m g) a := by
  exact analyticAt_const.add ((analyticAt_id.mul (hg.analyticAt a).deriv).div
    (hg.analyticAt a) hga)

theorem meromorphicAt_finiteLogarithmicValue {g : ℂ → ℂ} (hg : Entire g)
    (m : ℕ) (a : ℂ) : MeromorphicAt (finiteLogarithmicValue m g) a := by
  exact (MeromorphicAt.const (m : ℂ) a).fun_add
    (((MeromorphicAt.id a).fun_mul (hg.analyticAt a).deriv.meromorphicAt).fun_div
      (hg.analyticAt a).meromorphicAt)

/-- Every zero away from the origin gives a simple pole of the finite formula. -/
theorem meromorphicOrderAt_finiteLogarithmicValue {g : ℂ → ℂ} (hg : Entire g)
    (hg0 : g 0 ≠ 0) (m : ℕ) {a : ℂ} (hga : g a = 0) :
    meromorphicOrderAt (finiteLogarithmicValue m g) a = -1 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hg0 hga
  have hmerom := (hg.analyticAt a).meromorphicAt
  have horderpos : 0 < meromorphicOrderAt g a :=
    (tendsto_zero_iff_meromorphicOrderAt_pos hmerom).mp
      (by simpa only [hga] using (hg a).continuousAt.continuousWithinAt.tendsto)
  have hordernottop : meromorphicOrderAt g a ≠ ⊤ := by
    intro htop
    have hzero := (hg.analyticAt a).frequently_zero_iff_eventually_zero.mp
      (meromorphicOrderAt_eq_top_iff.mp htop).frequently
    exact not_eventually_zero_of_entire hg hg0 a hzero
  have hlog : meromorphicOrderAt (logDeriv g) a = -1 :=
    meromorphicOrderAt_logDeriv_eq_neg_one hmerom horderpos.ne' hordernottop
  have hmul : meromorphicOrderAt (id * logDeriv g) a = -1 := by
    rw [meromorphicOrderAt_mul_of_ne_zero analyticAt_id ha0, hlog]
  have hformula : finiteLogarithmicValue m g =
      (fun _ : ℂ => (m : ℂ)) + id * logDeriv g := by
    funext z
    simp [finiteLogarithmicValue, logDeriv, mul_div_assoc]
  rw [hformula]
  apply (meromorphicOrderAt_add_eq_right_of_lt (MeromorphicAt.const (m : ℂ) a) ?_).trans hmul
  rw [hmul]
  exact lt_of_lt_of_le (show (-1 : WithTop ℤ) < 0 from by
    change ((-1 : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ)
    exact WithTop.coe_lt_coe.mpr (by norm_num))
    (show 0 ≤ meromorphicOrderAt (fun _ : ℂ => (m : ℂ)) a from
      analyticAt_const.meromorphicOrderAt_nonneg)

/-- The frozen spherical value is continuous, with genuine poles at zeros. -/
theorem continuous_logarithmicValue {g : ℂ → ℂ} (hg : Entire g)
    (hg0 : g 0 ≠ 0) (m : ℕ) : Continuous (logarithmicValue m g) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  by_cases hga : g a = 0
  · have hpole : meromorphicOrderAt (finiteLogarithmicValue m g) a < 0 := by
      rw [meromorphicOrderAt_finiteLogarithmicValue hg hg0 m hga]
      change ((-1 : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ)
      exact WithTop.coe_lt_coe.mpr (by norm_num)
    have hraw : Tendsto (finiteLogarithmicValue m g) (𝓝[≠] a)
        (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_cobounded_of_meromorphicOrderAt_neg hpole
    have hne : ∀ᶠ z in 𝓝[≠] a, g z ≠ 0 :=
      (hg.analyticAt a).eventually_eq_zero_or_eventually_ne_zero.resolve_left
        (not_eventually_zero_of_entire hg hg0 a)
    rw [continuousAt_iff_punctured_nhds]
    have hvalue : logarithmicValue m g a = OnePoint.infty := by
      simp [logarithmicValue, hga]
    rw [hvalue]
    apply (OnePoint.tendsto_coe_infty.comp hraw).congr'
    filter_upwards [hne] with z hz
    simp [logarithmicValue, finiteLogarithmicValue, hz]
  · have hne : ∀ᶠ z in 𝓝 a, g z ≠ 0 :=
      (hg a).continuousAt.eventually (isOpen_ne.mem_nhds hga)
    have hcont : ContinuousAt
        (fun z => (finiteLogarithmicValue m g z : OnePoint ℂ)) a :=
      OnePoint.continuous_coe.continuousAt.comp
        (analyticAt_finiteLogarithmicValue hg m hga).continuousAt
    apply hcont.congr
    filter_upwards [hne] with z hz
    simp [logarithmicValue, finiteLogarithmicValue, hz]

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.CompactCapture =====

section

/-!
# Compact capture of physical fibers

Away from the value at the origin, both physical coordinates are uniformly
bounded below. A bounded product then bounds them above. Spherical continuity
turns these bounds into compact fibers and exact capture near each target.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter Metric
open scoped Topology
open MaxModulusPoints.Blueprint

variable {f : ℂ → ℂ} (d : NormalizedFunction f)

/-- The product and common-value target of an actual pair. -/
def fiberTarget (v : ℂ × ℂ) : ℂ × OnePoint ℂ :=
  (v.1 * v.2, logarithmicValue d.multiplicity d.g v.1)

/-- The closed locus where the two actual spherical values agree. -/
def equalValuePairs : Set (ℂ × ℂ) :=
  {v | logarithmicValue d.multiplicity d.g v.1 =
    logarithmicValue d.multiplicity (reflected d.g) v.2}

theorem continuous_fiberTarget : Continuous (fiberTarget d) :=
  (continuous_fst.mul continuous_snd).prodMk
    ((continuous_logarithmicValue d.entire d.at_zero d.multiplicity).comp continuous_fst)

theorem isClosed_equalValuePairs : IsClosed (equalValuePairs d) :=
  isClosed_eq
    ((continuous_logarithmicValue d.entire d.at_zero d.multiplicity).comp continuous_fst)
    ((continuous_logarithmicValue (entire_reflected d.entire)
      (reflected_zero_ne d.at_zero) d.multiplicity).comp continuous_snd)

theorem mem_physicalFiber_iff_target (v : ℂ × ℂ) (s : ℂ) (q : OnePoint ℂ) :
    v ∈ physicalFiber d s q ↔ v ∈ equalValuePairs d ∧ fiberTarget d v = (s, q) := by
  constructor
  · intro hv
    exact ⟨hv.2.1.trans hv.2.2.symm, Prod.ext hv.1 hv.2.1⟩
  · rintro ⟨heq, htarget⟩
    have hs : v.1 * v.2 = s := congrArg Prod.fst htarget
    have hq : logarithmicValue d.multiplicity d.g v.1 = q := congrArg Prod.snd htarget
    exact ⟨hs, hq, heq.symm.trans hq⟩

theorem isClosed_physicalFiber (s : ℂ) (q : OnePoint ℂ) :
    IsClosed (physicalFiber d s q) := by
  have heq : physicalFiber d s q = equalValuePairs d ∩ fiberTarget d ⁻¹' {(s, q)} := by
    ext v
    exact mem_physicalFiber_iff_target d v s q
  rw [heq]
  exact (isClosed_equalValuePairs d).inter
    (isClosed_singleton.preimage (continuous_fiberTarget d))

/-- Nearby fibers away from the omitted value lie in one fixed annulus product. -/
theorem exists_local_annulus_capture (s₀ : ℂ) (q₀ : OnePoint ℂ)
    (hq₀ : q₀ ≠ ((d.multiplicity : ℂ) : OnePoint ℂ)) :
    ∃ (ε R : ℝ) (W : Set (ℂ × OnePoint ℂ)), 0 < ε ∧ 0 < R ∧ IsOpen W ∧
      (s₀, q₀) ∈ W ∧ ∀ y ∈ W, ∀ v ∈ physicalFiber d y.1 y.2,
        ε ≤ ‖v.1‖ ∧ ε ≤ ‖v.2‖ ∧ ‖v.1‖ ≤ R ∧ ‖v.2‖ ≤ R := by
  obtain ⟨V, M, hV, hM, hqV, hmM, hdis⟩ := t2_separation hq₀
  have hA : ∀ᶠ z in 𝓝 (0 : ℂ), logarithmicValue d.multiplicity d.g z ∈ M := by
    apply (continuous_logarithmicValue d.entire d.at_zero d.multiplicity).continuousAt.eventually
    simpa [logarithmicValue, d.at_zero] using hM.mem_nhds hmM
  have hB : ∀ᶠ z in 𝓝 (0 : ℂ),
      logarithmicValue d.multiplicity (reflected d.g) z ∈ M := by
    apply (continuous_logarithmicValue (entire_reflected d.entire)
      (reflected_zero_ne d.at_zero) d.multiplicity).continuousAt.eventually
    simpa [logarithmicValue, reflected_zero_ne d.at_zero] using hM.mem_nhds hmM
  obtain ⟨ε, hε, hsmall⟩ := nhds_basis_ball.eventually_iff.mp (hA.and hB)
  let S : ℝ := ‖s₀‖ + 1
  have hS : 0 < S := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  refine ⟨ε, S / ε, ball s₀ 1 ×ˢ V, hε, div_pos hS hε, isOpen_ball.prod hV,
    ⟨mem_ball_self zero_lt_one, hqV⟩, ?_⟩
  intro y hy v hv
  have hz : ε ≤ ‖v.1‖ := by
    by_contra hz
    have hin : v.1 ∈ ball (0 : ℂ) ε := by simpa using lt_of_not_ge hz
    have hval : y.2 ∈ M := hv.2.1 ▸ (hsmall hin).1
    exact Set.disjoint_left.mp hdis hy.2 hval
  have hw : ε ≤ ‖v.2‖ := by
    by_contra hw
    have hin : v.2 ∈ ball (0 : ℂ) ε := by simpa using lt_of_not_ge hw
    have hval : y.2 ∈ M := hv.2.2 ▸ (hsmall hin).2
    exact Set.disjoint_left.mp hdis hy.2 hval
  have hyS : ‖y.1‖ ≤ S := by
    have hdist : ‖y.1 - s₀‖ < 1 := by simpa [dist_eq_norm] using hy.1
    calc
      ‖y.1‖ = ‖(y.1 - s₀) + s₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖y.1 - s₀‖ + ‖s₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖s₀‖ := add_le_add hdist.le le_rfl
      _ = S := add_comm _ _
  have hprod : ‖v.1‖ * ‖v.2‖ = ‖y.1‖ := by rw [← norm_mul, hv.1]
  refine ⟨hz, hw, (le_div_iff₀ hε).mpr ?_, (le_div_iff₀ hε).mpr ?_⟩
  · exact (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans (hprod.le.trans hyS)
  · calc
      ‖v.2‖ * ε ≤ ‖v.2‖ * ‖v.1‖ := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ = ‖y.1‖ := (mul_comm _ _).trans hprod
      _ ≤ S := hyS

/-- Every fiber at a value other than the omitted value is compact. -/
theorem isCompact_physicalFiber (s : ℂ) (q : OnePoint ℂ)
    (hq : q ≠ ((d.multiplicity : ℂ) : OnePoint ℂ)) :
    IsCompact (physicalFiber d s q) := by
  obtain ⟨ε, R, W, _, _, _, hcenter, hbound⟩ := exists_local_annulus_capture d s q hq
  apply ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : ℂ) R)).of_isClosed_subset
    (isClosed_physicalFiber d s q)
  intro v hv
  obtain ⟨_, _, hz, hw⟩ := hbound (s, q) hcenter v hv
  exact ⟨by simpa using hz, by simpa using hw⟩

/-- Any open neighborhood of the full central fiber captures every nearby
actual pair. This includes a target with empty central fiber. -/
theorem exists_neighborhood_capturing_fiber (s : ℂ) (q : OnePoint ℂ)
    (hq : q ≠ ((d.multiplicity : ℂ) : OnePoint ℂ))
    (O : Set (ℂ × ℂ)) (hO : IsOpen O) (hcover : physicalFiber d s q ⊆ O) :
    ∃ W : Set (ℂ × OnePoint ℂ), IsOpen W ∧ (s, q) ∈ W ∧
      ∀ y ∈ W, physicalFiber d y.1 y.2 ⊆ O := by
  obtain ⟨ε, R, U, _, _, hU, hcenter, hbound⟩ := exists_local_annulus_capture d s q hq
  let C : Set (ℂ × ℂ) := closedBall 0 R ×ˢ closedBall 0 R
  let B : Set (ℂ × ℂ) := (C ∩ equalValuePairs d) ∩ Oᶜ
  have hC : IsCompact C := (isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : ℂ) R)
  have hB : IsCompact B :=
    (hC.inter_right (isClosed_equalValuePairs d)).inter_right hO.isClosed_compl
  have hbad : IsClosed (fiberTarget d '' B) :=
    (hB.image (continuous_fiberTarget d)).isClosed
  have hnotbad : (s, q) ∉ fiberTarget d '' B := by
    rintro ⟨v, hv, htarget⟩
    exact hv.2 (hcover ((mem_physicalFiber_iff_target d v s q).mpr ⟨hv.1.2, htarget⟩))
  refine ⟨U \ fiberTarget d '' B, hU.sdiff hbad, ⟨hcenter, hnotbad⟩, ?_⟩
  intro y hy v hv
  by_contra hvO
  obtain ⟨_, _, hz, hw⟩ := hbound y hy.1 v hv
  have hvC : v ∈ C := ⟨by simpa using hz, by simpa using hw⟩
  obtain ⟨heq, htarget⟩ := (mem_physicalFiber_iff_target d v y.1 y.2).mp hv
  exact hy.2 ⟨v, ⟨⟨hvC, heq⟩, hvO⟩, htarget⟩

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.FiniteFibers =====

section

/-!
# Finite physical fibers

The first coordinate embeds each nonzero-product fiber into the zeros of one
nonzero entire function. Compact capture and isolated zeros give finiteness.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter
open scoped Topology
open MaxModulusPoints.Blueprint

/-- The zeros of a nonzero entire function in a compact set form a finite set. -/
theorem finite_zeros_on_compact {g : ℂ → ℂ} (hg : Entire g) (hg0 : g 0 ≠ 0)
    (K : Set ℂ) (hK : IsCompact K) : {z ∈ K | g z = 0}.Finite := by
  by_contra hinfinite
  obtain ⟨a, _, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinfinite hK
    (fun _ hz => hz.1)
  have hfreq : ∃ᶠ z in 𝓝[≠] a, g z = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hacc).mono (fun _ hz => hz.2)
  exact not_eventually_zero_of_entire hg hg0 a
    ((hg.analyticAt a).frequently_zero_iff_eventually_zero.mp hfreq)

/-- A nonzero product determines a physical pair from its first coordinate. -/
theorem injOn_fst_physicalFiber {f : ℂ → ℂ} (d : NormalizedFunction f)
    {s : ℂ} (hs : s ≠ 0) (q : OnePoint ℂ) : InjOn Prod.fst (physicalFiber d s q) := by
  intro v hv w hw heq
  have hv0 : v.1 ≠ 0 := by
    intro hzero
    apply hs
    rw [← hv.1, hzero, zero_mul]
  apply Prod.ext heq
  apply mul_left_cancel₀ hv0
  calc
    v.1 * v.2 = s := hv.1
    _ = w.1 * w.2 := hw.1.symm
    _ = v.1 * w.2 := by rw [heq]

/-- Every nonzero-product physical fiber away from the omitted value is finite,
including the fiber over infinity. -/
theorem finite_physicalFiber {f : ℂ → ℂ} (d : NormalizedFunction f)
    {s : ℂ} (hs : s ≠ 0) (q : OnePoint ℂ)
    (hq : q ≠ ((d.multiplicity : ℂ) : OnePoint ℂ)) :
    (physicalFiber d s q).Finite := by
  apply Set.Finite.of_finite_image (f := Prod.fst) (hi := injOn_fst_physicalFiber d hs q)
  have hK : IsCompact (Prod.fst '' physicalFiber d s q) :=
    (isCompact_physicalFiber d s q hq).image continuous_fst
  cases q using OnePoint.rec with
  | infty =>
    apply (finite_zeros_on_compact d.entire d.at_zero _ hK).subset
    rintro z ⟨v, hv, rfl⟩
    refine ⟨mem_image_of_mem Prod.fst hv, ?_⟩
    by_contra hzero
    have hvalue := hv.2.1
    simp [logarithmicValue, hzero] at hvalue
  | coe q =>
    have hqm : q ≠ (d.multiplicity : ℂ) := by
      intro heq
      exact hq (congrArg (fun z : ℂ => (z : OnePoint ℂ)) heq)
    let H : ℂ → ℂ := fun z => z * deriv d.g z - (q - (d.multiplicity : ℂ)) * d.g z
    have hH : Entire H := by
      change Differentiable ℂ H
      exact (differentiable_id.mul d.entire.deriv).sub
        ((differentiable_const (q - (d.multiplicity : ℂ))).mul d.entire)
    have hH0 : H 0 ≠ 0 := by
      simpa only [H, zero_mul, zero_sub, ne_eq, neg_eq_zero] using
        mul_ne_zero (sub_ne_zero.mpr hqm) d.at_zero
    apply (finite_zeros_on_compact hH hH0 _ hK).subset
    rintro z ⟨v, hv, rfl⟩
    refine ⟨mem_image_of_mem Prod.fst hv, ?_⟩
    have hgz : d.g v.1 ≠ 0 := by
      intro hzero
      have hvalue := hv.2.1
      simp [logarithmicValue, hzero] at hvalue
    have hfinite : (d.multiplicity : ℂ) + v.1 * deriv d.g v.1 / d.g v.1 = q :=
      OnePoint.coe_injective (by simpa [logarithmicValue, hgz] using hv.2.1)
    have hquot : v.1 * deriv d.g v.1 / d.g v.1 = q - (d.multiplicity : ℂ) :=
      (eq_sub_iff_add_eq').mpr hfinite
    exact sub_eq_zero.mpr ((div_eq_iff hgz).mp hquot)

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.PowerCoordinates =====

section

/-!
# Local analytic power coordinates

A nonconstant analytic germ is a positive integral power of a local conformal
coordinate after subtracting its central value.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Filter
open scoped Topology

/-- A nonvanishing analytic germ admits an analytic root of any positive order. -/
theorem exists_analytic_root {u : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (hu : AnalyticAt ℂ u a) (hu0 : u a ≠ 0) (hn : 0 < n) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r a ∧ r a ≠ 0 ∧
      ∀ᶠ z in 𝓝 a, (r z) ^ n = u z := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (u a) hn
  have hb0 : b ≠ 0 := by
    intro hzero
    exact hu0 (hb.symm.trans (by simp [hzero, Nat.ne_of_gt hn]))
  have hpow : AnalyticAt ℂ (fun z : ℂ => z ^ n) b := analyticAt_id.pow n
  have hderiv : deriv (fun z : ℂ => z ^ n) b ≠ 0 := by
    rw [(hasDerivAt_pow n b).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)) (pow_ne_zero _ hb0)
  let R : ℂ → ℂ := hpow.hasStrictDerivAt.localInverse _ _ _ hderiv
  have hR : AnalyticAt ℂ R (u a) := by
    simpa only [hb] using hpow.analyticAt_localInverse hderiv
  have hright : ∀ᶠ x in 𝓝 (u a), (R x) ^ n = x := by
    simpa only [hb] using hpow.hasStrictDerivAt.eventually_right_inverse hderiv
  have heq : ∀ᶠ z in 𝓝 a, (R (u z)) ^ n = u z :=
    hu.continuousAt.tendsto.eventually hright
  refine ⟨fun z => R (u z), hR.comp hu, ?_, heq⟩
  intro hzero
  exact hu0 ((Filter.EventuallyEq.eq_of_nhds heq).symm.trans
    (by simp [hzero, Nat.ne_of_gt hn]))

/-- The local power normal form at a nonconstant analytic germ. -/
theorem exists_local_power_coordinate {h : ℂ → ℂ} {a : ℂ}
    (hh : AnalyticAt ℂ h a)
    (hnonconstant : ¬ ∀ᶠ z in 𝓝 a, h z = h a) :
    ∃ (n : ℕ) (e : ℂ → ℂ), 0 < n ∧ AnalyticAt ℂ e a ∧ e a = 0 ∧
      deriv e a ≠ 0 ∧ ∀ᶠ z in 𝓝 a, h z = h a + (e z) ^ n := by
  have hsub : AnalyticAt ℂ (fun z => h z - h a) a := hh.sub analyticAt_const
  have hnotzero : ¬ ∀ᶠ z in 𝓝 a, h z - h a = 0 := by
    simpa only [sub_eq_zero] using hnonconstant
  obtain ⟨n, u, hu, hu0, heq⟩ :=
    hsub.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnotzero
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    have hcenter := Filter.EventuallyEq.eq_of_nhds heq
    have : u a = 0 := by simpa [hn0] using hcenter.symm
    exact hu0 this
  obtain ⟨r, hr, hr0, hroot⟩ := exists_analytic_root hu hu0 hn
  let e : ℂ → ℂ := fun z => (z - a) * r z
  have he : AnalyticAt ℂ e a := (analyticAt_id.sub analyticAt_const).mul hr
  have he0 : e a = 0 := by simp [e]
  have hederiv : deriv e a = r a := by
    have hd := ((hasDerivAt_id a).sub_const a).fun_mul hr.differentiableAt.hasDerivAt
    simpa [e] using hd.deriv
  refine ⟨n, e, hn, he, he0, hederiv ▸ hr0, ?_⟩
  filter_upwards [heq, hroot] with z hz hzr
  change h z - h a = (z - a) ^ n • u z at hz
  rw [smul_eq_mul] at hz
  calc
    h z = h a + (z - a) ^ n * u z := (sub_eq_iff_eq_add.mp hz).trans (add_comm _ _)
    _ = h a + (e z) ^ n := by
      change h a + (z - a) ^ n * u z = h a + ((z - a) * r z) ^ n
      rw [mul_pow, hzr]

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.InverseCoordinates =====

section

/-!
# Analytic inverse coordinates for local powers

The inverse coordinate supplies analytic representatives of the local inverse
roots. Both inverse identities hold on neighborhoods of their respective centers.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Filter
open scoped Topology

/-- A local power normal form with its analytic inverse coordinate. -/
structure LocalPowerCoordinate (h : ℂ → ℂ) (a : ℂ) where
  order : ℕ
  order_pos : 0 < order
  coordinate : ℂ → ℂ
  inverse : ℂ → ℂ
  analytic_coordinate : AnalyticAt ℂ coordinate a
  analytic_inverse : AnalyticAt ℂ inverse 0
  coordinate_center : coordinate a = 0
  inverse_center : inverse 0 = a
  derivative_ne_zero : deriv coordinate a ≠ 0
  left_inverse : ∀ᶠ z in 𝓝 a, inverse (coordinate z) = z
  right_inverse : ∀ᶠ t in 𝓝 (0 : ℂ), coordinate (inverse t) = t
  normal_form : ∀ᶠ z in 𝓝 a, h z = h a + (coordinate z) ^ order
  inverse_normal_form : ∀ᶠ t in 𝓝 (0 : ℂ), h (inverse t) = h a + t ^ order

/-- Every nonconstant analytic germ has an analytic inverse power coordinate. -/
theorem exists_local_power_coordinate_with_inverse {h : ℂ → ℂ} {a : ℂ}
    (hh : AnalyticAt ℂ h a)
    (hnonconstant : ¬ ∀ᶠ z in 𝓝 a, h z = h a) :
    Nonempty (LocalPowerCoordinate h a) := by
  obtain ⟨n, e, hn, he, he0, he', hform⟩ :=
    exists_local_power_coordinate hh hnonconstant
  let R : ℂ → ℂ := he.hasStrictDerivAt.localInverse _ _ _ he'
  have hleft : ∀ᶠ z in 𝓝 a, R (e z) = z :=
    he.hasStrictDerivAt.eventually_left_inverse he'
  have hR0 : R 0 = a := by
    simpa only [he0] using Filter.EventuallyEq.eq_of_nhds hleft
  have hR : AnalyticAt ℂ R 0 := by
    simpa only [he0] using he.analyticAt_localInverse he'
  have hright : ∀ᶠ t in 𝓝 (0 : ℂ), e (R t) = t := by
    simpa only [he0] using he.hasStrictDerivAt.eventually_right_inverse he'
  have hRtendsto : Tendsto R (𝓝 0) (𝓝 a) := by
    simpa only [hR0] using hR.continuousAt.tendsto
  have hinvform : ∀ᶠ t in 𝓝 (0 : ℂ), h (R t) = h a + t ^ n := by
    filter_upwards [hRtendsto.eventually hform, hright] with t ht htr
    simpa only [htr] using ht
  exact ⟨⟨n, hn, e, R, he, hR, he0, hR0, he', hleft, hright, hform, hinvform⟩⟩

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.InverseRoots =====

section

/-!
# Exact finite inverse-root families

Local power coordinates enumerate physical inverse roots by roots of unity.
The enumeration is exact on a fixed neighborhood of the physical root.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter Metric
open scoped Topology

/-- Equal powers differ by a root of unity, including when both bases vanish. -/
theorem exists_root_of_unity_mul {n : ℕ} (hn : 0 < n) {x y : ℂ}
    (hxy : x ^ n = y ^ n) :
    ∃ ζ : ℂ, ζ ^ n = 1 ∧ x = ζ * y := by
  by_cases hy : y = 0
  · have hx : x = 0 := by
      by_contra hx
      exact pow_ne_zero n hx (by simpa only [hy, zero_pow (Nat.ne_of_gt hn)] using hxy)
    exact ⟨1, one_pow n, by simp [hx, hy]⟩
  · refine ⟨x / y, ?_, ?_⟩
    · rw [div_pow, hxy, div_self (pow_ne_zero n hy)]
    · exact (div_mul_cancel₀ x hy).symm

/-- The finite root-of-unity index set for a local power coordinate. -/
abbrev PowerRootIndex (n : ℕ) :=
  {ζ : ℂ // ζ ∈ Polynomial.nthRootsFinset n (1 : ℂ)}

/-- The inverse roots over a common power parameter. -/
def inverseRoot {h : ℂ → ℂ} {a : ℂ} (c : LocalPowerCoordinate h a)
    (k : ℕ) (ζ : PowerRootIndex c.order) (t : ℂ) : ℂ :=
  c.inverse (ζ.val * t ^ k)

theorem inverseRoot_center {h : ℂ → ℂ} {a : ℂ} (c : LocalPowerCoordinate h a)
    {k : ℕ} (hk : 0 < k) (ζ : PowerRootIndex c.order) :
    inverseRoot c k ζ 0 = a := by
  simp [inverseRoot, Nat.ne_of_gt hk, c.inverse_center]

theorem analyticAt_inverseRoot {h : ℂ → ℂ} {a : ℂ}
    (c : LocalPowerCoordinate h a) {k : ℕ} (hk : 0 < k)
    (ζ : PowerRootIndex c.order) : AnalyticAt ℂ (inverseRoot c k ζ) 0 := by
  have hparam : AnalyticAt ℂ (fun t : ℂ => ζ.val * t ^ k) 0 :=
    analyticAt_const.mul (analyticAt_id.pow k)
  have hc : AnalyticAt ℂ c.inverse (ζ.val * (0 : ℂ) ^ k) := by
    simpa [Nat.ne_of_gt hk] using c.analytic_inverse
  exact AnalyticAt.comp (f := fun t : ℂ => ζ.val * t ^ k) (g := c.inverse) hc hparam

/-- On one fixed source neighborhood, every nearby inverse root is represented
by the finite family at that same parameter. -/
theorem exists_exact_inverse_root_family {h : ℂ → ℂ} {a : ℂ}
    (c : LocalPowerCoordinate h a) {k : ℕ} (hk : 0 < k) :
    ∃ (U : Set ℂ) (δ : ℝ), IsOpen U ∧ a ∈ U ∧ 0 < δ ∧
      ∀ t ∈ ball (0 : ℂ) δ,
        {z ∈ U | h z = h a + t ^ (k * c.order)} =
          range (fun ζ : PowerRootIndex c.order => inverseRoot c k ζ t) := by
  classical
  obtain ⟨r, hr, hsource⟩ := nhds_basis_ball.eventually_iff.mp
    (c.left_inverse.and c.normal_form)
  let U : Set ℂ := ball a r
  have ha : a ∈ U := mem_ball_self hr
  have hforward : ∀ ζ : PowerRootIndex c.order, ∀ᶠ t in 𝓝 (0 : ℂ),
      inverseRoot c k ζ t ∈ U ∧
        h (inverseRoot c k ζ t) = h a + t ^ (k * c.order) := by
    intro ζ
    have hζ : ζ.val ^ c.order = 1 :=
      (Polynomial.mem_nthRootsFinset c.order_pos 1).mp ζ.property
    have hcont := (analyticAt_inverseRoot c hk ζ).continuousAt
    have hUevent : ∀ᶠ t in 𝓝 (0 : ℂ), inverseRoot c k ζ t ∈ U := by
      apply hcont.eventually
      rw [inverseRoot_center c hk ζ]
      exact isOpen_ball.mem_nhds ha
    have hpcont : ContinuousAt (fun t : ℂ => ζ.val * t ^ k) 0 := by fun_prop
    have hptendsto : Tendsto (fun t : ℂ => ζ.val * t ^ k) (𝓝 0) (𝓝 0) := by
      simpa [Nat.ne_of_gt hk] using hpcont.tendsto
    filter_upwards [hUevent, hptendsto.eventually c.inverse_normal_form]
      with t ht hform
    refine ⟨ht, ?_⟩
    simpa only [inverseRoot, mul_pow, hζ, one_mul, ← pow_mul] using hform
  obtain ⟨δ, hδ, hforwardδ⟩ := nhds_basis_ball.eventually_iff.mp
    (eventually_all.mpr hforward)
  refine ⟨U, δ, isOpen_ball, ha, hδ, ?_⟩
  intro t ht
  ext z
  constructor
  · rintro ⟨hzU, hvalue⟩
    obtain ⟨hleft, hform⟩ := hsource hzU
    have hpower : c.coordinate z ^ c.order = (t ^ k) ^ c.order := by
      rw [← pow_mul]
      exact add_left_cancel (hform.symm.trans hvalue)
    obtain ⟨ζ, hζ, heq⟩ := exists_root_of_unity_mul c.order_pos hpower
    let i : PowerRootIndex c.order :=
      ⟨ζ, (Polynomial.mem_nthRootsFinset c.order_pos 1).mpr hζ⟩
    refine ⟨i, ?_⟩
    change c.inverse (ζ * t ^ k) = z
    rw [← heq]
    exact hleft
  · rintro ⟨ζ, rfl⟩
    exact hforwardδ ht ζ

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.FiniteCoordinates =====

section

/-!
# Finite logarithmic-value coordinates

Clearing the denominator gives an entire equation. A constant germ of the
logarithmic derivative would make the normalized entire factor constant.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter
open scoped Topology
open MaxModulusPoints.Blueprint

/-- The entire numerator for a prescribed finite logarithmic value. -/
def logarithmicEquation (m : ℕ) (g : ℂ → ℂ) (q : ℂ) (z : ℂ) : ℂ :=
  z * deriv g z - (q - (m : ℂ)) * g z

theorem entire_logarithmicEquation {g : ℂ → ℂ} (hg : Entire g) (m : ℕ) (q : ℂ) :
    Entire (logarithmicEquation m g q) := by
  change Differentiable ℂ (logarithmicEquation m g q)
  exact (differentiable_id.mul hg.deriv).sub
    ((differentiable_const (q - (m : ℂ))).mul hg)

theorem logarithmicEquation_eq_zero_iff {g : ℂ → ℂ} (m : ℕ) (q : ℂ) {z : ℂ}
    (hgz : g z ≠ 0) :
    logarithmicEquation m g q z = 0 ↔ finiteLogarithmicValue m g z = q := by
  change z * deriv g z - (q - (m : ℂ)) * g z = 0 ↔
    (m : ℂ) + z * deriv g z / g z = q
  rw [sub_eq_zero, ← div_eq_iff hgz, eq_sub_iff_add_eq']

/-- The cleared logarithmic equation is not a zero germ at any point. -/
theorem not_eventually_zero_logarithmicEquation {g : ℂ → ℂ} (hg : Entire g)
    (hg0 : g 0 ≠ 0) (hnc : ¬ ∃ c : ℂ, ∀ z, g z = c)
    (m : ℕ) (q a : ℂ) : ¬ ∀ᶠ z in 𝓝 a, logarithmicEquation m g q z = 0 := by
  intro hzero
  have hglobal : logarithmicEquation m g q = fun _ => (0 : ℂ) :=
    (show AnalyticOnNhd ℂ (logarithmicEquation m g q) univ from
      fun z _ => (entire_logarithmicEquation hg m q).analyticAt z).eq_of_eventuallyEq
        analyticOnNhd_const hzero
  have hprod : (q - (m : ℂ)) * g 0 = 0 := by
    simpa only [logarithmicEquation, zero_mul, zero_sub, neg_eq_zero] using congrFun hglobal 0
  have hqm : q = (m : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hg0)
  have hDlocal : ∀ᶠ z in 𝓝 (1 : ℂ), deriv g z = 0 := by
    filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 from one_ne_zero)] with z hz
    have hzg : z * deriv g z = 0 := by
      simpa [logarithmicEquation, hqm] using congrFun hglobal z
    exact (mul_eq_zero.mp hzg).resolve_left hz
  have hDglobal : deriv g = fun _ => (0 : ℂ) :=
    (show AnalyticOnNhd ℂ (deriv g) univ from
      fun z _ => hg.deriv.analyticAt z).eq_of_eventuallyEq analyticOnNhd_const hDlocal
  exact hnc ⟨g 0, fun z => is_const_of_deriv_eq_zero hg (fun u => congrFun hDglobal u) z 0⟩

/-- At a finite-valued point, the logarithmic formula is not a constant germ. -/
theorem not_eventually_constant_finiteLogarithmicValue {g : ℂ → ℂ} (hg : Entire g)
    (hg0 : g 0 ≠ 0) (hnc : ¬ ∃ c : ℂ, ∀ z, g z = c)
    (m : ℕ) {a : ℂ} (hga : g a ≠ 0) :
    ¬ ∀ᶠ z in 𝓝 a, finiteLogarithmicValue m g z = finiteLogarithmicValue m g a := by
  intro hconstant
  apply not_eventually_zero_logarithmicEquation hg hg0 hnc m (finiteLogarithmicValue m g a) a
  filter_upwards [hconstant, (hg a).continuousAt.eventually (isOpen_ne.mem_nhds hga)] with z hz hgz
  exact (logarithmicEquation_eq_zero_iff m _ hgz).mpr hz

/-- Every finite actual value has an analytic power coordinate with inverse. -/
theorem exists_finite_power_coordinate {f : ℂ → ℂ} (d : NormalizedFunction f)
    {a : ℂ} (hga : d.g a ≠ 0) :
    Nonempty (LocalPowerCoordinate (finiteLogarithmicValue d.multiplicity d.g) a) := by
  exact exists_local_power_coordinate_with_inverse
    (analyticAt_finiteLogarithmicValue d.entire d.multiplicity hga)
    (not_eventually_constant_finiteLogarithmicValue d.entire d.at_zero d.nonconstant
      d.multiplicity hga)

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.PoleCoordinates =====

section

/-!
# Analytic coordinates at poles

The reciprocal of a genuine simple pole extends analytically by zero and has
a nonzero derivative. It therefore has an analytic local inverse.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Filter
open scoped Topology
open MaxModulusPoints.Blueprint

/-- The reciprocal finite formula, extended by zero at zeros of the factor. -/
def reciprocalLogarithmicValue (m : ℕ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  if g z = 0 then 0 else (finiteLogarithmicValue m g z)⁻¹

theorem meromorphicOrderAt_reciprocalLogarithmicValue {g : ℂ → ℂ} (hg : Entire g)
    (hg0 : g 0 ≠ 0) (m : ℕ) {a : ℂ} (hga : g a = 0) :
    meromorphicOrderAt (reciprocalLogarithmicValue m g) a = 1 := by
  have hne : ∀ᶠ z in 𝓝[≠] a, g z ≠ 0 :=
    (hg.analyticAt a).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (not_eventually_zero_of_entire hg hg0 a)
  have heq : reciprocalLogarithmicValue m g =ᶠ[𝓝[≠] a]
      (finiteLogarithmicValue m g)⁻¹ := by
    filter_upwards [hne] with z hz
    simp [reciprocalLogarithmicValue, hz]
  calc
    meromorphicOrderAt (reciprocalLogarithmicValue m g) a =
        meromorphicOrderAt ((finiteLogarithmicValue m g)⁻¹) a := meromorphicOrderAt_congr heq
    _ = -meromorphicOrderAt (finiteLogarithmicValue m g) a := meromorphicOrderAt_inv
    _ = 1 := by rw [meromorphicOrderAt_finiteLogarithmicValue hg hg0 m hga]; rfl

/-- The reciprocal spherical coordinate is analytic at every pole. -/
theorem analyticAt_reciprocalLogarithmicValue {g : ℂ → ℂ} (hg : Entire g)
    (hg0 : g 0 ≠ 0) (m : ℕ) {a : ℂ} (hga : g a = 0) :
    AnalyticAt ℂ (reciprocalLogarithmicValue m g) a := by
  apply AnalyticAt.of_meromorphicOrderAt_pos
  · rw [meromorphicOrderAt_reciprocalLogarithmicValue hg hg0 m hga]
    exact WithTop.coe_lt_coe.mpr (show (0 : ℤ) < 1 from zero_lt_one)
  · simp [reciprocalLogarithmicValue, hga]

/-- A simple pole has a conformal reciprocal coordinate. -/
theorem deriv_reciprocalLogarithmicValue_ne_zero {g : ℂ → ℂ} (hg : Entire g)
    (hg0 : g 0 ≠ 0) (m : ℕ) {a : ℂ} (hga : g a = 0) :
    deriv (reciprocalLogarithmicValue m g) a ≠ 0 := by
  have hr := analyticAt_reciprocalLogarithmicValue hg hg0 m hga
  have horder : meromorphicOrderAt (deriv (reciprocalLogarithmicValue m g)) a = 0 := by
    apply meromorphicOrderAt_deriv (n := 0)
    · simp
    · simpa using meromorphicOrderAt_reciprocalLogarithmicValue hg hg0 m hga
  obtain ⟨c, hc, hlim⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero hr.deriv.meromorphicAt horder
  have heq : deriv (reciprocalLogarithmicValue m g) a = c :=
    tendsto_nhds_unique hr.deriv.continuousAt.continuousWithinAt.tendsto hlim
  intro hzero
  exact hc (heq.symm.trans hzero)

/-- The reciprocal at a pole has a local analytic power chart with inverse. -/
theorem exists_pole_power_coordinate {g : ℂ → ℂ} (hg : Entire g)
    (hg0 : g 0 ≠ 0) (m : ℕ) {a : ℂ} (hga : g a = 0) :
    Nonempty (LocalPowerCoordinate (reciprocalLogarithmicValue m g) a) := by
  apply exists_local_power_coordinate_with_inverse
    (analyticAt_reciprocalLogarithmicValue hg hg0 m hga)
  intro hconstant
  have hd : deriv (reciprocalLogarithmicValue m g) a = 0 := by
    rw [Filter.EventuallyEq.deriv_eq hconstant]
    exact deriv_const a _
  exact deriv_reciprocalLogarithmicValue_ne_zero hg hg0 m hga hd

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.SphericalCharts =====

section

/-!
# A spherical chart at infinity

The map sending zero to infinity and a nonzero parameter to its reciprocal
is a continuous injective value chart. Near a pole it represents the actual
spherical logarithmic derivative through the analytic reciprocal coordinate.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter Metric
open scoped Topology
open MaxModulusPoints.Blueprint

/-- The reciprocal chart, with its center assigned the spherical value infinity. -/
def infiniteValue (t : ℂ) : OnePoint ℂ :=
  if t = 0 then OnePoint.infty else (t⁻¹ : ℂ)

@[simp] theorem infiniteValue_zero : infiniteValue 0 = OnePoint.infty := by
  simp [infiniteValue]

theorem infiniteValue_injective : Function.Injective infiniteValue := by
  intro u v heq
  by_cases hu : u = 0
  · subst u
    by_cases hv : v = 0
    · exact hv.symm
    · simp [infiniteValue, hv] at heq
  · by_cases hv : v = 0
    · subst v
      simp [infiniteValue, hu] at heq
    · apply inv_injective
      exact OnePoint.coe_injective (by simpa only [infiniteValue, if_neg hu, if_neg hv] using heq)

theorem continuous_infiniteValue : Continuous infiniteValue := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    rw [continuousAt_iff_punctured_nhds, infiniteValue_zero]
    have hinv : Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] 0) (coclosedCompact ℂ) := by
      simpa only [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] using
        (Filter.tendsto_inv₀_nhdsNE_zero (α := ℂ))
    apply (OnePoint.tendsto_coe_infty.comp hinv).congr'
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    change z ≠ 0 at hz
    simp [infiniteValue, hz]
  · have hcont : ContinuousAt (fun z : ℂ => (z⁻¹ : ℂ) : ℂ → OnePoint ℂ) t :=
      OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ ht)
    apply hcont.congr
    filter_upwards [eventually_ne_nhds ht] with z hz
    simp [infiniteValue, hz]

/-- The analytic reciprocal represents the actual spherical value near a pole. -/
theorem eventually_logarithmicValue_eq_infiniteValue {g : ℂ → ℂ} (hg : Entire g)
    (hg0 : g 0 ≠ 0) (m : ℕ) {a : ℂ} (hga : g a = 0) :
    ∀ᶠ z in 𝓝 a, logarithmicValue m g z = infiniteValue (reciprocalLogarithmicValue m g z) := by
  have hrawne : ∀ᶠ z in 𝓝[≠] a, finiteLogarithmicValue m g z ≠ 0 := by
    apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      (meromorphicAt_finiteLogarithmicValue hg m a)).mp
    rw [meromorphicOrderAt_finiteLogarithmicValue hg hg0 m hga]
    exact WithTop.coe_ne_top
  filter_upwards [eventually_nhdsWithin_iff.mp hrawne] with z hz
  by_cases hgz : g z = 0
  · simp [logarithmicValue, reciprocalLogarithmicValue, infiniteValue, hgz]
  · have hza : z ≠ a := by
      intro heq
      exact hgz (heq ▸ hga)
    have hrawz : finiteLogarithmicValue m g z ≠ 0 := hz hza
    have hrawz' : (m : ℂ) + z * deriv g z / g z ≠ 0 := hrawz
    simp [logarithmicValue, reciprocalLogarithmicValue, infiniteValue, hgz,
      finiteLogarithmicValue, hrawz']

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.ValueCoordinates =====

section

/-!
# Uniform local value coordinates

Finite centers use translation; infinity uses reciprocation. In either case,
the actual logarithmic derivative is represented by an injective spherical
value chart applied to a nonconstant analytic germ vanishing at the root.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter
open scoped Topology
open MaxModulusPoints.Blueprint

/-- A value chart centered at a finite or infinite spherical value. -/
def centeredValue (p : OnePoint ℂ) (t : ℂ) : OnePoint ℂ :=
  p.elim (infiniteValue t) (fun q => ((q + t : ℂ) : OnePoint ℂ))

@[simp] theorem centeredValue_zero (p : OnePoint ℂ) : centeredValue p 0 = p := by
  cases p using OnePoint.rec <;> simp [centeredValue]

theorem continuous_centeredValue (p : OnePoint ℂ) : Continuous (centeredValue p) := by
  cases p using OnePoint.rec with
  | infty => exact continuous_infiniteValue
  | coe q => exact OnePoint.continuous_coe.comp (continuous_const.add continuous_id)

theorem centeredValue_injective (p : OnePoint ℂ) : Function.Injective (centeredValue p) := by
  cases p using OnePoint.rec with
  | infty => exact infiniteValue_injective
  | coe q =>
    intro u v heq
    exact add_left_cancel (OnePoint.coe_injective heq)

/-- The finite analytic coordinate of the logarithmic derivative in a value chart. -/
def localValueFunction (m : ℕ) (g : ℂ → ℂ) (p : OnePoint ℂ) (z : ℂ) : ℂ :=
  p.elim (reciprocalLogarithmicValue m g z) (fun q => finiteLogarithmicValue m g z - q)

theorem nonconstant_reflected {g : ℂ → ℂ} (hnc : ¬ ∃ c : ℂ, ∀ z, g z = c) :
    ¬ ∃ c : ℂ, ∀ z, reflected g z = c := by
  rintro ⟨c, hc⟩
  apply hnc
  refine ⟨star c, fun z => ?_⟩
  simpa [reflected] using congrArg star (hc (star z))

/-- Every physical root has a power coordinate representing its actual spherical
value, including roots over the omitted value and poles over infinity. -/
theorem exists_logarithmic_power_coordinate {g : ℂ → ℂ} (hg : Entire g)
    (hg0 : g 0 ≠ 0) (hnc : ¬ ∃ c : ℂ, ∀ z, g z = c)
    (m : ℕ) {a : ℂ} {p : OnePoint ℂ} (hvalue : logarithmicValue m g a = p) :
    ∃ c : LocalPowerCoordinate (localValueFunction m g p) a,
      localValueFunction m g p a = 0 ∧
      ∀ᶠ z in 𝓝 a, logarithmicValue m g z = centeredValue p (localValueFunction m g p z) := by
  cases p using OnePoint.rec with
  | infty =>
    have hga : g a = 0 := by
      by_contra hga
      simp [logarithmicValue, hga] at hvalue
    obtain ⟨c⟩ := exists_pole_power_coordinate hg hg0 m hga
    exact ⟨c, by simp [localValueFunction, reciprocalLogarithmicValue, hga],
      eventually_logarithmicValue_eq_infiniteValue hg hg0 m hga⟩
  | coe p =>
    have hga : g a ≠ 0 := by
      intro hga
      simp [logarithmicValue, hga] at hvalue
    have hfinite : finiteLogarithmicValue m g a = p :=
      OnePoint.coe_injective (by simpa [logarithmicValue, hga, finiteLogarithmicValue] using hvalue)
    have han : AnalyticAt ℂ (fun z => finiteLogarithmicValue m g z - p) a :=
      (analyticAt_finiteLogarithmicValue hg m hga).sub analyticAt_const
    have hnonconstant : ¬ ∀ᶠ z in 𝓝 a,
        finiteLogarithmicValue m g z - p = finiteLogarithmicValue m g a - p := by
      intro hconstant
      apply not_eventually_constant_finiteLogarithmicValue hg hg0 hnc m hga
      exact hconstant.mono (fun _ hz => by
        simpa only [sub_add_cancel] using congrArg (fun w : ℂ => w + p) hz)
    obtain ⟨c⟩ := exists_local_power_coordinate_with_inverse han hnonconstant
    refine ⟨c, sub_eq_zero.mpr hfinite, ?_⟩
    filter_upwards [(hg a).continuousAt.eventually (isOpen_ne.mem_nhds hga)] with z hgz
    change logarithmicValue m g z = ((p + (finiteLogarithmicValue m g z - p) : ℂ) : OnePoint ℂ)
    rw [logarithmicValue, if_neg hgz]
    congr 1
    change (m : ℂ) + z * deriv g z / g z = p + ((m : ℂ) + z * deriv g z / g z - p)
    ring

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.SphericalInverseRoots =====

section

/-!
# Exact inverse families in spherical value charts

A finite collection of local orders has one positive common power. Each local
analytic power coordinate then gives an exact finite family of physical roots
over that common parameter in either a finite or an infinite value chart.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter Metric
open scoped Topology

universe u

/-- A finite collection of positive orders admits a positive common power. -/
theorem exists_common_power {ι : Type u} [Finite ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) : ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ k : ℕ, 0 < k ∧ N = k * n i := by
  classical
  letI := Fintype.ofFinite ι
  let N : ℕ := ∏ i, n i
  have hN : 0 < N := Finset.prod_pos (fun i _ => hn i)
  refine ⟨N, hN, ?_⟩
  intro i
  have hdvd : n i ∣ N := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have hNzero : N = 0 := by simpa only [hzero, mul_zero] using hk
    exact (Nat.ne_of_gt hN) hNzero
  exact ⟨k, hkpos, hk.trans (mul_comm _ _)⟩

/-- The exact local inverse-root family also enumerates the actual spherical
values when an injective value chart represents the analytic germ. -/
theorem exists_exact_spherical_inverse_family {h : ℂ → ℂ} {a : ℂ}
    (c : LocalPowerCoordinate h a) (hzero : h a = 0)
    (A : ℂ → OnePoint ℂ) (p : OnePoint ℂ)
    (hrep : ∀ᶠ z in 𝓝 a, A z = centeredValue p (h z))
    {k : ℕ} (hk : 0 < k) :
    ∃ (U : Set ℂ) (δ : ℝ), IsOpen U ∧ a ∈ U ∧ 0 < δ ∧
      ∀ t ∈ ball (0 : ℂ) δ,
        {z ∈ U | A z = centeredValue p (t ^ (k * c.order))} =
          range (fun ζ : PowerRootIndex c.order => inverseRoot c k ζ t) := by
  classical
  obtain ⟨r, hr, hrepball⟩ := nhds_basis_ball.eventually_iff.mp hrep
  obtain ⟨U₀, δ₀, hU₀, haU₀, hδ₀, hexact⟩ := exists_exact_inverse_root_family c hk
  have hrootrep : ∀ ζ : PowerRootIndex c.order, ∀ᶠ t in 𝓝 (0 : ℂ),
      inverseRoot c k ζ t ∈ ball a r := by
    intro ζ
    apply (analyticAt_inverseRoot c hk ζ).continuousAt.eventually
    rw [inverseRoot_center c hk ζ]
    exact ball_mem_nhds a hr
  have hparams : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ ball 0 δ₀ ∧
      ∀ ζ : PowerRootIndex c.order, inverseRoot c k ζ t ∈ ball a r :=
    Filter.Eventually.and (ball_mem_nhds 0 hδ₀) (eventually_all.mpr hrootrep)
  obtain ⟨δ, hδ, hsmall⟩ := nhds_basis_ball.eventually_iff.mp hparams
  refine ⟨U₀ ∩ ball a r, δ, hU₀.inter isOpen_ball,
    ⟨haU₀, mem_ball_self hr⟩, hδ, ?_⟩
  intro t ht
  have hexactt := hexact t (hsmall ht).1
  ext z
  constructor
  · rintro ⟨⟨hzU₀, hzrep⟩, hzvalue⟩
    have hcoord : h z = t ^ (k * c.order) := centeredValue_injective p
      ((hrepball hzrep).symm.trans hzvalue)
    rw [← hexactt]
    exact ⟨hzU₀, by simpa only [hzero, zero_add] using hcoord⟩
  · rintro ⟨ζ, rfl⟩
    have hzbase : inverseRoot c k ζ t ∈ {z ∈ U₀ | h z = h a + t ^ (k * c.order)} := by
      rw [hexactt]
      exact mem_range_self ζ
    have hzrep := (hsmall ht).2 ζ
    refine ⟨⟨hzbase.1, hzrep⟩, ?_⟩
    exact (hrepball hzrep).trans (congrArg (centeredValue p)
      (by simpa only [hzero, zero_add] using hzbase.2))

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.LocalFamilies =====

section

/-!
# Exact finite common-power families

Compact capture and local power coordinates enumerate every nearby physical
pair at the same common-power parameter. Indices may repeat physical pairs.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter Metric
open scoped Topology
open MaxModulusPoints.Blueprint

/-- A finite physical family with exact nearby capture in a spherical value chart. -/
structure CommonPowerFamily {f : ℂ → ℂ} (d : NormalizedFunction f)
    (s : ℂ) (p : OnePoint ℂ) where
  exponent : ℕ
  exponent_pos : 0 < exponent
  index : Type
  finite_index : Finite index
  pair : index → ℂ → ℂ × ℂ
  analytic_pair : ∀ i, AnalyticAt ℂ (pair i) 0
  central_pair : ∀ i, pair i 0 ∈ physicalFiber d s p
  central_capture : ∀ v ∈ physicalFiber d s p, ∃ i, pair i 0 = v
  radius : ℝ
  radius_pos : 0 < radius
  neighborhood : Set (ℂ × OnePoint ℂ)
  open_neighborhood : IsOpen neighborhood
  center_mem : (s, p) ∈ neighborhood
  forward : ∀ i t, t ∈ ball 0 radius →
    pair i t ∈ physicalFiber d ((pair i t).1 * (pair i t).2)
      (centeredValue p (t ^ exponent))
  capture : ∀ y ∈ neighborhood, ∀ t ∈ ball 0 radius,
    centeredValue p (t ^ exponent) = y.2 →
      ∀ v ∈ physicalFiber d y.1 y.2, ∃ i, pair i t = v

/-- Every target away from the omitted value has an exact finite physical family,
including targets over infinity and targets with empty central fiber. -/
theorem exists_common_power_family {f : ℂ → ℂ} (d : NormalizedFunction f)
    {s : ℂ} (hs : s ≠ 0) (p : OnePoint ℂ)
    (hp : p ≠ ((d.multiplicity : ℂ) : OnePoint ℂ)) :
    Nonempty (CommonPowerFamily d s p) := by
  classical
  let I := physicalFiber d s p
  letI : Fintype I := (finite_physicalFiber d hs p hp).fintype
  have hAchart (i : I) := exists_logarithmic_power_coordinate d.entire d.at_zero
    d.nonconstant d.multiplicity i.property.2.1
  have hBchart (i : I) := exists_logarithmic_power_coordinate
    (entire_reflected d.entire) (reflected_zero_ne d.at_zero)
    (nonconstant_reflected d.nonconstant) d.multiplicity i.property.2.2
  choose cA hcA0 hcArep using hAchart
  choose cB hcB0 hcBrep using hBchart
  let orders : I × Bool → ℕ := fun ib => if ib.2 then (cA ib.1).order else (cB ib.1).order
  have horders : ∀ ib, 0 < orders ib := by
    rintro ⟨i, b⟩
    cases b <;> simp only [orders, Bool.false_eq_true, ite_false, ite_true]
    · exact (cB i).order_pos
    · exact (cA i).order_pos
  obtain ⟨N, hN, hcommon⟩ := exists_common_power orders horders
  choose k hkpos hkN using hcommon
  have hNA (i : I) : N = k (i, true) * (cA i).order := by simpa [orders] using hkN (i, true)
  have hNB (i : I) : N = k (i, false) * (cB i).order := by simpa [orders] using hkN (i, false)
  have hAfamily (i : I) := exists_exact_spherical_inverse_family (cA i) (hcA0 i)
    (logarithmicValue d.multiplicity d.g) p (hcArep i) (hkpos (i, true))
  have hBfamily (i : I) := exists_exact_spherical_inverse_family (cB i) (hcB0 i)
    (logarithmicValue d.multiplicity (reflected d.g)) p (hcBrep i) (hkpos (i, false))
  choose UA δA hUA haA hδA hexactA using hAfamily
  choose UB δB hUB haB hδB hexactB using hBfamily
  have hparams : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i : I,
      t ∈ ball 0 (δA i) ∧ t ∈ ball 0 (δB i) := by
    apply eventually_all.mpr
    intro i
    exact Filter.Eventually.and (ball_mem_nhds 0 (hδA i)) (ball_mem_nhds 0 (hδB i))
  obtain ⟨δ, hδ, hsmall⟩ := nhds_basis_ball.eventually_iff.mp hparams
  let O : Set (ℂ × ℂ) := ⋃ i : I, UA i ×ˢ UB i
  have hO : IsOpen O := isOpen_iUnion (fun i => (hUA i).prod (hUB i))
  have hcover : physicalFiber d s p ⊆ O := by
    intro v hv
    exact mem_iUnion.mpr ⟨⟨v, hv⟩, haA ⟨v, hv⟩, haB ⟨v, hv⟩⟩
  obtain ⟨W, hW, hcenter, hcapture⟩ := exists_neighborhood_capturing_fiber d s p hp O hO hcover
  let J := Σ i : I, PowerRootIndex (cA i).order × PowerRootIndex (cB i).order
  let P : J → ℂ → ℂ × ℂ := fun j t =>
    (inverseRoot (cA j.1) (k (j.1, true)) j.2.1 t,
      inverseRoot (cB j.1) (k (j.1, false)) j.2.2 t)
  have hP0 (j : J) : P j 0 = j.1.val := by
    apply Prod.ext
    · exact inverseRoot_center (cA j.1) (hkpos (j.1, true)) j.2.1
    · exact inverseRoot_center (cB j.1) (hkpos (j.1, false)) j.2.2
  refine ⟨{
    exponent := N
    exponent_pos := hN
    index := J
    finite_index := inferInstance
    pair := P
    analytic_pair := fun j => (analyticAt_inverseRoot (cA j.1) (hkpos (j.1, true)) j.2.1).prod
      (analyticAt_inverseRoot (cB j.1) (hkpos (j.1, false)) j.2.2)
    central_pair := fun j => hP0 j ▸ j.1.property
    central_capture := ?_
    radius := δ
    radius_pos := hδ
    neighborhood := W
    open_neighborhood := hW
    center_mem := hcenter
    forward := ?_
    capture := ?_ }⟩
  · intro v hv
    let i : I := ⟨v, hv⟩
    let ζA : PowerRootIndex (cA i).order :=
      ⟨1, Polynomial.one_mem_nthRootsFinset (cA i).order_pos⟩
    let ζB : PowerRootIndex (cB i).order :=
      ⟨1, Polynomial.one_mem_nthRootsFinset (cB i).order_pos⟩
    exact ⟨⟨i, ζA, ζB⟩, hP0 ⟨i, ζA, ζB⟩⟩
  · intro j t ht
    have hAmem : inverseRoot (cA j.1) (k (j.1, true)) j.2.1 t ∈
        {z ∈ UA j.1 | logarithmicValue d.multiplicity d.g z =
          centeredValue p (t ^ (k (j.1, true) * (cA j.1).order))} := by
      rw [hexactA j.1 t (hsmall ht j.1).1]
      exact mem_range_self j.2.1
    have hBmem : inverseRoot (cB j.1) (k (j.1, false)) j.2.2 t ∈
        {z ∈ UB j.1 | logarithmicValue d.multiplicity (reflected d.g) z =
          centeredValue p (t ^ (k (j.1, false) * (cB j.1).order))} := by
      rw [hexactB j.1 t (hsmall ht j.1).2]
      exact mem_range_self j.2.2
    exact ⟨rfl, by simpa only [← hNA j.1] using hAmem.2,
      by simpa only [← hNB j.1] using hBmem.2⟩
  · intro y hy t ht hvalue v hv
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcapture y hy hv)
    have hAmem : v.1 ∈ {z ∈ UA i | logarithmicValue d.multiplicity d.g z =
        centeredValue p (t ^ (k (i, true) * (cA i).order))} :=
      ⟨hi.1, by rw [← hNA i]; exact hv.2.1.trans hvalue.symm⟩
    have hBmem : v.2 ∈ {z ∈ UB i | logarithmicValue d.multiplicity (reflected d.g) z =
        centeredValue p (t ^ (k (i, false) * (cB i).order))} :=
      ⟨hi.2, by rw [← hNB i]; exact hv.2.2.trans hvalue.symm⟩
    rw [hexactA i t (hsmall ht i).1] at hAmem
    rw [hexactB i t (hsmall ht i).2] at hBmem
    obtain ⟨ζA, hζA⟩ := hAmem
    obtain ⟨ζB, hζB⟩ := hBmem
    exact ⟨⟨i, ζA, ζB⟩, Prod.ext hζA hζB⟩

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.Stabilization =====

section

/-!
# Stabilizing finite physical families

Isolated zeros stabilize every comparison in a finite family of analytic germs.
Cardinalities are taken after identifying equal physical pairs, so repeated
indices do not affect the count.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter Metric
open scoped Topology
open MaxModulusPoints.Blueprint

universe u v w

/-- All comparisons in a finite analytic family agree with their germ comparison
on one common punctured disk. -/
theorem analytic_comparisons_stabilize {ι : Type u} [Finite ι]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F G : ι → ℂ → E) (hF : ∀ i, AnalyticAt ℂ (F i) 0)
    (hG : ∀ i, AnalyticAt ℂ (G i) 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i t, t ∈ ball 0 δ → t ≠ 0 →
      (F i t = G i t ↔ ∀ᶠ u in 𝓝 (0 : ℂ), F i u = G i u) := by
  have hlocal : ∀ i, ∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 →
      (F i t = G i t ↔ ∀ᶠ u in 𝓝 (0 : ℂ), F i u = G i u) := by
    intro i
    rcases (hF i).eventually_eq_or_eventually_ne (hG i) with heq | hne
    · filter_upwards [heq] with t ht
      exact fun _ => ⟨fun _ => heq, fun _ => ht⟩
    · have hnot : ¬ ∀ᶠ u in 𝓝 (0 : ℂ), F i u = G i u := by
        intro heq
        have hfalse := (heq.filter_mono nhdsWithin_le_nhds).and hne
        exact hfalse.exists.elim fun _ h => h.2 h.1
      filter_upwards [eventually_nhdsWithin_iff.mp hne] with t ht hzero
      exact ⟨fun heq => False.elim (ht hzero heq), fun heq => False.elim (hnot heq)⟩
  obtain ⟨δ, hδ, hcomp⟩ := nhds_basis_ball.eventually_iff.mp
    (eventually_all.mpr hlocal)
  exact ⟨δ, hδ, fun i t ht hzero => hcomp ht i hzero⟩

/-- A finite family's equality relation is constant on a punctured disk.
An equality there also implies equality of the central physical values. -/
theorem analytic_family_stabilizes {ι : Type u} [Finite ι]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : ι → ℂ → E) (hP : ∀ i, AnalyticAt ℂ (P i) 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j t, t ∈ ball 0 δ → t ≠ 0 →
      (P i t = P j t ↔ ∀ᶠ u in 𝓝 (0 : ℂ), P i u = P j u) ∧
      (P i t = P j t → P i 0 = P j 0) := by
  obtain ⟨δ, hδ, hcomp⟩ := analytic_comparisons_stabilize
    (fun ij : ι × ι => P ij.1) (fun ij => P ij.2)
    (fun ij => hP ij.1) (fun ij => hP ij.2)
  refine ⟨δ, hδ, ?_⟩
  intro i j t ht hzero
  have h := hcomp (i, j) t ht hzero
  exact ⟨h, fun heq => Filter.EventuallyEq.eq_of_nhds (h.mp heq)⟩

/-- If equality in a second image implies equality in the first, the first
image has no larger cardinality. -/
theorem encard_image_le_of_kernel_imp {ι : Type u} {α : Type v} {β : Type w}
    (P : ι → α) (Q : ι → β) (I : Set ι)
    (h : ∀ i ∈ I, ∀ j ∈ I, Q i = Q j → P i = P j) :
    (P '' I).encard ≤ (Q '' I).encard := by
  classical
  let r : (P '' I) → ι := fun x => x.property.choose
  have hrI (x : P '' I) : r x ∈ I := x.property.choose_spec.1
  have hrP (x : P '' I) : P (r x) = x := x.property.choose_spec.2
  let e : (P '' I) → (Q '' I) := fun x => ⟨Q (r x), r x, hrI x, rfl⟩
  exact ENat.card_le_card_of_injective (f := e) (by
    intro x y heq
    apply Subtype.ext
    calc
      (x : α) = P (r x) := (hrP x).symm
      _ = P (r y) := h _ (hrI x) _ (hrI y) (congrArg Subtype.val heq)
      _ = (y : α) := hrP y)

/-- Equal kernels give equal counts of distinct physical values. -/
theorem encard_image_eq_of_same_kernel {ι : Type u} {α : Type v} {β : Type w}
    (P : ι → α) (Q : ι → β) (I : Set ι)
    (h : ∀ i ∈ I, ∀ j ∈ I, P i = P j ↔ Q i = Q j) :
    (P '' I).encard = (Q '' I).encard := by
  apply le_antisymm
  · exact encard_image_le_of_kernel_imp P Q I fun i hi j hj => (h i hi j hj).mpr
  · exact encard_image_le_of_kernel_imp Q P I fun i hi j hj => (h i hi j hj).mp

/-- Forward validity and capture at the same parameter give the exact physical
fiber, rather than a list counted with multiplicity. -/
theorem physicalFiber_eq_image {f : ℂ → ℂ} (d : NormalizedFunction f)
    {ι : Type u} (P : ι → ℂ × ℂ) (q : OnePoint ℂ) (s : ℂ)
    (hvalid : ∀ i, P i ∈ physicalFiber d ((P i).1 * (P i).2) q)
    (hcapture : ∀ v, v ∈ physicalFiber d s q → ∃ i, P i = v) :
    physicalFiber d s q = P '' {i | (P i).1 * (P i).2 = s} := by
  ext v
  constructor
  · intro hv
    obtain ⟨i, rfl⟩ := hcapture v hv
    exact ⟨i, hv.1, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    change (P i).1 * (P i).2 = s at hi
    rw [← hi]
    exact hvalid i

/-- Stabilized product filters and physical equalities give constant distinct
fiber counts along a punctured branch. -/
theorem physical_counts_eq_of_stabilized_comparisons {ι : Type u}
    (P Q : ι → ℂ × ℂ) (j : ι)
    (hproduct : ∀ i, (P i).1 * (P i).2 = (P j).1 * (P j).2 ↔
      (Q i).1 * (Q i).2 = (Q j).1 * (Q j).2)
    (hpairs : ∀ i k, P i = P k ↔ Q i = Q k) :
    (P '' {i | (P i).1 * (P i).2 = (P j).1 * (P j).2}).encard =
      (Q '' {i | (Q i).1 * (Q i).2 = (Q j).1 * (Q j).2}).encard := by
  have hI : {i | (P i).1 * (P i).2 = (P j).1 * (P j).2} =
      {i | (Q i).1 * (Q i).2 = (Q j).1 * (Q j).2} := by
    ext i
    exact hproduct i
  rw [hI]
  exact encard_image_eq_of_same_kernel P Q _ fun i _ k _ => hpairs i k

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.ValueWindows =====

section

/-!
# Matched spherical value windows

The image of a centered parameter disk is an open spherical neighborhood.
Matching its radius with a positive integral power ensures that every parameter
root over the window lies inside the same disk.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Metric

theorem infiniteValue_image_ball {r : ℝ} (hr : 0 < r) :
    infiniteValue '' ball (0 : ℂ) r =
      (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) r⁻¹)ᶜ := by
  have hmem (q : ℂ) : (q : OnePoint ℂ) ∈ infiniteValue '' ball (0 : ℂ) r ↔
      q ≠ 0 ∧ ‖q⁻¹‖ < r := by
    constructor
    · rintro ⟨t, ht, heq⟩
      have ht0 : t ≠ 0 := by
        intro hzero
        simp [infiniteValue, hzero] at heq
      have hinv : t⁻¹ = q := OnePoint.coe_injective
        (by simpa [infiniteValue, ht0] using heq)
      have htq : t = q⁻¹ := by rw [← hinv, inv_inv]
      exact ⟨hinv ▸ inv_ne_zero ht0, by simpa [htq] using ht⟩
    · rintro ⟨hq, hnorm⟩
      exact ⟨q⁻¹, by simpa using hnorm, by simp [infiniteValue, inv_ne_zero hq]⟩
  ext p
  cases p using OnePoint.rec with
  | infty =>
    constructor
    · intro _
      exact OnePoint.infty_notMem_image_coe
    · intro _
      exact ⟨0, mem_ball_self hr, infiniteValue_zero⟩
  | coe q =>
    have hright : (q : OnePoint ℂ) ∉ ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) r⁻¹ ↔
        r⁻¹ < ‖q‖ := by
      simp only [mem_image, OnePoint.coe_eq_coe, exists_eq_right, mem_closedBall, dist_zero_right, not_le]
    rw [hmem]
    change (q ≠ 0 ∧ ‖q⁻¹‖ < r) ↔
      (q : OnePoint ℂ) ∉ ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) r⁻¹
    rw [hright]
    constructor
    · rintro ⟨hq, hnorm⟩
      exact (inv_lt_comm₀ (norm_pos_iff.mpr hq) hr).mp (by simpa using hnorm)
    · intro hnorm
      have hqpos : 0 < ‖q‖ := (inv_pos.mpr hr).trans hnorm
      exact ⟨norm_pos_iff.mp hqpos, by
        simpa using (inv_lt_comm₀ hqpos hr).mpr hnorm⟩

theorem isOpen_centeredValue_image_ball (p : OnePoint ℂ) {r : ℝ} (hr : 0 < r) :
    IsOpen (centeredValue p '' ball (0 : ℂ) r) := by
  cases p using OnePoint.rec with
  | infty =>
    change IsOpen (infiniteValue '' ball (0 : ℂ) r)
    rw [infiniteValue_image_ball hr]
    exact OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
  | coe q =>
    change IsOpen ((fun t : ℂ => ((q + t : ℂ) : OnePoint ℂ)) '' ball (0 : ℂ) r)
    have hopen : IsOpen (((↑) : ℂ → OnePoint ℂ) '' ((q + ·) '' ball (0 : ℂ) r)) :=
      OnePoint.isOpen_image_coe.mpr (isOpenMap_add_left q _ isOpen_ball)
    simpa only [image_image, Function.comp_def] using hopen

/-- Every target in the matched value window has a parameter root in the disk. -/
theorem exists_parameter_in_matched_window (p : OnePoint ℂ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ) {q : OnePoint ℂ}
    (hq : q ∈ centeredValue p '' ball (0 : ℂ) (δ ^ N)) :
    ∃ t ∈ ball (0 : ℂ) δ, centeredValue p (t ^ N) = q := by
  obtain ⟨u, hu, huq⟩ := hq
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq u hN
  refine ⟨t, ?_, by rw [ht]; exact huq⟩
  have hnorm : ‖t‖ ^ N < δ ^ N := by
    rw [← norm_pow, ht]
    simpa using hu
  have htδ := (pow_lt_pow_iff_left₀ (norm_nonneg t) hδ.le (Nat.ne_of_gt hN)).mp hnorm
  simpa using htδ

/-- Every parameter root of a target in the matched window lies in the disk. -/
theorem parameter_mem_of_matched_window (p : OnePoint ℂ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ) {t : ℂ}
    (ht : centeredValue p (t ^ N) ∈ centeredValue p '' ball (0 : ℂ) (δ ^ N)) :
    t ∈ ball (0 : ℂ) δ := by
  obtain ⟨u, hu, heq⟩ := ht
  have hequal : u = t ^ N := centeredValue_injective p heq
  have hnorm : ‖t‖ ^ N < δ ^ N := by
    rw [← norm_pow, ← hequal]
    simpa using hu
  simpa using (pow_lt_pow_iff_left₀ (norm_nonneg t) hδ.le (Nat.ne_of_gt hN)).mp hnorm

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.ExactCovers =====

section

/-!
# Exact covers of the whole local actual image

The product and value windows are shrunk together with the parameter radius.
Every full raw open-disk image stays in the final window, and every actual
target there is captured at each of its common-power parameters.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter Metric
open scoped Topology
open MaxModulusPoints.Blueprint

/-- The occupied actual targets, without any regularity requirement. -/
def actualTargets {f : ℂ → ℂ} (d : NormalizedFunction f) : Set (ℂ × OnePoint ℂ) :=
  {y | (physicalFiber d y.1 y.2).Nonempty}

namespace CommonPowerFamily

variable {f : ℂ → ℂ} {d : NormalizedFunction f} {s : ℂ} {p : OnePoint ℂ}
    (C : CommonPowerFamily d s p)

def productFunction (i : C.index) (t : ℂ) : ℂ := (C.pair i t).1 * (C.pair i t).2

def rawTarget (i : C.index) (t : ℂ) : ℂ × OnePoint ℂ :=
  (C.productFunction i t, centeredValue p (t ^ C.exponent))

theorem analyticAt_productFunction (i : C.index) : AnalyticAt ℂ (C.productFunction i) 0 :=
  (analyticAt_fst.comp (C.analytic_pair i)).mul (analyticAt_snd.comp (C.analytic_pair i))

@[simp] theorem productFunction_zero (i : C.index) : C.productFunction i 0 = s :=
  (C.central_pair i).1

@[simp] theorem rawTarget_zero (i : C.index) : C.rawTarget i 0 = (s, p) := by
  simp [rawTarget, C.exponent_pos.ne']

/-- Exact same-parameter capture counts the image of the product-filtered
physical indices, so repeated indices contribute only once. -/
theorem physicalFiber_eq_image {t : ℂ} (ht : t ∈ ball 0 C.radius)
    {y : ℂ × OnePoint ℂ} (hy : y ∈ C.neighborhood)
    (hvalue : centeredValue p (t ^ C.exponent) = y.2) :
    physicalFiber d y.1 y.2 = (fun i => C.pair i t) '' {i | C.productFunction i t = y.1} := by
  apply FiberContinuation.physicalFiber_eq_image
  · intro i
    simpa only [hvalue] using C.forward i t ht
  · exact C.capture y hy t ht hvalue

/-- The total actual image has an exact finite cover by full raw open-disk
images, with arbitrarily small allowed parameter radius. -/
theorem exists_exact_local_image_cover {r : ℝ} (hr : 0 < r) :
    ∃ (δ : ℝ) (W : Set (ℂ × OnePoint ℂ)), 0 < δ ∧ δ ≤ r ∧ δ ≤ C.radius ∧
      IsOpen W ∧ (s, p) ∈ W ∧ W ⊆ C.neighborhood ∧
      (∀ i, AnalyticOnNhd ℂ (C.pair i) (ball 0 δ)) ∧
      actualTargets d ∩ W = ⋃ i, C.rawTarget i '' ball 0 δ := by
  letI := C.finite_index
  obtain ⟨U, V, hU, hV, hsU, hpV, hUV⟩ := isOpen_prod_iff.mp C.open_neighborhood s p C.center_mem
  have hproduct : ∀ i, ∀ᶠ t in 𝓝 (0 : ℂ), C.productFunction i t ∈ U := by
    intro i
    apply (C.analyticAt_productFunction i).continuousAt.eventually
    change U ∈ 𝓝 (C.productFunction i 0)
    rw [C.productFunction_zero]
    exact hU.mem_nhds hsU
  have hvalue : ∀ᶠ t in 𝓝 (0 : ℂ), centeredValue p (t ^ C.exponent) ∈ V := by
    apply ((continuous_centeredValue p).comp (continuous_id.pow C.exponent)).continuousAt.eventually
    change V ∈ 𝓝 (centeredValue p ((0 : ℂ) ^ C.exponent))
    rw [zero_pow C.exponent_pos.ne', centeredValue_zero]
    exact hV.mem_nhds hpV
  have hparams : ∀ᶠ t in 𝓝 (0 : ℂ),
      (∀ i, C.productFunction i t ∈ U ∧ AnalyticAt ℂ (C.pair i) t) ∧
      centeredValue p (t ^ C.exponent) ∈ V := by
    apply Filter.Eventually.and _ hvalue
    apply eventually_all.mpr
    intro i
    exact (hproduct i).and (C.analytic_pair i).eventually_analyticAt
  obtain ⟨η, hη, hsmall⟩ := nhds_basis_ball.eventually_iff.mp hparams
  let δ : ℝ := min η (min C.radius r)
  have hδ : 0 < δ := lt_min hη (lt_min C.radius_pos hr)
  have hδη : δ ≤ η := min_le_left _ _
  have hδC : δ ≤ C.radius := (min_le_right _ _).trans (min_le_left _ _)
  have hδr : δ ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  let W : Set (ℂ × OnePoint ℂ) := U ×ˢ (centeredValue p '' ball (0 : ℂ) (δ ^ C.exponent))
  have hW : IsOpen W := hU.prod (isOpen_centeredValue_image_ball p (pow_pos hδ _))
  have hcenter : (s, p) ∈ W :=
    ⟨hsU, 0, mem_ball_self (pow_pos hδ _), centeredValue_zero p⟩
  have hWsub : W ⊆ C.neighborhood := by
    intro y hy
    obtain ⟨t, ht, htarget⟩ := exists_parameter_in_matched_window p C.exponent_pos hδ hy.2
    apply hUV
    exact ⟨hy.1, htarget ▸ (hsmall (ball_subset_ball hδη ht)).2⟩
  have hrawW (i : C.index) (t : ℂ) (ht : t ∈ ball 0 δ) : C.rawTarget i t ∈ W := by
    have htδ : ‖t‖ < δ := by simpa using ht
    have hpower : t ^ C.exponent ∈ ball (0 : ℂ) (δ ^ C.exponent) := by
      have := (pow_lt_pow_iff_left₀ (norm_nonneg t) hδ.le C.exponent_pos.ne').mpr htδ
      simpa only [mem_ball, dist_zero_right, norm_pow] using this
    exact ⟨(hsmall (ball_subset_ball hδη ht)).1 i |>.1, t ^ C.exponent, hpower, rfl⟩
  refine ⟨δ, W, hδ, hδr, hδC, hW, hcenter, hWsub, ?_, ?_⟩
  · intro i t ht
    exact ((hsmall (ball_subset_ball hδη ht)).1 i).2
  · ext y
    constructor
    · rintro ⟨⟨v, hv⟩, hy⟩
      obtain ⟨t, ht, hvalue⟩ := exists_parameter_in_matched_window p C.exponent_pos hδ hy.2
      obtain ⟨i, hi⟩ := C.capture y (hWsub hy) t (ball_subset_ball hδC ht) hvalue v hv
      refine mem_iUnion.mpr ⟨i, t, ht, ?_⟩
      apply Prod.ext
      · change (C.pair i t).1 * (C.pair i t).2 = y.1
        rw [hi]
        exact hv.1
      · exact hvalue
    · intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      obtain ⟨t, ht, rfl⟩ := hi
      exact ⟨⟨C.pair i t, C.forward i t (ball_subset_ball hδC ht)⟩, hrawW i t ht⟩

end CommonPowerFamily

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.ClosedBranches =====

section

/-!
# Relative closedness of finite raw branch unions

The value coordinate bounds every representing parameter strictly inside its
disk. Compactness of a smaller closed parameter disk then closes any finite
subunion of raw images inside the full open value cylinder.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter Metric
open scoped Topology
open MaxModulusPoints.Blueprint

universe u

theorem mem_closure_inter_of_isOpen {X : Type u} [TopologicalSpace X]
    {A V : Set X} {x : X} (hx : x ∈ closure A) (hV : IsOpen V) (hxV : x ∈ V) :
    x ∈ closure (A ∩ V) := by
  apply _root_.mem_closure_iff.mpr
  intro U hU hxU
  obtain ⟨z, hzUV, hzA⟩ := _root_.mem_closure_iff.mp hx (U ∩ V) (hU.inter hV) ⟨hxU, hxV⟩
  exact ⟨z, hzUV.1, hzA, hzUV.2⟩

namespace CommonPowerFamily

variable {f : ℂ → ℂ} {d : NormalizedFunction f} {s : ℂ} {p : OnePoint ℂ}
    (C : CommonPowerFamily d s p)

/-- A subunion of the full raw parameter-disk images. -/
def rawBranchUnion (J : Set C.index) (δ : ℝ) : Set (ℂ × OnePoint ℂ) :=
  ⋃ i : J, C.rawTarget i.val '' ball 0 δ

/-- Every raw branch subunion is closed relative to the open value cylinder. -/
theorem closure_rawBranchUnion_inter_valueCylinder_subset {δ : ℝ} (hδ : 0 < δ)
    (hcontinuous : ∀ i, ContinuousOn (C.pair i) (ball 0 δ)) (J : Set C.index) :
    closure (C.rawBranchUnion J δ) ∩
      (Prod.snd ⁻¹' (centeredValue p '' ball (0 : ℂ) (δ ^ C.exponent))) ⊆
        C.rawBranchUnion J δ := by
  letI := C.finite_index
  intro y hy
  obtain ⟨t₀, ht₀, hvalue⟩ := exists_parameter_in_matched_window p C.exponent_pos hδ hy.2
  have ht₀δ : ‖t₀‖ < δ := by simpa using ht₀
  obtain ⟨τ, hτlo, hτδ⟩ := exists_between ht₀δ
  have hτ : 0 < τ := (norm_nonneg _).trans_lt hτlo
  let V : Set (ℂ × OnePoint ℂ) :=
    Prod.snd ⁻¹' (centeredValue p '' ball (0 : ℂ) (τ ^ C.exponent))
  have hV : IsOpen V :=
    (isOpen_centeredValue_image_ball p (pow_pos hτ _)).preimage continuous_snd
  have hyV : y ∈ V := by
    refine ⟨t₀ ^ C.exponent, ?_, hvalue⟩
    have hpower := (pow_lt_pow_iff_left₀ (norm_nonneg t₀) hτ.le C.exponent_pos.ne').mpr hτlo
    simpa only [mem_ball, dist_zero_right, norm_pow] using hpower
  let K : Set (ℂ × OnePoint ℂ) := ⋃ i : J, C.rawTarget i.val '' closedBall 0 τ
  have hrawcont (i : C.index) : ContinuousOn (C.rawTarget i) (closedBall 0 τ) := by
    have hP := (hcontinuous i).mono (closedBall_subset_ball hτδ)
    change ContinuousOn (fun t => ((C.pair i t).1 * (C.pair i t).2,
      centeredValue p (t ^ C.exponent))) (closedBall 0 τ)
    exact (hP.fst.mul hP.snd).prodMk
      (((continuous_centeredValue p).comp (continuous_id.pow C.exponent)).continuousOn)
  have hK : IsCompact K := isCompact_iUnion (fun i : J =>
    (isCompact_closedBall (0 : ℂ) τ).image_of_continuousOn (hrawcont i.val))
  have hsub : C.rawBranchUnion J δ ∩ V ⊆ K := by
    rintro z ⟨hzraw, hzV⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzraw
    obtain ⟨t, ht, rfl⟩ := hi
    have htτ : t ∈ ball (0 : ℂ) τ :=
      parameter_mem_of_matched_window p C.exponent_pos hτ hzV
    exact mem_iUnion.mpr ⟨i, t, ball_subset_closedBall htτ, rfl⟩
  have hyK : y ∈ K := closure_minimal hsub hK.isClosed
    (mem_closure_inter_of_isOpen hy.1 hV hyV)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hyK
  obtain ⟨t, ht, htarget⟩ := hi
  exact mem_iUnion.mpr ⟨i, t, closedBall_subset_ball hτδ ht, htarget⟩

end CommonPowerFamily

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.LocalCounts =====

section

/-!
# Counts in finite analytic physical families

Stabilized analytic comparisons give constant physical counts on a punctured
parameter disk. Whole-image regularity prevents the central physical fiber
from being larger than the nearby one.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter Metric
open scoped Topology
open MaxModulusPoints.Blueprint

universe u

/-- Product filters and physical equality kernels stabilize simultaneously. -/
theorem analytic_physical_counts_stabilize {ι : Type u} [Finite ι]
    (P : ι → ℂ → ℂ × ℂ) (hP : ∀ i, AnalyticAt ℂ (P i) 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j t u, t ∈ ball 0 δ → t ≠ 0 →
      u ∈ ball 0 δ → u ≠ 0 →
      ((fun i => P i t) '' {i | (P i t).1 * (P i t).2 =
        (P j t).1 * (P j t).2}).encard =
      ((fun i => P i u) '' {i | (P i u).1 * (P i u).2 =
        (P j u).1 * (P j u).2}).encard := by
  let S : ι → ℂ → ℂ := fun i t => (P i t).1 * (P i t).2
  have hS : ∀ i, AnalyticAt ℂ (S i) 0 := fun i =>
    (analyticAt_fst.comp (hP i)).mul (analyticAt_snd.comp (hP i))
  obtain ⟨δP, hδP, hpair⟩ := analytic_family_stabilizes P hP
  obtain ⟨δS, hδS, hprod⟩ := analytic_family_stabilizes S hS
  refine ⟨min δP δS, lt_min hδP hδS, ?_⟩
  intro j t u ht ht0 hu hu0
  have htP := ball_subset_ball (min_le_left δP δS) ht
  have htS := ball_subset_ball (min_le_right δP δS) ht
  have huP := ball_subset_ball (min_le_left δP δS) hu
  have huS := ball_subset_ball (min_le_right δP δS) hu
  apply physical_counts_eq_of_stabilized_comparisons
  · intro i
    exact (hprod i j t htS ht0).1.trans (hprod i j u huS hu0).1.symm
  · intro i k
    exact (hpair i k t htP ht0).1.trans (hpair i k u huP hu0).1.symm

/-- At a whole-image graph point, distinct central physical pairs remain
distinct in the nearby physical fiber. Exact enumeration is needed only at
the center; forward validity suffices for the nearby lower bound. -/
theorem central_fiber_count_le_nearby {f : ℂ → ℂ} (d : NormalizedFunction f)
    {ι : Type u} [Finite ι] (P : ι → ℂ → ℂ × ℂ)
    (hP : ∀ i, AnalyticAt ℂ (P i) 0) (q : ℂ → ℂ)
    (hq : ContinuousAt q 0) (s₀ : ℂ)
    (hregular : RegularTarget d s₀ (q 0))
    (hcenter : physicalFiber d s₀ ((q 0 : ℂ) : OnePoint ℂ) =
      range (fun i => P i 0))
    (hvalid : ∀ i, ∀ᶠ t in 𝓝 (0 : ℂ),
      P i t ∈ physicalFiber d ((P i t).1 * (P i t).2) ((q t : ℂ) : OnePoint ℂ))
    (j : ι) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      (physicalFiber d s₀ ((q 0 : ℂ) : OnePoint ℂ)).encard ≤
        (physicalFiber d ((P j t).1 * (P j t).2) ((q t : ℂ) : OnePoint ℂ)).encard := by
  obtain ⟨U, W, ψ, hU, hW, hsU, hqW, _, _, _, _, hgraph⟩ := hregular
  have hcentral (i : ι) : (P i 0).1 * (P i 0).2 = s₀ := by
    have hmem : P i 0 ∈ physicalFiber d s₀ ((q 0 : ℂ) : OnePoint ℂ) := by
      rw [hcenter]
      exact mem_range_self i
    exact hmem.1
  have hprodU : ∀ i, ∀ᶠ t in 𝓝 (0 : ℂ), (P i t).1 * (P i t).2 ∈ U := by
    intro i
    have hc := (hP i).continuousAt.fst.mul (hP i).continuousAt.snd
    apply hc.eventually
    apply hU.mem_nhds
    change (P i 0).1 * (P i 0).2 ∈ U
    rw [hcentral i]
    exact hsU
  have hqevent : ∀ᶠ t in 𝓝 (0 : ℂ), q t ∈ W := hq.eventually (hW.mem_nhds hqW)
  obtain ⟨δ, hδ, hpairs⟩ := analytic_family_stabilizes P hP
  have hball : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ ball 0 δ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ball_mem_nhds 0 hδ)
  have hallvalid : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i,
      P i t ∈ physicalFiber d ((P i t).1 * (P i t).2) ((q t : ℂ) : OnePoint ℂ) :=
    (eventually_all.mpr hvalid).filter_mono nhdsWithin_le_nhds
  have hallU : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i, (P i t).1 * (P i t).2 ∈ U :=
    (eventually_all.mpr hprodU).filter_mono nhdsWithin_le_nhds
  have hallW : ∀ᶠ t in 𝓝[≠] (0 : ℂ), q t ∈ W :=
    hqevent.filter_mono nhdsWithin_le_nhds
  filter_upwards [hball, eventually_mem_nhdsWithin, hallvalid, hallU, hallW]
    with t ht ht0 hv htU htW
  have hsame (i : ι) : (P i t).1 * (P i t).2 = (P j t).1 * (P j t).2 := by
    exact ((hgraph _ (htU i) _ htW).mp ⟨P i t, hv i⟩).trans
      ((hgraph _ (htU j) _ htW).mp ⟨P j t, hv j⟩).symm
  rw [hcenter, ← image_univ]
  apply (encard_image_le_of_kernel_imp (fun i => P i 0) (fun i => P i t) univ
    (fun i _ k _ heq => (hpairs i k t ht ht0).2 heq)).trans
  apply encard_mono
  rintro v ⟨i, _, rfl⟩
  simpa only [hsame i] using hv i

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.ParameterInverses =====

section

/-!
# Inverse value parameters away from the center

At a nonzero parameter, a positive power has nonzero derivative. The finite
common value, also in a pole chart, therefore has an analytic local inverse.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Filter
open scoped Topology

/-- The finite common value of a nonzero common-power parameter. -/
def finiteParameterValue (p : OnePoint ℂ) (N : ℕ) (t : ℂ) : ℂ :=
  p.elim ((t ^ N)⁻¹) (fun q => q + t ^ N)

theorem centeredValue_pow_eq_coe (p : OnePoint ℂ) (N : ℕ) {t : ℂ} (ht : t ≠ 0) :
    centeredValue p (t ^ N) = (finiteParameterValue p N t : OnePoint ℂ) := by
  cases p using OnePoint.rec <;> simp [centeredValue, finiteParameterValue, infiniteValue, pow_ne_zero N ht]

theorem analyticAt_finiteParameterValue (p : OnePoint ℂ) (N : ℕ) {t : ℂ} (ht : t ≠ 0) :
    AnalyticAt ℂ (finiteParameterValue p N) t := by
  cases p using OnePoint.rec with
  | infty => exact (analyticAt_id.pow N).inv (pow_ne_zero N ht)
  | coe q => exact analyticAt_const.add (analyticAt_id.pow N)

theorem deriv_finiteParameterValue_ne_zero (p : OnePoint ℂ) {N : ℕ} (hN : 0 < N)
    {t : ℂ} (ht : t ≠ 0) : deriv (finiteParameterValue p N) t ≠ 0 := by
  have hderiv : (N : ℂ) * t ^ (N - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (pow_ne_zero _ ht)
  cases p using OnePoint.rec with
  | infty =>
    change deriv ((fun z : ℂ => z ^ N)⁻¹) t ≠ 0
    rw [((hasDerivAt_pow N t).inv (pow_ne_zero N ht)).deriv]
    exact div_ne_zero (neg_ne_zero.mpr hderiv) (pow_ne_zero _ (pow_ne_zero N ht))
  | coe q =>
    change deriv ((fun _ : ℂ => q) + (fun z : ℂ => z ^ N)) t ≠ 0
    rw [((hasDerivAt_const t q).add (hasDerivAt_pow N t)).deriv, zero_add]
    exact hderiv

/-- A noncentral finite common value has an analytic local parameter inverse. -/
theorem exists_inverse_value_parameter (p : OnePoint ℂ) {N : ℕ} (hN : 0 < N)
    {t : ℂ} (ht : t ≠ 0) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R (finiteParameterValue p N t) ∧
      R (finiteParameterValue p N t) = t ∧
      ∀ᶠ q in 𝓝 (finiteParameterValue p N t), R q ≠ 0 ∧
        centeredValue p ((R q) ^ N) = (q : OnePoint ℂ) := by
  have han := analyticAt_finiteParameterValue p N ht
  have hderiv := deriv_finiteParameterValue_ne_zero p hN ht
  let R : ℂ → ℂ := han.hasStrictDerivAt.localInverse _ _ _ hderiv
  have hR : AnalyticAt ℂ R (finiteParameterValue p N t) := han.analyticAt_localInverse hderiv
  have hleft : ∀ᶠ u in 𝓝 t, R (finiteParameterValue p N u) = u :=
    han.hasStrictDerivAt.eventually_left_inverse hderiv
  have hRcenter : R (finiteParameterValue p N t) = t := Filter.EventuallyEq.eq_of_nhds hleft
  have hright : ∀ᶠ q in 𝓝 (finiteParameterValue p N t), finiteParameterValue p N (R q) = q :=
    han.hasStrictDerivAt.eventually_right_inverse hderiv
  have hnonzero : ∀ᶠ q in 𝓝 (finiteParameterValue p N t), R q ≠ 0 := by
    have hcenter_ne : R (finiteParameterValue p N t) ≠ 0 := by rw [hRcenter]; exact ht
    exact hR.continuousAt.eventually (isOpen_ne.mem_nhds hcenter_ne)
  refine ⟨R, hR, hRcenter, ?_⟩
  filter_upwards [hnonzero, hright] with q hq0 hq
  exact ⟨hq0, (centeredValue_pow_eq_coe p N hq0).trans (congrArg (fun z : ℂ => (z : OnePoint ℂ)) hq)⟩

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.FiniteGraphs =====

section

/-!
# Whole-image regularity of finite graph families

If every graph through the chosen target has the same germ, continuity removes
the other finitely many graphs from a smaller product neighborhood. The whole
actual image there is then exactly one holomorphic graph.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter Metric
open scoped Topology
open MaxModulusPoints.Blueprint

universe u

/-- A finite analytic graph description with persistent central collisions gives
the frozen whole-image regularity property. -/
theorem regularTarget_of_local_finite_graphs {f : ℂ → ℂ} (d : NormalizedFunction f)
    {ι : Type u} [Finite ι] (ψ : ι → ℂ → ℂ) (j : ι) (q₀ : ℂ)
    (hanalytic : ∀ i, AnalyticAt ℂ (ψ i) q₀)
    (hs₀ : ψ j q₀ ≠ 0) (hq₀ : q₀ ≠ (d.multiplicity : ℂ))
    (hcollision : ∀ i, ψ i q₀ = ψ j q₀ → ∀ᶠ q in 𝓝 q₀, ψ i q = ψ j q)
    (himage : ∀ᶠ v : ℂ × ℂ in 𝓝 (ψ j q₀, q₀),
      (physicalFiber d v.1 (v.2 : OnePoint ℂ)).Nonempty ↔ ∃ i, v.1 = ψ i v.2) :
    RegularTarget d (ψ j q₀) q₀ := by
  have hselect : ∀ i, ∀ᶠ v : ℂ × ℂ in 𝓝 (ψ j q₀, q₀),
      v.1 = ψ i v.2 → v.1 = ψ j v.2 := by
    intro i
    by_cases hi : ψ i q₀ = ψ j q₀
    · have hevent : ∀ᶠ v : ℂ × ℂ in 𝓝 (ψ j q₀, q₀), ψ i v.2 = ψ j v.2 :=
        (continuous_snd.tendsto (ψ j q₀, q₀)).eventually (hcollision i hi)
      filter_upwards [hevent] with v hv heq
      exact heq.trans hv
    · have hcont : ContinuousAt (fun v : ℂ × ℂ => v.1 - ψ i v.2) (ψ j q₀, q₀) :=
        continuous_fst.continuousAt.sub ((hanalytic i).continuousAt.comp continuous_snd.continuousAt)
      have hne : ψ j q₀ - ψ i q₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
      have hevent : ∀ᶠ v : ℂ × ℂ in 𝓝 (ψ j q₀, q₀), v.1 - ψ i v.2 ≠ 0 :=
        hcont.eventually (isOpen_ne.mem_nhds hne)
      filter_upwards [hevent] with v hv heq
      exact False.elim (hv (sub_eq_zero.mpr heq))
  have hsne : ∀ᶠ v : ℂ × ℂ in 𝓝 (ψ j q₀, q₀), v.1 ≠ 0 :=
    (continuous_fst.tendsto (ψ j q₀, q₀)).eventually (isOpen_ne.mem_nhds hs₀)
  have hqne : ∀ᶠ v : ℂ × ℂ in 𝓝 (ψ j q₀, q₀), v.2 ≠ (d.multiplicity : ℂ) :=
    (continuous_snd.tendsto (ψ j q₀, q₀)).eventually (isOpen_ne.mem_nhds hq₀)
  have hall : ∀ᶠ v : ℂ × ℂ in 𝓝 (ψ j q₀, q₀),
      (∀ i, v.1 = ψ i v.2 → v.1 = ψ j v.2) ∧
      ((physicalFiber d v.1 (v.2 : OnePoint ℂ)).Nonempty ↔ ∃ i, v.1 = ψ i v.2) ∧
      v.1 ≠ 0 ∧ v.2 ≠ (d.multiplicity : ℂ) :=
    (eventually_all.mpr hselect).and (himage.and (hsne.and hqne))
  obtain ⟨U, V, hU, hsU, hV, hqV, hsub⟩ := mem_nhds_prod_iff'.mp hall
  have hmap : ∀ᶠ q in 𝓝 q₀, ψ j q ∈ U :=
    (hanalytic j).continuousAt.eventually (hU.mem_nhds hsU)
  have hconditions : ∀ᶠ q in 𝓝 q₀, q ∈ V ∧ ψ j q ∈ U ∧ AnalyticAt ℂ (ψ j) q :=
    Filter.Eventually.and (hV.mem_nhds hqV) (hmap.and (hanalytic j).eventually_analyticAt)
  obtain ⟨r, hr, hsmall⟩ := nhds_basis_ball.eventually_iff.mp hconditions
  refine ⟨U, ball q₀ r, ψ j, hU, isOpen_ball, hsU, mem_ball_self hr, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hsub (show (x, q₀) ∈ U ×ˢ V from ⟨hx, hqV⟩)).2.2.1
  · intro q hq
    exact (hsub (show (ψ j q₀, q) ∈ U ×ˢ V from ⟨hsU, (hsmall hq).1⟩)).2.2.2
  · intro q hq
    exact (hsmall hq).2.2.differentiableAt.differentiableWithinAt
  · intro q hq
    exact (hsmall hq).2.1
  · intro x hx q hq
    have h := hsub (show (x, q) ∈ U ×ˢ V from ⟨hx, (hsmall hq).1⟩)
    constructor
    · intro hfiber
      obtain ⟨i, hi⟩ := h.2.1.mp hfiber
      exact h.1 i hi
    · intro heq
      exact h.2.1.mpr ⟨j, heq⟩

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.RotatedComparisons =====

section

/-!
# Stabilized rotated product comparisons

Two representatives of one common value differ by a root-of-unity rotation
of their parameters. Stabilizing these finitely many rotated comparisons
separates punctured raw image branches.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter Metric
open scoped Topology
open MaxModulusPoints.Blueprint

theorem norm_powerRootIndex {N : ℕ} (hN : 0 < N) (ω : PowerRootIndex N) : ‖ω.val‖ = 1 := by
  have hω : ω.val ^ N = 1 := (Polynomial.mem_nthRootsFinset hN 1).mp ω.property
  apply (pow_left_inj₀ (norm_nonneg ω.val) zero_le_one hN.ne').mp
  rw [← norm_pow, hω, norm_one, one_pow]

theorem rotation_mem_ball {N : ℕ} (hN : 0 < N) (ω : PowerRootIndex N) {δ : ℝ} {t : ℂ}
    (ht : t ∈ ball (0 : ℂ) δ) : ω.val * t ∈ ball (0 : ℂ) δ := by
  simpa only [mem_ball, dist_zero_right, norm_mul, norm_powerRootIndex hN ω, one_mul] using ht

namespace CommonPowerFamily

variable {f : ℂ → ℂ} {d : NormalizedFunction f} {s : ℂ} {p : OnePoint ℂ}
    (C : CommonPowerFamily d s p)

/-- Every rotated product comparison has its punctured equality fixed by its germ. -/
def RotatedProductStability (δ : ℝ) : Prop :=
  ∀ (i j : C.index) (ω : PowerRootIndex C.exponent) t, t ∈ ball 0 δ → t ≠ 0 →
    (C.productFunction i (ω.val * t) = C.productFunction j t ↔
      ∀ᶠ u in 𝓝 (0 : ℂ), C.productFunction i (ω.val * u) = C.productFunction j u)

theorem exists_rotated_product_stability : ∃ δ : ℝ, 0 < δ ∧ C.RotatedProductStability δ := by
  letI := C.finite_index
  let I := C.index × C.index × PowerRootIndex C.exponent
  let F : I → ℂ → ℂ := fun i t => C.productFunction i.1 (i.2.2.val * t)
  let G : I → ℂ → ℂ := fun i t => C.productFunction i.2.1 t
  have hF : ∀ i, AnalyticAt ℂ (F i) 0 := by
    intro i
    have hprod : AnalyticAt ℂ (C.productFunction i.1) (i.2.2.val * (0 : ℂ)) := by
      simpa only [mul_zero] using C.analyticAt_productFunction i.1
    exact AnalyticAt.comp (f := fun t : ℂ => i.2.2.val * t)
      (g := C.productFunction i.1) hprod (analyticAt_const.mul analyticAt_id)
  have hG : ∀ i, AnalyticAt ℂ (G i) 0 := fun i => C.analyticAt_productFunction i.2.1
  obtain ⟨δ, hδ, hcomp⟩ := analytic_comparisons_stabilize F G hF hG
  exact ⟨δ, hδ, fun i j ω t ht ht0 => hcomp (i, j, ω) t ht ht0⟩

theorem RotatedProductStability.mono {δ η : ℝ} (h : C.RotatedProductStability δ)
    (hη : η ≤ δ) : C.RotatedProductStability η := by
  intro i j ω t ht ht0
  exact h i j ω t (ball_subset_ball hη ht) ht0

/-- A stabilized intersection gives product equality on the entire parameter disk. -/
theorem product_eqOn_of_rotated_intersection {δ : ℝ} (hδ : 0 < δ)
    (hanalytic : ∀ i, AnalyticOnNhd ℂ (C.pair i) (ball 0 δ))
    (hstable : C.RotatedProductStability δ)
    (i j : C.index) (ω : PowerRootIndex C.exponent) {t : ℂ}
    (ht : t ∈ ball 0 δ) (ht0 : t ≠ 0)
    (heq : C.productFunction i (ω.val * t) = C.productFunction j t) :
    EqOn (fun u => C.productFunction i (ω.val * u)) (C.productFunction j) (ball 0 δ) := by
  have hproducts (k : C.index) : AnalyticOnNhd ℂ (C.productFunction k) (ball 0 δ) :=
    fun u hu => (analyticAt_fst.comp (hanalytic k u hu)).mul
      (analyticAt_snd.comp (hanalytic k u hu))
  have hrot : AnalyticOnNhd ℂ (fun u => C.productFunction i (ω.val * u)) (ball 0 δ) := by
    intro u hu
    exact AnalyticAt.comp (f := fun z : ℂ => ω.val * z) (g := C.productFunction i)
      (hproducts i _ (rotation_mem_ball C.exponent_pos ω hu)) (analyticAt_const.mul analyticAt_id)
  exact hrot.eqOn_of_preconnected_of_eventuallyEq (hproducts j) (convex_ball (0 : ℂ) δ).isPreconnected
    (mem_ball_self hδ) ((hstable i j ω t ht ht0).mp heq)

end CommonPowerFamily

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.RegularBranches =====

section

/-!
# Regularity of noncentral raw targets

Invert the common value parameter near a nonzero parameter. Roots of unity
then give a finite analytic graph description of the whole local image.
Stabilized product comparisons identify every graph through the chosen target.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter Metric
open scoped Topology
open MaxModulusPoints.Blueprint

namespace CommonPowerFamily

variable {f : ℂ → ℂ} {d : NormalizedFunction f} {s : ℂ} {p : OnePoint ℂ}
    (C : CommonPowerFamily d s p)

/-- Every noncentral raw target of a stabilized exact cover is a whole-image
graph point whenever its product is nonzero and its finite value differs from m. -/
theorem regularTarget_of_stabilized_family {δ : ℝ} (hδ : 0 < δ) (hδC : δ ≤ C.radius)
    (hanalytic : ∀ i, AnalyticOnNhd ℂ (C.pair i) (ball 0 δ))
    (hstable : C.RotatedProductStability δ)
    (W : Set (ℂ × OnePoint ℂ)) (hW : IsOpen W)
    (hcover : actualTargets d ∩ W = ⋃ i, C.rawTarget i '' ball 0 δ)
    (j : C.index) {t : ℂ} (ht : t ∈ ball 0 δ) (ht0 : t ≠ 0)
    (hs : C.productFunction j t ≠ 0)
    (hq : finiteParameterValue p C.exponent t ≠ (d.multiplicity : ℂ)) :
    RegularTarget d (C.productFunction j t) (finiteParameterValue p C.exponent t) := by
  classical
  letI := C.finite_index
  let q₀ : ℂ := finiteParameterValue p C.exponent t
  let s₀ : ℂ := C.productFunction j t
  obtain ⟨R, hR, hRcenter, hRright⟩ := exists_inverse_value_parameter p C.exponent_pos ht0
  have hRcenter' : R q₀ = t := hRcenter
  let I := C.index × PowerRootIndex C.exponent
  let ψ : I → ℂ → ℂ := fun i q => C.productFunction i.1 (i.2.val * R q)
  let ωone : PowerRootIndex C.exponent :=
    ⟨1, Polynomial.one_mem_nthRootsFinset C.exponent_pos⟩
  let base : I := (j, ωone)
  have hbase (q : ℂ) : ψ base q = C.productFunction j (R q) := by simp [ψ, base, ωone]
  have hbase₀ : ψ base q₀ = s₀ := by rw [hbase, hRcenter]
  have hRball : ∀ᶠ q in 𝓝 q₀, R q ∈ ball (0 : ℂ) δ := by
    have hcenterball : R q₀ ∈ ball (0 : ℂ) δ := by rw [hRcenter]; exact ht
    exact hR.continuousAt.eventually (isOpen_ball.mem_nhds hcenterball)
  have hψ : ∀ i, AnalyticAt ℂ (ψ i) q₀ := by
    intro i
    have hparameter : AnalyticAt ℂ (fun q : ℂ => i.2.val * R q) q₀ := analyticAt_const.mul hR
    have hP := hanalytic i.1 (i.2.val * R q₀)
      (rotation_mem_ball C.exponent_pos i.2 (by rw [hRcenter]; exact ht))
    have hS := (analyticAt_fst.comp hP).mul (analyticAt_snd.comp hP)
    exact AnalyticAt.comp (f := fun q : ℂ => i.2.val * R q) (g := C.productFunction i.1) hS hparameter
  have hcollision : ∀ i, ψ i q₀ = ψ base q₀ → ∀ᶠ q in 𝓝 q₀, ψ i q = ψ base q := by
    intro i heq
    have hprod : C.productFunction i.1 (i.2.val * t) = C.productFunction j t := by
      simpa only [ψ, hRcenter', hbase, one_mul] using heq
    have heqOn := C.product_eqOn_of_rotated_intersection hδ hanalytic hstable i.1 j i.2 ht ht0 hprod
    filter_upwards [hRball] with q hqball
    rw [hbase]
    exact heqOn hqball
  have hrawW : C.rawTarget j t ∈ W := by
    have hmem : C.rawTarget j t ∈ actualTargets d ∩ W := by
      rw [hcover]
      exact mem_iUnion.mpr ⟨j, t, ht, rfl⟩
    exact hmem.2
  have hcenterW : (s₀, (q₀ : OnePoint ℂ)) ∈ W := by
    change (C.productFunction j t, centeredValue p (t ^ C.exponent)) ∈ W at hrawW
    rwa [centeredValue_pow_eq_coe p C.exponent ht0] at hrawW
  have hmap : Continuous (fun v : ℂ × ℂ => (v.1, (v.2 : OnePoint ℂ))) :=
    continuous_fst.prodMk (OnePoint.continuous_coe.comp continuous_snd)
  have htargetW : ∀ᶠ v : ℂ × ℂ in 𝓝 (s₀, q₀), (v.1, (v.2 : OnePoint ℂ)) ∈ W :=
    (hmap.tendsto (s₀, q₀)).eventually (hW.mem_nhds hcenterW)
  have hqconditions : ∀ᶠ q in 𝓝 q₀, R q ∈ ball (0 : ℂ) δ ∧ R q ≠ 0 ∧
      centeredValue p ((R q) ^ C.exponent) = (q : OnePoint ℂ) := hRball.and hRright
  have hparamV : ∀ᶠ v : ℂ × ℂ in 𝓝 (s₀, q₀), R v.2 ∈ ball (0 : ℂ) δ ∧ R v.2 ≠ 0 ∧
      centeredValue p ((R v.2) ^ C.exponent) = (v.2 : OnePoint ℂ) :=
    (continuous_snd.tendsto (s₀, q₀)).eventually hqconditions
  have himage : ∀ᶠ v : ℂ × ℂ in 𝓝 (s₀, q₀),
      (physicalFiber d v.1 (v.2 : OnePoint ℂ)).Nonempty ↔ ∃ i, v.1 = ψ i v.2 := by
    filter_upwards [htargetW, hparamV] with v hvW hvr
    constructor
    · intro hfiber
      have hmem : (v.1, (v.2 : OnePoint ℂ)) ∈ actualTargets d ∩ W := ⟨hfiber, hvW⟩
      rw [hcover] at hmem
      obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
      obtain ⟨u, hu, huvalue⟩ := hi
      have hpower : u ^ C.exponent = (R v.2) ^ C.exponent := centeredValue_injective p
        ((congrArg Prod.snd huvalue).trans hvr.2.2.symm)
      obtain ⟨ω, hω, huω⟩ := exists_root_of_unity_mul C.exponent_pos hpower
      let ωindex : PowerRootIndex C.exponent :=
        ⟨ω, (Polynomial.mem_nthRootsFinset C.exponent_pos 1).mpr hω⟩
      refine ⟨(i, ωindex), ?_⟩
      have hprod : C.productFunction i u = v.1 := congrArg Prod.fst huvalue
      change v.1 = C.productFunction i (ω * R v.2)
      rw [← huω]
      exact hprod.symm
    · rintro ⟨⟨i, ω⟩, heq⟩
      let u : ℂ := ω.val * R v.2
      have huball : u ∈ ball (0 : ℂ) δ := rotation_mem_ball C.exponent_pos ω hvr.1
      have hforward := C.forward i u (ball_subset_ball hδC huball)
      have hω : ω.val ^ C.exponent = 1 :=
        (Polynomial.mem_nthRootsFinset C.exponent_pos 1).mp ω.property
      have hval : centeredValue p (u ^ C.exponent) = (v.2 : OnePoint ℂ) := by
        change centeredValue p ((ω.val * R v.2) ^ C.exponent) = (v.2 : OnePoint ℂ)
        rw [mul_pow, hω, one_mul]
        exact hvr.2.2
      exact ⟨C.pair i u, heq.symm, hforward.2.1.trans hval, hforward.2.2.trans hval⟩
  have hregular := regularTarget_of_local_finite_graphs d ψ base q₀ hψ
    (by rw [hbase₀]; exact hs) hq hcollision (by simpa only [hbase₀] using himage)
  simpa only [hbase₀] using hregular

end CommonPowerFamily

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.StabilizedCovers =====

section

/-!
# Stabilized exact covers with actual physical counts

Shrink the matched cover until rotated product comparisons and physical
equality kernels stabilize. The whole window stays away from zero products
and the omitted value, and every punctured branch has a constant actual count.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter Metric
open scoped Topology
open MaxModulusPoints.Blueprint

structure StabilizedCover {f : ℂ → ℂ} {d : NormalizedFunction f} {s : ℂ} {p : OnePoint ℂ}
    (C : CommonPowerFamily d s p) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ C.radius
  window : Set (ℂ × OnePoint ℂ)
  open_window : IsOpen window
  center_mem : (s, p) ∈ window
  neighborhood_subset : window ⊆ C.neighborhood
  value_window : window ⊆ Prod.snd ⁻¹' (centeredValue p '' ball (0 : ℂ) (radius ^ C.exponent))
  admissible : ∀ y ∈ window, y.1 ≠ 0 ∧ y.2 ≠ ((d.multiplicity : ℂ) : OnePoint ℂ)
  analytic_pair : ∀ i, AnalyticOnNhd ℂ (C.pair i) (ball 0 radius)
  rotated_stability : C.RotatedProductStability radius
  exact_image : actualTargets d ∩ window = ⋃ i, C.rawTarget i '' ball 0 radius
  count_stable : ∀ i t u, t ∈ ball 0 radius → t ≠ 0 → u ∈ ball 0 radius → u ≠ 0 →
    (physicalFiber d (C.productFunction i t) (centeredValue p (t ^ C.exponent))).encard =
      (physicalFiber d (C.productFunction i u) (centeredValue p (u ^ C.exponent))).encard

namespace CommonPowerFamily

variable {f : ℂ → ℂ} {d : NormalizedFunction f} {s : ℂ} {p : OnePoint ℂ}
    (C : CommonPowerFamily d s p)

theorem exists_stabilized_cover (hs : s ≠ 0)
    (hp : p ≠ ((d.multiplicity : ℂ) : OnePoint ℂ)) : Nonempty (StabilizedCover C) := by
  letI := C.finite_index
  obtain ⟨δP, hδP, hcount⟩ := analytic_physical_counts_stabilize C.pair C.analytic_pair
  obtain ⟨δR, hδR, hrotated⟩ := C.exists_rotated_product_stability
  have hproducts : ∀ i, ∀ᶠ t in 𝓝 (0 : ℂ), C.productFunction i t ≠ 0 := by
    intro i
    have hcenter : C.productFunction i 0 ≠ 0 := by rw [C.productFunction_zero]; exact hs
    exact (C.analyticAt_productFunction i).continuousAt.eventually (isOpen_ne.mem_nhds hcenter)
  have hvalues : ∀ᶠ t in 𝓝 (0 : ℂ),
      centeredValue p (t ^ C.exponent) ≠ ((d.multiplicity : ℂ) : OnePoint ℂ) := by
    have hcenter : centeredValue p ((0 : ℂ) ^ C.exponent) ≠
        ((d.multiplicity : ℂ) : OnePoint ℂ) := by simpa [C.exponent_pos.ne'] using hp
    exact ((continuous_centeredValue p).comp (continuous_id.pow C.exponent)).continuousAt.eventually
      (isOpen_ne.mem_nhds hcenter)
  have hgood : ∀ᶠ t in 𝓝 (0 : ℂ), (∀ i, C.productFunction i t ≠ 0) ∧
      centeredValue p (t ^ C.exponent) ≠ ((d.multiplicity : ℂ) : OnePoint ℂ) :=
    (eventually_all.mpr hproducts).and hvalues
  obtain ⟨δG, hδG, hgoodball⟩ := nhds_basis_ball.eventually_iff.mp hgood
  let r : ℝ := min δP (min δR δG)
  have hr : 0 < r := lt_min hδP (lt_min hδR hδG)
  obtain ⟨δ, W₀, hδ, hδr, hδC, hW₀, hcenter₀, hsub₀, hanalytic, hcover₀⟩ :=
    C.exists_exact_local_image_cover hr
  have hδP' : δ ≤ δP := hδr.trans (min_le_left _ _)
  have hδR' : δ ≤ δR := hδr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδG' : δ ≤ δG := hδr.trans ((min_le_right _ _).trans (min_le_right _ _))
  let Ω : Set (ℂ × OnePoint ℂ) := {y | y.1 ≠ 0 ∧ y.2 ≠ ((d.multiplicity : ℂ) : OnePoint ℂ)}
  have hΩ : IsOpen Ω :=
    (isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  let V : Set (ℂ × OnePoint ℂ) :=
    Prod.snd ⁻¹' (centeredValue p '' ball (0 : ℂ) (δ ^ C.exponent))
  have hV : IsOpen V :=
    (isOpen_centeredValue_image_ball p (pow_pos hδ _)).preimage continuous_snd
  let W : Set (ℂ × OnePoint ℂ) := (W₀ ∩ Ω) ∩ V
  have hrawW₀ (i : C.index) (t : ℂ) (ht : t ∈ ball 0 δ) : C.rawTarget i t ∈ W₀ := by
    have hmem : C.rawTarget i t ∈ actualTargets d ∩ W₀ := by
      rw [hcover₀]
      exact mem_iUnion.mpr ⟨i, t, ht, rfl⟩
    exact hmem.2
  have hrawV (i : C.index) (t : ℂ) (ht : t ∈ ball 0 δ) : C.rawTarget i t ∈ V := by
    refine ⟨t ^ C.exponent, ?_, rfl⟩
    have htδ : ‖t‖ < δ := by simpa using ht
    have hpower := (pow_lt_pow_iff_left₀ (norm_nonneg t) hδ.le C.exponent_pos.ne').mpr htδ
    simpa only [mem_ball, dist_zero_right, norm_pow] using hpower
  have hcover : actualTargets d ∩ W = ⋃ i, C.rawTarget i '' ball 0 δ := by
    ext y
    constructor
    · rintro ⟨hy, hyW⟩
      have hmem : y ∈ actualTargets d ∩ W₀ := ⟨hy, hyW.1.1⟩
      rwa [hcover₀] at hmem
    · intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      obtain ⟨t, ht, rfl⟩ := hi
      have hmem : C.rawTarget i t ∈ actualTargets d ∩ W₀ := by
        rw [hcover₀]
        exact mem_iUnion.mpr ⟨i, t, ht, rfl⟩
      exact ⟨hmem.1, ⟨⟨hmem.2, (hgoodball (ball_subset_ball hδG' ht)).1 i,
        (hgoodball (ball_subset_ball hδG' ht)).2⟩, hrawV i t ht⟩⟩
  refine ⟨{
    radius := δ
    radius_pos := hδ
    radius_le := hδC
    window := W
    open_window := (hW₀.inter hΩ).inter hV
    center_mem := ⟨⟨hcenter₀, hs, hp⟩, 0, mem_ball_self (pow_pos hδ _), centeredValue_zero p⟩
    neighborhood_subset := fun _ hy => hsub₀ hy.1.1
    value_window := fun _ hy => hy.2
    admissible := fun _ hy => hy.1.2
    analytic_pair := hanalytic
    rotated_stability := hrotated.mono C hδR'
    exact_image := hcover
    count_stable := ?_ }⟩
  intro i t u ht ht0 hu hu0
  have hEt := C.physicalFiber_eq_image (ball_subset_ball hδC ht) (hsub₀ (hrawW₀ i t ht)) rfl
  have hEu := C.physicalFiber_eq_image (ball_subset_ball hδC hu) (hsub₀ (hrawW₀ i u hu)) rfl
  dsimp only [rawTarget] at hEt hEu
  rw [hEt, hEu]
  exact hcount i t u (ball_subset_ball hδP' ht) ht0 (ball_subset_ball hδP' hu) hu0

end CommonPowerFamily

namespace StabilizedCover

variable {f : ℂ → ℂ} {d : NormalizedFunction f} {s : ℂ} {p : OnePoint ℂ}
    {C : CommonPowerFamily d s p} (D : StabilizedCover C)

theorem rawTarget_mem_window (i : C.index) {t : ℂ} (ht : t ∈ ball 0 D.radius) :
    C.rawTarget i t ∈ D.window := by
  have hmem : C.rawTarget i t ∈ actualTargets d ∩ D.window := by
    rw [D.exact_image]
    exact mem_iUnion.mpr ⟨i, t, ht, rfl⟩
  exact hmem.2

theorem regular_rawTarget (i : C.index) {t : ℂ} (ht : t ∈ ball 0 D.radius) (ht0 : t ≠ 0) :
    RegularTarget d (C.productFunction i t) (finiteParameterValue p C.exponent t) := by
  have hadm := D.admissible (C.rawTarget i t) (D.rawTarget_mem_window i ht)
  have hq : finiteParameterValue p C.exponent t ≠ (d.multiplicity : ℂ) := by
    intro heq
    exact hadm.2 ((centeredValue_pow_eq_coe p C.exponent ht0).trans
      (congrArg (fun q : ℂ => (q : OnePoint ℂ)) heq))
  exact C.regularTarget_of_stabilized_family D.radius_pos D.radius_le D.analytic_pair
    D.rotated_stability D.window D.open_window D.exact_image i ht ht0 hadm.1 hq

end StabilizedCover

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.HighBranches =====

section

/-!
# Local selection of high-count branches

Stabilized physical counts select the punctured high-count branches. The
central-cardinality comparison prevents an isolated regular high target.
Relative closedness then identifies the local high-count closure exactly with
the selected full raw image union, including at an infinite center.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter Metric
open scoped Topology
open MaxModulusPoints.Blueprint

namespace StabilizedCover

variable {f : ℂ → ℂ} {d : NormalizedFunction f} {s : ℂ} {p : OnePoint ℂ}
    {C : CommonPowerFamily d s p} (D : StabilizedCover C)

def selectedIndices (L : ℕ) : Set C.index :=
  {i | ∃ t ∈ ball 0 D.radius, t ≠ 0 ∧
    (L : ℕ∞) < (physicalFiber d (C.productFunction i t) (centeredValue p (t ^ C.exponent))).encard}

theorem high_count_of_selected {L : ℕ} {i : C.index} (hi : i ∈ D.selectedIndices L)
    {t : ℂ} (ht : t ∈ ball 0 D.radius) (ht0 : t ≠ 0) :
    (L : ℕ∞) < (physicalFiber d (C.productFunction i t) (centeredValue p (t ^ C.exponent))).encard := by
  obtain ⟨u, hu, hu0, hhigh⟩ := hi
  exact hhigh.trans_eq (D.count_stable i u t hu hu0 ht ht0)

theorem rawTarget_mem_high_of_selected {L : ℕ} {i : C.index} (hi : i ∈ D.selectedIndices L)
    {t : ℂ} (ht : t ∈ ball 0 D.radius) (ht0 : t ≠ 0) :
    C.rawTarget i t ∈ highRegularTargets d L := by
  have hadm := D.admissible (C.rawTarget i t) (D.rawTarget_mem_window i ht)
  have hq : finiteParameterValue p C.exponent t ≠ (d.multiplicity : ℂ) := by
    intro heq
    exact hadm.2 ((centeredValue_pow_eq_coe p C.exponent ht0).trans
      (congrArg (fun q : ℂ => (q : OnePoint ℂ)) heq))
  exact ⟨hadm.1, finiteParameterValue p C.exponent t, centeredValue_pow_eq_coe p C.exponent ht0,
    hq, D.regular_rawTarget i ht ht0, D.high_count_of_selected hi ht ht0⟩

/-- A high regular center belongs to a selected full branch, by the actual
central-cardinality comparison. -/
theorem central_high_mem_selected_union (L : ℕ) (hhigh : (s, p) ∈ highRegularTargets d L) :
    (s, p) ∈ C.rawBranchUnion (D.selectedIndices L) D.radius := by
  letI := C.finite_index
  obtain ⟨q, hp, hqm, hregular, hcount⟩ := hhigh.2
  change p = (q : OnePoint ℂ) at hp
  subst p
  have hcenter : physicalFiber d s (q : OnePoint ℂ) = range (fun i => C.pair i 0) := by
    ext v
    constructor
    · intro hv
      exact C.central_capture v hv
    · rintro ⟨i, hi⟩
      rw [← hi]
      exact C.central_pair i
  have hnonempty : (physicalFiber d s (q : OnePoint ℂ)).Nonempty :=
    encard_pos.mp (lt_of_le_of_lt (show 0 ≤ (L : ℕ∞) from zero_le) hcount)
  obtain ⟨v, hv⟩ := hnonempty
  obtain ⟨i, _⟩ := C.central_capture v hv
  let qfun : ℂ → ℂ := fun t => q + t ^ C.exponent
  have hqfun0 : qfun 0 = q := by simp [qfun, C.exponent_pos.ne']
  have hqfun : ContinuousAt qfun 0 := by fun_prop
  have hvalid : ∀ k, ∀ᶠ t in 𝓝 (0 : ℂ), C.pair k t ∈
      physicalFiber d ((C.pair k t).1 * (C.pair k t).2) ((qfun t : ℂ) : OnePoint ℂ) := by
    intro k
    filter_upwards [ball_mem_nhds 0 C.radius_pos] with t ht
    exact C.forward k t ht
  have hbound := central_fiber_count_le_nearby d C.pair C.analytic_pair qfun hqfun s
    (by simpa only [hqfun0] using hregular) (by simpa only [hqfun0] using hcenter) hvalid i
  have hball : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ ball 0 D.radius :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ball_mem_nhds 0 D.radius_pos)
  obtain ⟨t, htbound, htball, ht0⟩ := (hbound.and (hball.and self_mem_nhdsWithin)).exists
  have hi : i ∈ D.selectedIndices L := by
    refine ⟨t, htball, ht0, ?_⟩
    exact hcount.trans_le (by
      simpa [qfun, C.exponent_pos.ne', CommonPowerFamily.productFunction, centeredValue] using htbound)
  exact mem_iUnion.mpr ⟨⟨i, hi⟩, 0, mem_ball_self D.radius_pos, C.rawTarget_zero i⟩

theorem high_inter_window_subset_selected_union (L : ℕ) :
    highRegularTargets d L ∩ D.window ⊆ C.rawBranchUnion (D.selectedIndices L) D.radius := by
  rintro y ⟨hyhigh, hyW⟩
  have hcount : (L : ℕ∞) < (physicalFiber d y.1 y.2).encard := hyhigh.2.choose_spec.2.2.2
  have hoccupied : (physicalFiber d y.1 y.2).Nonempty :=
    encard_pos.mp (lt_of_le_of_lt (show 0 ≤ (L : ℕ∞) from zero_le) hcount)
  have hmem : y ∈ actualTargets d ∩ D.window := ⟨hoccupied, hyW⟩
  rw [D.exact_image] at hmem
  obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
  obtain ⟨t, ht, htarget⟩ := hi
  by_cases ht0 : t = 0
  · have hycenter : y = (s, p) := by
      calc
        y = C.rawTarget i t := htarget.symm
        _ = C.rawTarget i 0 := by rw [ht0]
        _ = (s, p) := C.rawTarget_zero i
    rw [hycenter]
    exact D.central_high_mem_selected_union L (by rw [← hycenter]; exact hyhigh)
  · have hrawcount : (L : ℕ∞) <
        (physicalFiber d (C.productFunction i t) (centeredValue p (t ^ C.exponent))).encard := by
      have h : C.rawTarget i t ∈ highRegularTargets d L := by rw [htarget]; exact hyhigh
      exact h.2.choose_spec.2.2.2
    have hselected : i ∈ D.selectedIndices L := ⟨t, ht, ht0, hrawcount⟩
    exact mem_iUnion.mpr ⟨⟨i, hselected⟩, t, ht, htarget⟩

theorem selected_union_subset_high_closure (L : ℕ) :
    C.rawBranchUnion (D.selectedIndices L) D.radius ⊆ closure (highRegularTargets d L) := by
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  obtain ⟨t, ht, rfl⟩ := hi
  by_cases ht0 : t = 0
  · subst t
    have hcont : ContinuousAt (C.rawTarget i.val) 0 :=
      (C.analyticAt_productFunction i.val).continuousAt.prodMk
        (((continuous_centeredValue p).comp (continuous_id.pow C.exponent)).continuousAt)
    have hball : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ ball 0 D.radius :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (ball_mem_nhds 0 D.radius_pos)
    have hevent : ∀ᶠ t in 𝓝[≠] (0 : ℂ), C.rawTarget i.val t ∈ highRegularTargets d L := by
      filter_upwards [hball, self_mem_nhdsWithin] with t ht ht0
      exact D.rawTarget_mem_high_of_selected i.property ht ht0
    exact mem_closure_of_tendsto hcont.continuousWithinAt.tendsto hevent
  · exact subset_closure (D.rawTarget_mem_high_of_selected i.property ht ht0)

/-- The high-count closure is exactly the selected full branch union on the
matched neighborhood, at both finite and infinite centers. -/
theorem high_closure_inter_window (L : ℕ) :
    closure (highRegularTargets d L) ∩ D.window =
      C.rawBranchUnion (D.selectedIndices L) D.radius := by
  apply Subset.antisymm
  · intro y hy
    have hlocal := mem_closure_inter_of_isOpen hy.1 D.open_window hy.2
    have hselected : y ∈ closure (C.rawBranchUnion (D.selectedIndices L) D.radius) :=
      closure_mono (D.high_inter_window_subset_selected_union L) hlocal
    exact C.closure_rawBranchUnion_inter_valueCylinder_subset D.radius_pos
      (fun i => (D.analytic_pair i).continuousOn) (D.selectedIndices L)
      ⟨hselected, D.value_window hy.2⟩
  · intro y hy
    refine ⟨D.selected_union_subset_high_closure L hy, ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    obtain ⟨t, ht, rfl⟩ := hi
    exact D.rawTarget_mem_window i.val ht

end StabilizedCover

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.CompleteBranches =====

section

/-!
# Complete branches in the high-count closure

A selected branch has an analytic physical parametrization on a full disk.
Its common spherical value is a positive power in a centered value chart.
Every point of the high-count closure away from the omitted value lies on
such a branch, including points over infinity.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Metric
open MaxModulusPoints.Blueprint

/-- A full analytic physical branch through a target, contained in the
high-count closure, with a nonconstant common-value parameter. -/
structure CompleteHighBranch {f : ℂ → ℂ} (d : NormalizedFunction f) (L : ℕ)
    (s : ℂ) (p : OnePoint ℂ) where
  exponent : ℕ
  exponent_pos : 0 < exponent
  radius : ℝ
  radius_pos : 0 < radius
  pair : ℂ → ℂ × ℂ
  analytic_pair : AnalyticOnNhd ℂ pair (ball 0 radius)
  central_pair : pair 0 ∈ physicalFiber d s p
  forward : ∀ t ∈ ball 0 radius,
    pair t ∈ physicalFiber d ((pair t).1 * (pair t).2)
      (centeredValue p (t ^ exponent))
  high : ∀ t ∈ ball 0 radius,
    ((pair t).1 * (pair t).2, centeredValue p (t ^ exponent)) ∈
      closure (highRegularTargets d L)

/-- Away from the omitted value, the local selected-branch identity supplies
a complete branch through every point of the high-count closure. -/
theorem exists_complete_high_branch_of_value_ne {f : ℂ → ℂ}
    (d : NormalizedFunction f) (L : ℕ) (hsmall : SmallCoordinateBound d L)
    {s : ℂ} {p : OnePoint ℂ} (hy : (s, p) ∈ closure (highRegularTargets d L))
    (hp : p ≠ ((d.multiplicity : ℂ) : OnePoint ℂ)) :
    Nonempty (CompleteHighBranch d L s p) := by
  obtain ⟨ρ, hρ, hbound⟩ := exists_product_norm_lower_bound d L hsmall
  have hs : s ≠ 0 := by
    intro hs
    have hnorm := hbound (s, p) hy
    simpa only [hs, norm_zero, not_le_of_gt hρ] using hnorm
  obtain ⟨C⟩ := exists_common_power_family d hs p hp
  obtain ⟨D⟩ := C.exists_stabilized_cover hs hp
  have hselected : (s, p) ∈ C.rawBranchUnion (D.selectedIndices L) D.radius := by
    rw [← D.high_closure_inter_window L]
    exact ⟨hy, D.center_mem⟩
  obtain ⟨i, _⟩ := mem_iUnion.mp hselected
  refine ⟨{
    exponent := C.exponent
    exponent_pos := C.exponent_pos
    radius := D.radius
    radius_pos := D.radius_pos
    pair := C.pair i.val
    analytic_pair := D.analytic_pair i.val
    central_pair := C.central_pair i.val
    forward := fun t ht => C.forward i.val t (ball_subset_ball D.radius_le ht)
    high := ?_ }⟩
  intro t ht
  exact D.selected_union_subset_high_closure L
    (mem_iUnion.mpr ⟨i, t, ht, rfl⟩)

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.BoundedSurvivors =====

section

/-!
# Compact surviving physical pairs

A high-count fiber has a pair with both coordinates bounded away from zero.
A product bound therefore puts one surviving pair in a fixed compact annulus
product. Restricted compact capture and isolated zeros also hold at the value
at the origin; full-fiber properness is not needed for these statements.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter Metric
open scoped Topology
open MaxModulusPoints.Blueprint

/-- The fixed compact annulus product for a bounded surviving pair. -/
def survivorCompact (ε S : ℝ) : Set (ℂ × ℂ) :=
  (closedBall 0 (S / ε) ×ˢ closedBall 0 (S / ε)) ∩
    {v | ε ≤ ‖v.1‖ ∧ ε ≤ ‖v.2‖}

theorem isCompact_survivorCompact (ε S : ℝ) : IsCompact (survivorCompact ε S) :=
  ((isCompact_closedBall (0 : ℂ) (S / ε)).prod (isCompact_closedBall (0 : ℂ) (S / ε))).inter_right
    ((isClosed_le continuous_const continuous_fst.norm).inter
      (isClosed_le continuous_const continuous_snd.norm))

/-- One uniform compact annulus product contains a surviving physical pair
whenever the product is bounded and the actual count exceeds the small-pair bound. -/
theorem exists_bounded_survivors {f : ℂ → ℂ} (d : NormalizedFunction f) (L : ℕ)
    (hsmall : SmallCoordinateBound d L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : ℝ) (s : ℂ) (q : OnePoint ℂ), s ≠ 0 → ‖s‖ ≤ S →
      (L : ℕ∞) < (physicalFiber d s q).encard →
      (physicalFiber d s q ∩ survivorCompact ε S).Nonempty := by
  obtain ⟨ε, hε, hbound⟩ := hsmall
  refine ⟨ε, hε, ?_⟩
  intro S s q hs hS hhigh
  by_contra hnone
  have hsubset : physicalFiber d s q ⊆
      {v ∈ physicalFiber d s q | ‖v.1‖ < ε ∨ ‖v.2‖ < ε} := by
    intro v hv
    refine ⟨hv, ?_⟩
    by_contra hsmallv
    have hz : ε ≤ ‖v.1‖ := le_of_not_gt (fun h => hsmallv (Or.inl h))
    have hw : ε ≤ ‖v.2‖ := le_of_not_gt (fun h => hsmallv (Or.inr h))
    have hprod : ‖v.1‖ * ‖v.2‖ = ‖s‖ := by rw [← norm_mul, hv.1]
    have hzupper : ‖v.1‖ ≤ S / ε := (le_div_iff₀ hε).mpr
      ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans (hprod.le.trans hS))
    have hwupper : ‖v.2‖ ≤ S / ε := by
      apply (le_div_iff₀ hε).mpr
      calc
        ‖v.2‖ * ε ≤ ‖v.2‖ * ‖v.1‖ := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
        _ = ‖s‖ := (mul_comm _ _).trans hprod
        _ ≤ S := hS
    exact hnone ⟨v, hv, ⟨by simpa using hzupper, by simpa using hwupper⟩, hz, hw⟩
  exact (not_le_of_gt hhigh) ((encard_mono hsubset).trans (hbound s q hs))

/-- A nowhere-zero analytic germ has only finitely many zeros in a compact set. -/
theorem finite_zeros_on_compact_of_not_eventually_zero {g : ℂ → ℂ} (hg : Entire g)
    (hnz : ∀ a : ℂ, ¬ ∀ᶠ z in 𝓝 a, g z = 0)
    (K : Set ℂ) (hK : IsCompact K) : {z ∈ K | g z = 0}.Finite := by
  by_contra hinfinite
  obtain ⟨a, _, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinfinite hK
    (fun _ hz => hz.1)
  have hfreq : ∃ᶠ z in 𝓝[≠] a, g z = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hacc).mono (fun _ hz => hz.2)
  exact hnz a ((hg.analyticAt a).frequently_zero_iff_eventually_zero.mp hfreq)

/-- Every nonzero-product fiber restricted to a compact pair set is finite,
including fibers at the value at the origin. -/
theorem finite_physicalFiber_inter_compact {f : ℂ → ℂ} (d : NormalizedFunction f)
    {s : ℂ} (hs : s ≠ 0) (q : OnePoint ℂ) (K : Set (ℂ × ℂ)) (hK : IsCompact K) :
    (physicalFiber d s q ∩ K).Finite := by
  apply Set.Finite.of_finite_image (f := Prod.fst)
    (hi := (injOn_fst_physicalFiber d hs q).mono inter_subset_left)
  have hcompact : IsCompact (Prod.fst '' (physicalFiber d s q ∩ K)) :=
    (hK.inter_left (isClosed_physicalFiber d s q)).image continuous_fst
  cases q using OnePoint.rec with
  | infty =>
    apply (finite_zeros_on_compact d.entire d.at_zero _ hcompact).subset
    rintro z ⟨v, hv, rfl⟩
    refine ⟨mem_image_of_mem Prod.fst hv, ?_⟩
    by_contra hzero
    have hvalue := hv.1.2.1
    simp [logarithmicValue, hzero] at hvalue
  | coe q =>
    apply (finite_zeros_on_compact_of_not_eventually_zero
      (entire_logarithmicEquation d.entire d.multiplicity q)
      (not_eventually_zero_logarithmicEquation d.entire d.at_zero d.nonconstant
        d.multiplicity q) _ hcompact).subset
    rintro z ⟨v, hv, rfl⟩
    refine ⟨mem_image_of_mem Prod.fst hv, ?_⟩
    have hgz : d.g v.1 ≠ 0 := by
      intro hzero
      have hvalue := hv.1.2.1
      simp [logarithmicValue, hzero] at hvalue
    apply (logarithmicEquation_eq_zero_iff d.multiplicity q hgz).mpr
    exact OnePoint.coe_injective
      (by simpa [logarithmicValue, hgz, finiteLogarithmicValue] using hv.1.2.1)

/-- Compact-restricted fibers are captured near every target, without excluding
the value at the origin. -/
theorem exists_neighborhood_capturing_compact_fiber {f : ℂ → ℂ}
    (d : NormalizedFunction f) (K : Set (ℂ × ℂ)) (hK : IsCompact K)
    (s : ℂ) (q : OnePoint ℂ) (O : Set (ℂ × ℂ)) (hO : IsOpen O)
    (hcover : physicalFiber d s q ∩ K ⊆ O) :
    ∃ W : Set (ℂ × OnePoint ℂ), IsOpen W ∧ (s, q) ∈ W ∧
      ∀ y ∈ W, physicalFiber d y.1 y.2 ∩ K ⊆ O := by
  let B : Set (ℂ × ℂ) := (K ∩ equalValuePairs d) ∩ Oᶜ
  have hB : IsCompact B :=
    (hK.inter_right (isClosed_equalValuePairs d)).inter_right hO.isClosed_compl
  have hbad : IsClosed (fiberTarget d '' B) :=
    (hB.image (continuous_fiberTarget d)).isClosed
  have hnotbad : (s, q) ∉ fiberTarget d '' B := by
    rintro ⟨v, hv, htarget⟩
    exact hv.2 (hcover ⟨(mem_physicalFiber_iff_target d v s q).mpr ⟨hv.1.2, htarget⟩, hv.1.1⟩)
  refine ⟨(fiberTarget d '' B)ᶜ, hbad.isOpen_compl, hnotbad, ?_⟩
  intro y hy v hv
  by_contra hvO
  obtain ⟨heq, htarget⟩ := (mem_physicalFiber_iff_target d v y.1 y.2).mp hv.1
  exact hy ⟨v, ⟨⟨hv.2, heq⟩, hvO⟩, htarget⟩

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.CompactFamilies =====

section

/-!
# Finite families capturing compact surviving pairs

Local inverse power charts at the finitely many central physical pairs in a
compact set give a finite common-power family. It captures every nearby pair
in that compact set at each common-value parameter. The analytic branches
themselves may leave the compact set, and no count is assigned to this family.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter Metric
open scoped Topology
open MaxModulusPoints.Blueprint

/-- A finite physical family with capture restricted to a fixed compact pair
set. Forward physical validity holds throughout the full parameter disk. -/
structure CompactPowerFamily {f : ℂ → ℂ} (d : NormalizedFunction f)
    (K : Set (ℂ × ℂ)) (s : ℂ) (p : OnePoint ℂ) where
  exponent : ℕ
  exponent_pos : 0 < exponent
  index : Type
  finite_index : Finite index
  pair : index → ℂ → ℂ × ℂ
  analytic_pair : ∀ i, AnalyticAt ℂ (pair i) 0
  central_pair : ∀ i, pair i 0 ∈ physicalFiber d s p ∩ K
  central_capture : ∀ v ∈ physicalFiber d s p ∩ K, ∃ i, pair i 0 = v
  radius : ℝ
  radius_pos : 0 < radius
  neighborhood : Set (ℂ × OnePoint ℂ)
  open_neighborhood : IsOpen neighborhood
  center_mem : (s, p) ∈ neighborhood
  forward : ∀ i t, t ∈ ball 0 radius →
    pair i t ∈ physicalFiber d ((pair i t).1 * (pair i t).2)
      (centeredValue p (t ^ exponent))
  capture : ∀ y ∈ neighborhood, ∀ t ∈ ball 0 radius,
    centeredValue p (t ^ exponent) = y.2 →
      ∀ v ∈ physicalFiber d y.1 y.2 ∩ K, ∃ i, pair i t = v

/-- Compact-restricted physical pairs placeholder a finite exact common-power
parametrization at every spherical value, including the value at the origin. -/
theorem exists_compact_power_family {f : ℂ → ℂ} (d : NormalizedFunction f)
    (K : Set (ℂ × ℂ)) (hK : IsCompact K) {s : ℂ} (hs : s ≠ 0) (p : OnePoint ℂ) :
    Nonempty (CompactPowerFamily d K s p) := by
  classical
  let I := physicalFiber d s p ∩ K
  letI : Fintype I := (finite_physicalFiber_inter_compact d hs p K hK).fintype
  have hAchart (i : I) := exists_logarithmic_power_coordinate d.entire d.at_zero
    d.nonconstant d.multiplicity i.property.1.2.1
  have hBchart (i : I) := exists_logarithmic_power_coordinate
    (entire_reflected d.entire) (reflected_zero_ne d.at_zero)
    (nonconstant_reflected d.nonconstant) d.multiplicity i.property.1.2.2
  choose cA hcA0 hcArep using hAchart
  choose cB hcB0 hcBrep using hBchart
  let orders : I × Bool → ℕ := fun ib => if ib.2 then (cA ib.1).order else (cB ib.1).order
  have horders : ∀ ib, 0 < orders ib := by
    rintro ⟨i, b⟩
    cases b <;> simp only [orders, Bool.false_eq_true, ite_false, ite_true]
    · exact (cB i).order_pos
    · exact (cA i).order_pos
  obtain ⟨N, hN, hcommon⟩ := exists_common_power orders horders
  choose k hkpos hkN using hcommon
  have hNA (i : I) : N = k (i, true) * (cA i).order := by simpa [orders] using hkN (i, true)
  have hNB (i : I) : N = k (i, false) * (cB i).order := by simpa [orders] using hkN (i, false)
  have hAfamily (i : I) := exists_exact_spherical_inverse_family (cA i) (hcA0 i)
    (logarithmicValue d.multiplicity d.g) p (hcArep i) (hkpos (i, true))
  have hBfamily (i : I) := exists_exact_spherical_inverse_family (cB i) (hcB0 i)
    (logarithmicValue d.multiplicity (reflected d.g)) p (hcBrep i) (hkpos (i, false))
  choose UA δA hUA haA hδA hexactA using hAfamily
  choose UB δB hUB haB hδB hexactB using hBfamily
  have hparams : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i : I,
      t ∈ ball 0 (δA i) ∧ t ∈ ball 0 (δB i) := by
    apply eventually_all.mpr
    intro i
    exact Filter.Eventually.and (ball_mem_nhds 0 (hδA i)) (ball_mem_nhds 0 (hδB i))
  obtain ⟨δ, hδ, hsmall⟩ := nhds_basis_ball.eventually_iff.mp hparams
  let O : Set (ℂ × ℂ) := ⋃ i : I, UA i ×ˢ UB i
  have hO : IsOpen O := isOpen_iUnion (fun i => (hUA i).prod (hUB i))
  have hcover : physicalFiber d s p ∩ K ⊆ O := by
    intro v hv
    exact mem_iUnion.mpr ⟨⟨v, hv⟩, haA ⟨v, hv⟩, haB ⟨v, hv⟩⟩
  obtain ⟨W, hW, hcenter, hcapture⟩ :=
    exists_neighborhood_capturing_compact_fiber d K hK s p O hO hcover
  let J := Σ i : I, PowerRootIndex (cA i).order × PowerRootIndex (cB i).order
  let P : J → ℂ → ℂ × ℂ := fun j t =>
    (inverseRoot (cA j.1) (k (j.1, true)) j.2.1 t,
      inverseRoot (cB j.1) (k (j.1, false)) j.2.2 t)
  have hP0 (j : J) : P j 0 = j.1.val := by
    apply Prod.ext
    · exact inverseRoot_center (cA j.1) (hkpos (j.1, true)) j.2.1
    · exact inverseRoot_center (cB j.1) (hkpos (j.1, false)) j.2.2
  refine ⟨{
    exponent := N
    exponent_pos := hN
    index := J
    finite_index := inferInstance
    pair := P
    analytic_pair := fun j => (analyticAt_inverseRoot (cA j.1) (hkpos (j.1, true)) j.2.1).prod
      (analyticAt_inverseRoot (cB j.1) (hkpos (j.1, false)) j.2.2)
    central_pair := fun j => hP0 j ▸ j.1.property
    central_capture := ?_
    radius := δ
    radius_pos := hδ
    neighborhood := W
    open_neighborhood := hW
    center_mem := hcenter
    forward := ?_
    capture := ?_ }⟩
  · intro v hv
    let i : I := ⟨v, hv⟩
    let ζA : PowerRootIndex (cA i).order :=
      ⟨1, Polynomial.one_mem_nthRootsFinset (cA i).order_pos⟩
    let ζB : PowerRootIndex (cB i).order :=
      ⟨1, Polynomial.one_mem_nthRootsFinset (cB i).order_pos⟩
    exact ⟨⟨i, ζA, ζB⟩, hP0 ⟨i, ζA, ζB⟩⟩
  · intro j t ht
    have hAmem : inverseRoot (cA j.1) (k (j.1, true)) j.2.1 t ∈
        {z ∈ UA j.1 | logarithmicValue d.multiplicity d.g z =
          centeredValue p (t ^ (k (j.1, true) * (cA j.1).order))} := by
      rw [hexactA j.1 t (hsmall ht j.1).1]
      exact mem_range_self j.2.1
    have hBmem : inverseRoot (cB j.1) (k (j.1, false)) j.2.2 t ∈
        {z ∈ UB j.1 | logarithmicValue d.multiplicity (reflected d.g) z =
          centeredValue p (t ^ (k (j.1, false) * (cB j.1).order))} := by
      rw [hexactB j.1 t (hsmall ht j.1).2]
      exact mem_range_self j.2.2
    exact ⟨rfl, by simpa only [← hNA j.1] using hAmem.2,
      by simpa only [← hNB j.1] using hBmem.2⟩
  · intro y hy t ht hvalue v hv
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcapture y hy hv)
    have hAmem : v.1 ∈ {z ∈ UA i | logarithmicValue d.multiplicity d.g z =
        centeredValue p (t ^ (k (i, true) * (cA i).order))} :=
      ⟨hi.1, by rw [← hNA i]; exact hv.1.2.1.trans hvalue.symm⟩
    have hBmem : v.2 ∈ {z ∈ UB i | logarithmicValue d.multiplicity (reflected d.g) z =
        centeredValue p (t ^ (k (i, false) * (cB i).order))} :=
      ⟨hi.2, by rw [← hNB i]; exact hv.1.2.2.trans hvalue.symm⟩
    rw [hexactA i t (hsmall ht i).1] at hAmem
    rw [hexactB i t (hsmall ht i).2] at hBmem
    obtain ⟨ζA, hζA⟩ := hAmem
    obtain ⟨ζB, hζB⟩ := hBmem
    exact ⟨⟨i, ζA, ζB⟩, Prod.ext hζA hζB⟩

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.CompactCovers =====

section

/-!
# Local covers from compact surviving pairs

Matching the spherical value radius to the parameter power keeps each full
raw image in the target window. One compact surviving pair covers every nearby
high-count target. Relative closedness extends that containment to its closure,
including at the value at the origin.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter Metric
open scoped Topology
open MaxModulusPoints.Blueprint

namespace CompactPowerFamily

variable {f : ℂ → ℂ} {d : NormalizedFunction f} {K : Set (ℂ × ℂ)}
    {s : ℂ} {p : OnePoint ℂ} (C : CompactPowerFamily d K s p)

def productFunction (i : C.index) (t : ℂ) : ℂ := (C.pair i t).1 * (C.pair i t).2

def rawTarget (i : C.index) (t : ℂ) : ℂ × OnePoint ℂ :=
  (C.productFunction i t, centeredValue p (t ^ C.exponent))

theorem analyticAt_productFunction (i : C.index) : AnalyticAt ℂ (C.productFunction i) 0 :=
  (analyticAt_fst.comp (C.analytic_pair i)).mul (analyticAt_snd.comp (C.analytic_pair i))

@[simp] theorem productFunction_zero (i : C.index) : C.productFunction i 0 = s :=
  (C.central_pair i).1.1

@[simp] theorem rawTarget_zero (i : C.index) : C.rawTarget i 0 = (s, p) := by
  simp [rawTarget, C.exponent_pos.ne']

def rawBranchUnion (J : Set C.index) (δ : ℝ) : Set (ℂ × OnePoint ℂ) :=
  ⋃ i : J, C.rawTarget i.val '' ball 0 δ

/-- A finite raw-image subunion is closed relative to its open value cylinder;
this statement uses only the parameter functions, without any capture claim. -/
theorem closure_rawBranchUnion_inter_valueCylinder_subset {δ : ℝ} (hδ : 0 < δ)
    (hcontinuous : ∀ i, ContinuousOn (C.pair i) (ball 0 δ)) (J : Set C.index) :
    closure (C.rawBranchUnion J δ) ∩
      (Prod.snd ⁻¹' (centeredValue p '' ball (0 : ℂ) (δ ^ C.exponent))) ⊆
        C.rawBranchUnion J δ := by
  letI := C.finite_index
  intro y hy
  obtain ⟨t₀, ht₀, hvalue⟩ := exists_parameter_in_matched_window p C.exponent_pos hδ hy.2
  have ht₀δ : ‖t₀‖ < δ := by simpa using ht₀
  obtain ⟨τ, hτlo, hτδ⟩ := exists_between ht₀δ
  have hτ : 0 < τ := (norm_nonneg _).trans_lt hτlo
  let V : Set (ℂ × OnePoint ℂ) :=
    Prod.snd ⁻¹' (centeredValue p '' ball (0 : ℂ) (τ ^ C.exponent))
  have hV : IsOpen V :=
    (isOpen_centeredValue_image_ball p (pow_pos hτ _)).preimage continuous_snd
  have hyV : y ∈ V := by
    refine ⟨t₀ ^ C.exponent, ?_, hvalue⟩
    have hpower := (pow_lt_pow_iff_left₀ (norm_nonneg t₀) hτ.le C.exponent_pos.ne').mpr hτlo
    simpa only [mem_ball, dist_zero_right, norm_pow] using hpower
  let A : Set (ℂ × OnePoint ℂ) := ⋃ i : J, C.rawTarget i.val '' closedBall 0 τ
  have hrawcont (i : C.index) : ContinuousOn (C.rawTarget i) (closedBall 0 τ) := by
    have hP := (hcontinuous i).mono (closedBall_subset_ball hτδ)
    change ContinuousOn (fun t => ((C.pair i t).1 * (C.pair i t).2,
      centeredValue p (t ^ C.exponent))) (closedBall 0 τ)
    exact (hP.fst.mul hP.snd).prodMk
      (((continuous_centeredValue p).comp (continuous_id.pow C.exponent)).continuousOn)
  have hA : IsCompact A := isCompact_iUnion (fun i : J =>
    (isCompact_closedBall (0 : ℂ) τ).image_of_continuousOn (hrawcont i.val))
  have hsub : C.rawBranchUnion J δ ∩ V ⊆ A := by
    rintro z ⟨hzraw, hzV⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzraw
    obtain ⟨t, ht, rfl⟩ := hi
    have htτ : t ∈ ball (0 : ℂ) τ :=
      parameter_mem_of_matched_window p C.exponent_pos hτ hzV
    exact mem_iUnion.mpr ⟨i, t, ball_subset_closedBall htτ, rfl⟩
  have hyA : y ∈ A := closure_minimal hsub hA.isClosed
    (mem_closure_inter_of_isOpen hy.1 hV hyV)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hyA
  obtain ⟨t, ht, htarget⟩ := hi
  exact mem_iUnion.mpr ⟨i, t, closedBall_subset_ball hτδ ht, htarget⟩

end CompactPowerFamily

/-- A matched compact-survivor cover of the high-count closure. It need not
enumerate any escaping physical pairs or cover the whole actual image. -/
structure CompactHighCover {f : ℂ → ℂ} {d : NormalizedFunction f}
    {K : Set (ℂ × ℂ)} {s : ℂ} {p : OnePoint ℂ}
    (C : CompactPowerFamily d K s p) (L : ℕ) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ C.radius
  window : Set (ℂ × OnePoint ℂ)
  open_window : IsOpen window
  center_mem : (s, p) ∈ window
  neighborhood_subset : window ⊆ C.neighborhood
  value_window : window ⊆ Prod.snd ⁻¹' (centeredValue p '' ball (0 : ℂ) (radius ^ C.exponent))
  product_nonzero : ∀ y ∈ window, y.1 ≠ 0
  analytic_pair : ∀ i, AnalyticOnNhd ℂ (C.pair i) (ball 0 radius)
  rawTarget_mem_window : ∀ i t, t ∈ ball 0 radius → C.rawTarget i t ∈ window
  closure_cover : closure (highRegularTargets d L) ∩ window ⊆ C.rawBranchUnion univ radius

namespace CompactPowerFamily

variable {f : ℂ → ℂ} {d : NormalizedFunction f} {K : Set (ℂ × ℂ)}
    {s : ℂ} {p : OnePoint ℂ} (C : CompactPowerFamily d K s p)

/-- If every nearby high-count target has a compact survivor, its closure has
a matched finite raw-image cover with arbitrarily small parameter radius. -/
theorem exists_high_closure_cover (L : ℕ) (hs : s ≠ 0)
    (hsurvive : ∀ y ∈ highRegularTargets d L, y.1 ∈ ball s 1 →
      (physicalFiber d y.1 y.2 ∩ K).Nonempty)
    {r : ℝ} (hr : 0 < r) :
    ∃ D : CompactHighCover C L, D.radius ≤ r := by
  letI := C.finite_index
  obtain ⟨U₀, V, hU₀, hV, hsU₀, hpV, hUV⟩ :=
    isOpen_prod_iff.mp C.open_neighborhood s p C.center_mem
  let U : Set ℂ := U₀ ∩ (ball s 1 ∩ {z | z ≠ 0})
  have hU : IsOpen U := hU₀.inter (isOpen_ball.inter isOpen_ne)
  have hsU : s ∈ U := ⟨hsU₀, mem_ball_self zero_lt_one, hs⟩
  have hproduct : ∀ i, ∀ᶠ t in 𝓝 (0 : ℂ), C.productFunction i t ∈ U := by
    intro i
    apply (C.analyticAt_productFunction i).continuousAt.eventually
    rw [C.productFunction_zero]
    exact hU.mem_nhds hsU
  have hvalue : ∀ᶠ t in 𝓝 (0 : ℂ), centeredValue p (t ^ C.exponent) ∈ V := by
    apply ((continuous_centeredValue p).comp (continuous_id.pow C.exponent)).continuousAt.eventually
    change V ∈ 𝓝 (centeredValue p ((0 : ℂ) ^ C.exponent))
    rw [zero_pow C.exponent_pos.ne', centeredValue_zero]
    exact hV.mem_nhds hpV
  have hparams : ∀ᶠ t in 𝓝 (0 : ℂ),
      (∀ i, C.productFunction i t ∈ U ∧ AnalyticAt ℂ (C.pair i) t) ∧
      centeredValue p (t ^ C.exponent) ∈ V := by
    apply Filter.Eventually.and _ hvalue
    apply eventually_all.mpr
    intro i
    exact (hproduct i).and (C.analytic_pair i).eventually_analyticAt
  obtain ⟨η, hη, hsmall⟩ := nhds_basis_ball.eventually_iff.mp hparams
  let δ : ℝ := min η (min C.radius r)
  have hδ : 0 < δ := lt_min hη (lt_min C.radius_pos hr)
  have hδη : δ ≤ η := min_le_left _ _
  have hδC : δ ≤ C.radius := (min_le_right _ _).trans (min_le_left _ _)
  have hδr : δ ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  let W : Set (ℂ × OnePoint ℂ) := U ×ˢ (centeredValue p '' ball (0 : ℂ) (δ ^ C.exponent))
  have hW : IsOpen W := hU.prod (isOpen_centeredValue_image_ball p (pow_pos hδ _))
  have hcenter : (s, p) ∈ W :=
    ⟨hsU, 0, mem_ball_self (pow_pos hδ _), centeredValue_zero p⟩
  have hWsub : W ⊆ C.neighborhood := by
    intro y hy
    obtain ⟨t, ht, htarget⟩ := exists_parameter_in_matched_window p C.exponent_pos hδ hy.2
    exact hUV ⟨hy.1.1, htarget ▸ (hsmall (ball_subset_ball hδη ht)).2⟩
  have hanalytic : ∀ i, AnalyticOnNhd ℂ (C.pair i) (ball 0 δ) :=
    fun i t ht => ((hsmall (ball_subset_ball hδη ht)).1 i).2
  have hrawW (i : C.index) (t : ℂ) (ht : t ∈ ball 0 δ) : C.rawTarget i t ∈ W := by
    have htδ : ‖t‖ < δ := by simpa using ht
    have hpower : t ^ C.exponent ∈ ball (0 : ℂ) (δ ^ C.exponent) := by
      have := (pow_lt_pow_iff_left₀ (norm_nonneg t) hδ.le C.exponent_pos.ne').mpr htδ
      simpa only [mem_ball, dist_zero_right, norm_pow] using this
    exact ⟨(hsmall (ball_subset_ball hδη ht)).1 i |>.1, t ^ C.exponent, hpower, rfl⟩
  have hhigh : highRegularTargets d L ∩ W ⊆ C.rawBranchUnion univ δ := by
    rintro y ⟨hyhigh, hyW⟩
    obtain ⟨v, hv⟩ := hsurvive y hyhigh hyW.1.2.1
    obtain ⟨t, ht, hvalue⟩ := exists_parameter_in_matched_window p C.exponent_pos hδ hyW.2
    obtain ⟨i, hi⟩ := C.capture y (hWsub hyW) t (ball_subset_ball hδC ht) hvalue v hv
    refine mem_iUnion.mpr ⟨⟨i, mem_univ i⟩, t, ht, ?_⟩
    apply Prod.ext
    · change (C.pair i t).1 * (C.pair i t).2 = y.1
      rw [hi]
      exact hv.1.1
    · exact hvalue
  refine ⟨{
    radius := δ
    radius_pos := hδ
    radius_le := hδC
    window := W
    open_window := hW
    center_mem := hcenter
    neighborhood_subset := hWsub
    value_window := fun y hy => hy.2
    product_nonzero := fun y hy => hy.1.2.2
    analytic_pair := hanalytic
    rawTarget_mem_window := hrawW
    closure_cover := ?_ }, hδr⟩
  intro y hy
  have hyraw : y ∈ closure (C.rawBranchUnion univ δ) :=
    closure_mono hhigh (mem_closure_inter_of_isOpen hy.1 hW hy.2)
  exact C.closure_rawBranchUnion_inter_valueCylinder_subset hδ
    (fun i => (hanalytic i).continuousOn) univ ⟨hyraw, hy.2.2⟩

end CompactPowerFamily

/-- A small-coordinate bound supplies one fixed compact survivor family whose
high-closure covers can be chosen with arbitrarily small parameter radii. -/
theorem exists_arbitrarily_small_compact_high_covers {f : ℂ → ℂ}
    (d : NormalizedFunction f) (L : ℕ) (hsmall : SmallCoordinateBound d L)
    {s : ℂ} (hs : s ≠ 0) (p : OnePoint ℂ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∃ C : CompactPowerFamily d (survivorCompact ε (‖s‖ + 1)) s p,
        ∀ r : ℝ, 0 < r → ∃ D : CompactHighCover C L, D.radius ≤ r := by
  obtain ⟨ε, hε, hsurvivors⟩ := exists_bounded_survivors d L hsmall
  obtain ⟨C⟩ := exists_compact_power_family d (survivorCompact ε (‖s‖ + 1))
    (isCompact_survivorCompact ε (‖s‖ + 1)) hs p
  refine ⟨ε, hε, C, ?_⟩
  intro r hr
  apply C.exists_high_closure_cover L hs _ hr
  intro y hyhigh hyball
  have hnorm : ‖y.1‖ ≤ ‖s‖ + 1 := by
    have hdist : ‖y.1 - s‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hyball
    calc
      ‖y.1‖ = ‖(y.1 - s) + s‖ := by rw [sub_add_cancel]
      _ ≤ ‖y.1 - s‖ + ‖s‖ := norm_add_le _ _
      _ ≤ 1 + ‖s‖ := add_le_add hdist.le le_rfl
      _ = ‖s‖ + 1 := add_comm _ _
  exact hsurvivors (‖s‖ + 1) y.1 y.2 hyhigh.1 hnorm hyhigh.2.choose_spec.2.2.2

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.CompactGraphs =====

section

/-!
# Local graphs of compact-survivor images

Stabilize the finitely many rotated product comparisons. At a noncentral
parameter, invert the common value and identify the germs of all graphs through
the target. Continuity removes the other graphs, so the finite raw union is
locally contained in one analytic graph, without any full-fiber capture claim.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter Metric
open scoped Topology
open MaxModulusPoints.Blueprint

universe u

/-- Persistent central collisions select one graph locally from a finite
continuous graph family. -/
theorem finite_graphs_eventually_single {ι : Type u} [Finite ι]
    (ψ : ι → ℂ → ℂ) (j : ι) (q₀ : ℂ)
    (hcontinuous : ∀ i, ContinuousAt (ψ i) q₀)
    (hcollision : ∀ i, ψ i q₀ = ψ j q₀ → ∀ᶠ q in 𝓝 q₀, ψ i q = ψ j q) :
    ∀ᶠ v : ℂ × ℂ in 𝓝 (ψ j q₀, q₀),
      (∃ i, v.1 = ψ i v.2) → v.1 = ψ j v.2 := by
  have hselect : ∀ i, ∀ᶠ v : ℂ × ℂ in 𝓝 (ψ j q₀, q₀),
      v.1 = ψ i v.2 → v.1 = ψ j v.2 := by
    intro i
    by_cases hi : ψ i q₀ = ψ j q₀
    · have hevent : ∀ᶠ v : ℂ × ℂ in 𝓝 (ψ j q₀, q₀), ψ i v.2 = ψ j v.2 :=
        (continuous_snd.tendsto (ψ j q₀, q₀)).eventually (hcollision i hi)
      filter_upwards [hevent] with v hv heq
      exact heq.trans hv
    · have hcont : ContinuousAt (fun v : ℂ × ℂ => v.1 - ψ i v.2) (ψ j q₀, q₀) :=
        continuous_fst.continuousAt.sub ((hcontinuous i).comp continuous_snd.continuousAt)
      have hne : ψ j q₀ - ψ i q₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
      have hevent : ∀ᶠ v : ℂ × ℂ in 𝓝 (ψ j q₀, q₀), v.1 - ψ i v.2 ≠ 0 :=
        hcont.eventually (isOpen_ne.mem_nhds hne)
      filter_upwards [hevent] with v hv heq
      exact False.elim (hv (sub_eq_zero.mpr heq))
  filter_upwards [eventually_all.mpr hselect] with v hv hmem
  obtain ⟨i, hi⟩ := hmem
  exact hv i hi

namespace CompactPowerFamily

variable {f : ℂ → ℂ} {d : NormalizedFunction f} {K : Set (ℂ × ℂ)}
    {s : ℂ} {p : OnePoint ℂ} (C : CompactPowerFamily d K s p)

def RotatedProductStability (δ : ℝ) : Prop :=
  ∀ (i j : C.index) (ω : PowerRootIndex C.exponent) t, t ∈ ball 0 δ → t ≠ 0 →
    (C.productFunction i (ω.val * t) = C.productFunction j t ↔
      ∀ᶠ u in 𝓝 (0 : ℂ), C.productFunction i (ω.val * u) = C.productFunction j u)

theorem exists_rotated_product_stability : ∃ δ : ℝ, 0 < δ ∧ C.RotatedProductStability δ := by
  letI := C.finite_index
  let I := C.index × C.index × PowerRootIndex C.exponent
  let F : I → ℂ → ℂ := fun i t => C.productFunction i.1 (i.2.2.val * t)
  let G : I → ℂ → ℂ := fun i t => C.productFunction i.2.1 t
  have hF : ∀ i, AnalyticAt ℂ (F i) 0 := by
    intro i
    have hprod : AnalyticAt ℂ (C.productFunction i.1) (i.2.2.val * (0 : ℂ)) := by
      simpa only [mul_zero] using C.analyticAt_productFunction i.1
    exact AnalyticAt.comp (f := fun t : ℂ => i.2.2.val * t)
      (g := C.productFunction i.1) hprod (analyticAt_const.mul analyticAt_id)
  have hG : ∀ i, AnalyticAt ℂ (G i) 0 := fun i => C.analyticAt_productFunction i.2.1
  obtain ⟨δ, hδ, hcomp⟩ := analytic_comparisons_stabilize F G hF hG
  exact ⟨δ, hδ, fun i j ω t ht ht0 => hcomp (i, j, ω) t ht ht0⟩

theorem RotatedProductStability.mono {δ η : ℝ} (h : C.RotatedProductStability δ)
    (hη : η ≤ δ) : C.RotatedProductStability η := by
  intro i j ω t ht ht0
  exact h i j ω t (ball_subset_ball hη ht) ht0

theorem product_eqOn_of_rotated_intersection {δ : ℝ} (hδ : 0 < δ)
    (hanalytic : ∀ i, AnalyticOnNhd ℂ (C.pair i) (ball 0 δ))
    (hstable : C.RotatedProductStability δ)
    (i j : C.index) (ω : PowerRootIndex C.exponent) {t : ℂ}
    (ht : t ∈ ball 0 δ) (ht0 : t ≠ 0)
    (heq : C.productFunction i (ω.val * t) = C.productFunction j t) :
    EqOn (fun u => C.productFunction i (ω.val * u)) (C.productFunction j) (ball 0 δ) := by
  have hproducts (k : C.index) : AnalyticOnNhd ℂ (C.productFunction k) (ball 0 δ) :=
    fun u hu => (analyticAt_fst.comp (hanalytic k u hu)).mul
      (analyticAt_snd.comp (hanalytic k u hu))
  have hrot : AnalyticOnNhd ℂ (fun u => C.productFunction i (ω.val * u)) (ball 0 δ) := by
    intro u hu
    exact AnalyticAt.comp (f := fun z : ℂ => ω.val * z) (g := C.productFunction i)
      (hproducts i _ (rotation_mem_ball C.exponent_pos ω hu)) (analyticAt_const.mul analyticAt_id)
  exact hrot.eqOn_of_preconnected_of_eventuallyEq (hproducts j) (convex_ball (0 : ℂ) δ).isPreconnected
    (mem_ball_self hδ) ((hstable i j ω t ht ht0).mp heq)

/-- Near a noncentral raw target, every finite-valued point in the raw union
lies on one analytic graph over its value coordinate. -/
theorem exists_raw_local_graph {δ : ℝ} (hδ : 0 < δ)
    (hanalytic : ∀ i, AnalyticOnNhd ℂ (C.pair i) (ball 0 δ))
    (hstable : C.RotatedProductStability δ)
    (j : C.index) {t : ℂ} (ht : t ∈ ball 0 δ) (ht0 : t ≠ 0) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ (finiteParameterValue p C.exponent t) ∧
      ψ (finiteParameterValue p C.exponent t) = C.productFunction j t ∧
      ∀ᶠ v : ℂ × ℂ in 𝓝 (C.productFunction j t, finiteParameterValue p C.exponent t),
        (v.1, (v.2 : OnePoint ℂ)) ∈ C.rawBranchUnion univ δ → v.1 = ψ v.2 := by
  classical
  letI := C.finite_index
  let q₀ : ℂ := finiteParameterValue p C.exponent t
  let s₀ : ℂ := C.productFunction j t
  obtain ⟨R, hR, hRcenter, hRright⟩ := exists_inverse_value_parameter p C.exponent_pos ht0
  have hRcenter' : R q₀ = t := hRcenter
  let I := C.index × PowerRootIndex C.exponent
  let ψ : I → ℂ → ℂ := fun i q => C.productFunction i.1 (i.2.val * R q)
  let ωone : PowerRootIndex C.exponent :=
    ⟨1, Polynomial.one_mem_nthRootsFinset C.exponent_pos⟩
  let base : I := (j, ωone)
  have hbase (q : ℂ) : ψ base q = C.productFunction j (R q) := by simp [ψ, base, ωone]
  have hbase₀ : ψ base q₀ = s₀ := by rw [hbase, hRcenter]
  have hRball : ∀ᶠ q in 𝓝 q₀, R q ∈ ball (0 : ℂ) δ := by
    have hcenterball : R q₀ ∈ ball (0 : ℂ) δ := by rw [hRcenter]; exact ht
    exact hR.continuousAt.eventually (isOpen_ball.mem_nhds hcenterball)
  have hψ : ∀ i, AnalyticAt ℂ (ψ i) q₀ := by
    intro i
    have hparameter : AnalyticAt ℂ (fun q : ℂ => i.2.val * R q) q₀ := analyticAt_const.mul hR
    have hP := hanalytic i.1 (i.2.val * R q₀)
      (rotation_mem_ball C.exponent_pos i.2 (by rw [hRcenter]; exact ht))
    have hS := (analyticAt_fst.comp hP).mul (analyticAt_snd.comp hP)
    exact AnalyticAt.comp (f := fun q : ℂ => i.2.val * R q) (g := C.productFunction i.1) hS hparameter
  have hcollision : ∀ i, ψ i q₀ = ψ base q₀ → ∀ᶠ q in 𝓝 q₀, ψ i q = ψ base q := by
    intro i heq
    have hprod : C.productFunction i.1 (i.2.val * t) = C.productFunction j t := by
      simpa only [ψ, hRcenter', hbase, one_mul] using heq
    have heqOn := C.product_eqOn_of_rotated_intersection hδ hanalytic hstable i.1 j i.2 ht ht0 hprod
    filter_upwards [hRball] with q hqball
    rw [hbase]
    exact heqOn hqball
  have hselect : ∀ᶠ v : ℂ × ℂ in 𝓝 (s₀, q₀),
      (∃ i, v.1 = ψ i v.2) → v.1 = ψ base v.2 := by
    simpa only [hbase₀] using finite_graphs_eventually_single ψ base q₀
      (fun i => (hψ i).continuousAt) hcollision
  have hparamV : ∀ᶠ v : ℂ × ℂ in 𝓝 (s₀, q₀), R v.2 ≠ 0 ∧
      centeredValue p ((R v.2) ^ C.exponent) = (v.2 : OnePoint ℂ) :=
    (continuous_snd.tendsto (s₀, q₀)).eventually hRright
  refine ⟨ψ base, hψ base, hbase₀, ?_⟩
  filter_upwards [hselect, hparamV] with v hvselect hvr hvraw
  obtain ⟨i, hi⟩ := mem_iUnion.mp hvraw
  obtain ⟨u, _, huvalue⟩ := hi
  have hpower : u ^ C.exponent = (R v.2) ^ C.exponent := centeredValue_injective p
    ((congrArg Prod.snd huvalue).trans hvr.2.symm)
  obtain ⟨ω, hω, huω⟩ := exists_root_of_unity_mul C.exponent_pos hpower
  let ωindex : PowerRootIndex C.exponent :=
    ⟨ω, (Polynomial.mem_nthRootsFinset C.exponent_pos 1).mpr hω⟩
  apply hvselect
  refine ⟨(i.val, ωindex), ?_⟩
  have hprod : C.productFunction i.val u = v.1 := congrArg Prod.fst huvalue
  change v.1 = C.productFunction i.val (ω * R v.2)
  rw [← huω]
  exact hprod.symm

end CompactPowerFamily

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.OmittedContinuation =====

section

/-!
# Continuation through the value at the origin

A complete branch in the high-count closure fills a local graph over the value
coordinate. Hence membership in that closure is open along each punctured
compact-survivor branch. It is also closed, so connectedness propagates one
noncentral member throughout the punctured disk and closedness includes its
center.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter Metric
open scoped Topology
open MaxModulusPoints.Blueprint

namespace CompleteHighBranch

/-- A complete branch constrained to a local graph fills a neighborhood of
that graph, since its positive-power value parameter covers a neighborhood. -/
theorem eventually_graph_mem_high {f : ℂ → ℂ} {d : NormalizedFunction f}
    {L : ℕ} {s q : ℂ} (B : CompleteHighBranch d L s (q : OnePoint ℂ))
    (ψ : ℂ → ℂ)
    (hgraph : ∀ᶠ v : ℂ × ℂ in 𝓝 (s, q),
      (v.1, (v.2 : OnePoint ℂ)) ∈ closure (highRegularTargets d L) → v.1 = ψ v.2) :
    ∀ᶠ q' in 𝓝 q, (ψ q', (q' : OnePoint ℂ)) ∈ closure (highRegularTargets d L) := by
  let P : ℂ → ℂ := fun t => (B.pair t).1 * (B.pair t).2
  let F : ℂ → ℂ × ℂ := fun t => (P t, q + t ^ B.exponent)
  have hP0 : P 0 = s := B.central_pair.1
  have hpair : ContinuousAt B.pair 0 :=
    (B.analytic_pair 0 (mem_ball_self B.radius_pos)).continuousAt
  have hP : ContinuousAt P 0 := hpair.fst.mul hpair.snd
  have hF : ContinuousAt F 0 :=
    hP.prodMk ((continuous_const.add (continuous_id.pow B.exponent)).continuousAt)
  have hF0 : F 0 = (s, q) := by simp [F, hP0, B.exponent_pos.ne']
  have hFtendsto : Tendsto F (𝓝 0) (𝓝 (s, q)) := by
    simpa only [hF0] using hF.tendsto
  have hgood : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ ball 0 B.radius ∧ P t = ψ (q + t ^ B.exponent) := by
    filter_upwards [ball_mem_nhds 0 B.radius_pos, hFtendsto.eventually hgraph] with t ht hg
    refine ⟨ht, hg ?_⟩
    simpa [F, P, centeredValue] using B.high t ht
  obtain ⟨δ, hδ, hsmall⟩ := nhds_basis_ball.eventually_iff.mp hgood
  filter_upwards [ball_mem_nhds q (pow_pos hδ B.exponent)] with q' hq'
  have hvalue : (q' : OnePoint ℂ) ∈
      centeredValue (q : OnePoint ℂ) '' ball (0 : ℂ) (δ ^ B.exponent) := by
    refine ⟨q' - q, ?_, ?_⟩
    · simpa only [mem_ball, dist_zero_right, dist_eq_norm, sub_zero] using hq'
    · simp [centeredValue]
  obtain ⟨t, ht, htarget⟩ :=
    exists_parameter_in_matched_window (q : OnePoint ℂ) B.exponent_pos hδ hvalue
  have hfinite : q + t ^ B.exponent = q' := by simpa [centeredValue] using htarget
  have hprod : P t = ψ q' := by simpa only [hfinite] using (hsmall ht).2
  have hhigh := B.high t (hsmall ht).1
  change (P t, centeredValue (q : OnePoint ℂ) (t ^ B.exponent)) ∈ _ at hhigh
  rwa [hprod, htarget] at hhigh

end CompleteHighBranch

/-- A punctured complex disk is preconnected: it is the exponential image
of a left half-plane. -/
theorem isPreconnected_punctured_complex_ball {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected (ball (0 : ℂ) δ \ {0}) := by
  have himage : Complex.exp '' {z : ℂ | z.re < Real.log δ} = ball (0 : ℂ) δ \ {0} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, Complex.exp_ne_zero w⟩
      have hnorm : ‖Complex.exp w‖ < δ := by
        rw [Complex.norm_exp]
        exact (Real.exp_lt_exp.mpr hw).trans_eq (Real.exp_log hδ)
      simpa using hnorm
    · rintro ⟨hz, hz0⟩
      refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
      change (Complex.log z).re < Real.log δ
      rw [Complex.log_re]
      exact Real.log_lt_log (norm_pos_iff.mpr hz0) (by simpa using hz)
  rw [← himage]
  exact (convex_halfSpace_re_lt (Real.log δ)).isPreconnected.image Complex.exp
    Complex.continuous_exp.continuousOn

namespace CompactHighCover

variable {f : ℂ → ℂ} {d : NormalizedFunction f} {K : Set (ℂ × ℂ)}
    {s : ℂ} {p : OnePoint ℂ} {L : ℕ} {C : CompactPowerFamily d K s p}
    (D : CompactHighCover C L)

/-- At a noncentral high-closure member away from the omitted value, local
graph filling makes high-closure membership open along the raw branch. -/
theorem eventually_high_closure_of_mem (hsmall : SmallCoordinateBound d L)
    (hstable : C.RotatedProductStability D.radius) (j : C.index) {t : ℂ}
    (ht : t ∈ ball 0 D.radius) (ht0 : t ≠ 0)
    (hhigh : C.rawTarget j t ∈ closure (highRegularTargets d L))
    (hqm : finiteParameterValue p C.exponent t ≠ (d.multiplicity : ℂ)) :
    ∀ᶠ u in 𝓝 t, C.rawTarget j u ∈ closure (highRegularTargets d L) := by
  let q : ℂ := finiteParameterValue p C.exponent t
  let a : ℂ := C.productFunction j t
  have htarget : C.rawTarget j t = (a, (q : OnePoint ℂ)) :=
    Prod.ext rfl (centeredValue_pow_eq_coe p C.exponent ht0)
  have hhigh' : (a, (q : OnePoint ℂ)) ∈ closure (highRegularTargets d L) :=
    htarget ▸ hhigh
  have hq : (q : OnePoint ℂ) ≠ ((d.multiplicity : ℂ) : OnePoint ℂ) := by
    intro heq
    exact hqm (OnePoint.coe_injective heq)
  obtain ⟨B⟩ := exists_complete_high_branch_of_value_ne d L hsmall hhigh' hq
  obtain ⟨ψ, _, _, hgraph⟩ :=
    C.exists_raw_local_graph D.radius_pos D.analytic_pair hstable j ht ht0
  have hcenterW : (a, (q : OnePoint ℂ)) ∈ D.window :=
    htarget ▸ D.rawTarget_mem_window j t ht
  have hmap : Continuous (fun v : ℂ × ℂ => (v.1, (v.2 : OnePoint ℂ))) :=
    continuous_fst.prodMk (OnePoint.continuous_coe.comp continuous_snd)
  have hwindow : ∀ᶠ v : ℂ × ℂ in 𝓝 (a, q), (v.1, (v.2 : OnePoint ℂ)) ∈ D.window :=
    (hmap.tendsto (a, q)).eventually (D.open_window.mem_nhds hcenterW)
  have hHgraph : ∀ᶠ v : ℂ × ℂ in 𝓝 (a, q),
      (v.1, (v.2 : OnePoint ℂ)) ∈ closure (highRegularTargets d L) → v.1 = ψ v.2 := by
    filter_upwards [hgraph, hwindow] with v hvgraph hvW hvH
    exact hvgraph (D.closure_cover ⟨hvH, hvW⟩)
  have hfill := B.eventually_graph_mem_high ψ hHgraph
  let F : ℂ → ℂ × ℂ := fun u => (C.productFunction j u, finiteParameterValue p C.exponent u)
  have hpair : ContinuousAt (C.pair j) t := (D.analytic_pair j t ht).continuousAt
  have hvalue := (analyticAt_finiteParameterValue p C.exponent ht0).continuousAt
  have hF : ContinuousAt F t := (hpair.fst.mul hpair.snd).prodMk hvalue
  have hlocal := hF.tendsto.eventually hgraph
  have hfilled := hvalue.tendsto.eventually hfill
  filter_upwards [hlocal, hfilled, isOpen_ball.mem_nhds ht, eventually_ne_nhds ht0]
    with u hugraph huH huball hu0
  have hval := centeredValue_pow_eq_coe p C.exponent hu0
  have huraw : (C.productFunction j u, (finiteParameterValue p C.exponent u : OnePoint ℂ)) ∈
      C.rawBranchUnion univ D.radius := by
    rw [← hval]
    exact mem_iUnion.mpr ⟨⟨j, mem_univ j⟩, u, huball, rfl⟩
  have hprod : C.productFunction j u = ψ (finiteParameterValue p C.exponent u) := hugraph huraw
  change (C.productFunction j u, centeredValue p (u ^ C.exponent)) ∈ _
  rw [hval, hprod]
  exact huH

end CompactHighCover

namespace CompactHighCover

variable {f : ℂ → ℂ} {d : NormalizedFunction f} {K : Set (ℂ × ℂ)}
    {s : ℂ} {L : ℕ}
    {C : CompactPowerFamily d K s ((d.multiplicity : ℂ) : OnePoint ℂ)}
    (D : CompactHighCover C L)

/-- A single noncentral high-closure member propagates throughout its punctured
survivor disk by the clopen property in a preconnected parameter domain. -/
theorem high_on_punctured_disk_of_mem (hsmall : SmallCoordinateBound d L)
    (hstable : C.RotatedProductStability D.radius) (j : C.index) {t : ℂ}
    (ht : t ∈ ball 0 D.radius) (ht0 : t ≠ 0)
    (hhigh : C.rawTarget j t ∈ closure (highRegularTargets d L)) :
    ∀ u ∈ ball 0 D.radius, u ≠ 0 → C.rawTarget j u ∈ closure (highRegularTargets d L) := by
  let X : Set ℂ := ball 0 D.radius \ {0}
  let F : X → ℂ × OnePoint ℂ := fun x => C.rawTarget j x.val
  let A : Set X := F ⁻¹' closure (highRegularTargets d L)
  have hraw : ContinuousOn (C.rawTarget j) (ball 0 D.radius) := by
    have hpair := (D.analytic_pair j).continuousOn
    exact (hpair.fst.mul hpair.snd).prodMk
      (((continuous_centeredValue _).comp (continuous_id.pow C.exponent)).continuousOn)
  have hF : Continuous F := (hraw.mono sdiff_subset).domRestrict
  have hclosed : IsClosed A := isClosed_closure.preimage hF
  have hopen : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hqm : finiteParameterValue ((d.multiplicity : ℂ) : OnePoint ℂ) C.exponent x.val ≠
        (d.multiplicity : ℂ) := by
      intro heq
      have hpow : x.val ^ C.exponent = 0 := by
        simpa [finiteParameterValue, add_eq_left] using heq
      exact pow_ne_zero _ x.property.2 hpow
    have hevent := D.eventually_high_closure_of_mem hsmall hstable j x.property.1
      x.property.2 hx hqm
    exact (continuous_subtype_val.tendsto x).eventually hevent
  letI : PreconnectedSpace X :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_punctured_complex_ball D.radius_pos)
  have hnonempty : A.Nonempty := ⟨⟨t, ht, ht0⟩, hhigh⟩
  have huniv : A = univ := (show IsClopen A from ⟨hclosed, hopen⟩).eq_univ hnonempty
  intro u hu hu0
  have hmem : (⟨u, hu, hu0⟩ : X) ∈ A := by rw [huniv]; exact mem_univ _
  exact hmem

end CompactHighCover

/-- Every omitted-value point of the high-count closure lies on a complete
analytic physical branch contained in that closure. -/
theorem exists_complete_high_branch_at_omitted {f : ℂ → ℂ}
    (d : NormalizedFunction f) (L : ℕ) (hsmall : SmallCoordinateBound d L)
    {s : ℂ} (hy : (s, ((d.multiplicity : ℂ) : OnePoint ℂ)) ∈
      closure (highRegularTargets d L)) :
    Nonempty (CompleteHighBranch d L s ((d.multiplicity : ℂ) : OnePoint ℂ)) := by
  have hs : s ≠ 0 := by
    intro hs
    exact zero_not_mem_high_count_projection d L hsmall ⟨(s, _), hy, hs⟩
  obtain ⟨ε, _, C, hcovers⟩ := exists_arbitrarily_small_compact_high_covers d L hsmall hs
    ((d.multiplicity : ℂ) : OnePoint ℂ)
  obtain ⟨r, hr, hstable⟩ := C.exists_rotated_product_stability
  obtain ⟨D, hDr⟩ := hcovers r hr
  have hstableD : C.RotatedProductStability D.radius :=
    CompactPowerFamily.RotatedProductStability.mono C hstable hDr
  obtain ⟨y, hyW, hyE⟩ := _root_.mem_closure_iff.mp hy D.window D.open_window D.center_mem
  have hyH := subset_closure hyE
  obtain ⟨i, hi⟩ := mem_iUnion.mp (D.closure_cover ⟨hyH, hyW⟩)
  obtain ⟨t, ht, htarget⟩ := hi
  have ht0 : t ≠ 0 := by
    intro hzero
    have hvalue : y.2 = ((d.multiplicity : ℂ) : OnePoint ℂ) := by
      rw [← htarget, hzero, C.rawTarget_zero]
    obtain ⟨q, hq, hqm, _⟩ := hyE.2
    exact hqm (OnePoint.coe_injective (hq.symm.trans hvalue))
  have hrawH : C.rawTarget i.val t ∈ closure (highRegularTargets d L) := htarget ▸ hyH
  have hpunc := D.high_on_punctured_disk_of_mem hsmall hstableD i.val ht ht0 hrawH
  refine ⟨{
    exponent := C.exponent
    exponent_pos := C.exponent_pos
    radius := D.radius
    radius_pos := D.radius_pos
    pair := C.pair i.val
    analytic_pair := D.analytic_pair i.val
    central_pair := (C.central_pair i.val).1
    forward := fun u hu => C.forward i.val u (ball_subset_ball D.radius_le hu)
    high := ?_ }⟩
  intro u hu
  by_cases hu0 : u = 0
  · subst u
    change C.rawTarget i.val 0 ∈ _
    rw [C.rawTarget_zero]
    exact hy
  · exact hpunc u hu hu0

/-- Every spherical point of the high-count closure has a complete analytic
physical branch in that closure. -/
theorem exists_complete_high_branch {f : ℂ → ℂ} (d : NormalizedFunction f)
    (L : ℕ) (hsmall : SmallCoordinateBound d L)
    {s : ℂ} {p : OnePoint ℂ} (hy : (s, p) ∈ closure (highRegularTargets d L)) :
    Nonempty (CompleteHighBranch d L s p) := by
  by_cases hp : p = ((d.multiplicity : ℂ) : OnePoint ℂ)
  · subst p
    exact exists_complete_high_branch_at_omitted d L hsmall hy
  · exact exists_complete_high_branch_of_value_ne d L hsmall hy hp

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.NonconstantBranches =====

section

/-!
# Nonconstant product coordinates of physical branches

Clearing both logarithmic denominators preserves their equality even at poles.
If a physical branch had constant nonzero product, the open mapping theorem
for its first coordinate would make the cleared product equation vanish on
an open set. Analytic continuation and derivative constancy would then make
the reflected product constant on the punctured plane.
-/


noncomputable section

namespace MaxModulusPoints.FiberContinuation

open Set Filter Metric
open scoped Topology
open MaxModulusPoints.Blueprint

/-- Equality of actual spherical logarithmic values implies the cleared
equation, including when both values are poles. -/
theorem cleared_logarithmic_equality (m : ℕ) (g h : ℂ → ℂ) (z w : ℂ)
    (heq : logarithmicValue m g z = logarithmicValue m h w) :
    z * deriv g z * h w - w * deriv h w * g z = 0 := by
  by_cases hgz : g z = 0
  · have hhw : h w = 0 := by
      by_contra hhw
      simp [logarithmicValue, hgz, hhw] at heq
    simp [hgz, hhw]
  · have hhw : h w ≠ 0 := by
      intro hzero
      simp [logarithmicValue, hgz, hzero] at heq
    have hfinite : (m : ℂ) + z * deriv g z / g z = (m : ℂ) + w * deriv h w / h w :=
      OnePoint.coe_injective (by simpa [logarithmicValue, hgz, hhw] using heq)
    exact sub_eq_zero.mpr ((div_eq_div_iff hgz hhw).mp (add_left_cancel hfinite))

def reflectedProduct {f : ℂ → ℂ} (d : NormalizedFunction f) (s z : ℂ) : ℂ :=
  d.g z * reflected d.g (s / z)

def productEquation {f : ℂ → ℂ} (d : NormalizedFunction f) (s z : ℂ) : ℂ :=
  z * deriv d.g z * reflected d.g (s / z) -
    (s / z) * deriv (reflected d.g) (s / z) * d.g z

theorem analyticAt_reflectedProduct {f : ℂ → ℂ} (d : NormalizedFunction f)
    (s : ℂ) {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (reflectedProduct d s) z := by
  have hdiv : AnalyticAt ℂ (fun u : ℂ => s / u) z := analyticAt_const.div analyticAt_id hz
  exact (d.entire.analyticAt z).mul
    (((entire_reflected d.entire).analyticAt (s / z)).comp hdiv)

theorem analyticAt_productEquation {f : ℂ → ℂ} (d : NormalizedFunction f)
    (s : ℂ) {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (productEquation d s) z := by
  have hdiv : AnalyticAt ℂ (fun u : ℂ => s / u) z := analyticAt_const.div analyticAt_id hz
  have hh := ((entire_reflected d.entire).analyticAt (s / z)).comp hdiv
  have hhd := ((entire_reflected d.entire).deriv.analyticAt (s / z)).comp hdiv
  exact ((analyticAt_id.mul (d.entire.deriv.analyticAt z)).mul hh).sub
    ((hdiv.mul hhd).mul (d.entire.analyticAt z))

/-- The cleared equation is the reflected product derivative multiplied by z. -/
theorem mul_deriv_reflectedProduct {f : ℂ → ℂ} (d : NormalizedFunction f)
    (s : ℂ) {z : ℂ} (hz : z ≠ 0) :
    z * deriv (reflectedProduct d s) z = productEquation d s z := by
  have hdiv : DifferentiableAt ℂ (fun u : ℂ => s / u) z :=
    (analyticAt_const.div analyticAt_id hz).differentiableAt
  have hh : DifferentiableAt ℂ (fun u : ℂ => reflected d.g (s / u)) z :=
    ((entire_reflected d.entire) (s / z)).comp z hdiv
  have hcomp : deriv (fun u : ℂ => reflected d.g (s / u)) z =
      deriv (reflected d.g) (s / z) * (-s / z ^ 2) := by
    simpa only [Function.comp_def, deriv_const_div_id] using
      deriv_comp z ((entire_reflected d.entire) (s / z)) hdiv
  change z * deriv (fun u => d.g u * reflected d.g (s / u)) z = productEquation d s z
  rw [deriv_fun_mul (d.entire z) hh, hcomp]
  dsimp [productEquation]
  field_simp [hz]
  <;> ring

namespace CompleteHighBranch

variable {f : ℂ → ℂ} {d : NormalizedFunction f} {L : ℕ} {s : ℂ} {p : OnePoint ℂ}
    (B : CompleteHighBranch d L s p)

def productFunction (t : ℂ) : ℂ := (B.pair t).1 * (B.pair t).2

@[simp] theorem productFunction_zero : B.productFunction 0 = s := B.central_pair.1

theorem analyticAt_productFunction : AnalyticAt ℂ B.productFunction 0 := by
  have hpair := B.analytic_pair 0 (mem_ball_self B.radius_pos)
  exact (analyticAt_fst.comp hpair).mul (analyticAt_snd.comp hpair)

/-- A constant first physical germ would make the positive-power common value
constant, which is impossible on a punctured neighborhood. -/
theorem not_eventually_constant_fst :
    ¬ ∀ᶠ t in 𝓝 (0 : ℂ), (B.pair t).1 = (B.pair 0).1 := by
  intro hconstant
  have hvalue : ∀ᶠ t in 𝓝 (0 : ℂ), centeredValue p (t ^ B.exponent) = p := by
    filter_upwards [hconstant, ball_mem_nhds 0 B.radius_pos] with t ht htball
    calc
      centeredValue p (t ^ B.exponent) = logarithmicValue d.multiplicity d.g (B.pair t).1 :=
        (B.forward t htball).2.1.symm
      _ = logarithmicValue d.multiplicity d.g (B.pair 0).1 := by rw [ht]
      _ = p := B.central_pair.2.1
  have hzero : ∀ᶠ t in 𝓝 (0 : ℂ), t = 0 := hvalue.mono (by
    intro t ht
    have hpow : t ^ B.exponent = 0 :=
      centeredValue_injective p (ht.trans (centeredValue_zero p).symm)
    by_contra ht0
    exact pow_ne_zero _ ht0 hpow)
  obtain ⟨t, htzero, htne⟩ := ((hzero.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 from self_mem_nhdsWithin)).exists
  exact htne htzero

/-- A constant nonzero product germ would force the reflected product on the
punctured plane to be constant. -/
theorem not_eventually_constant_product (hs : s ≠ 0) (hnonconstant : NonconstantProducts d) :
    ¬ ∀ᶠ t in 𝓝 (0 : ℂ), B.productFunction t = s := by
  intro hconstant
  let Z : ℂ → ℂ := fun t => (B.pair t).1
  have hZ : AnalyticAt ℂ Z 0 :=
    analyticAt_fst.comp (B.analytic_pair 0 (mem_ball_self B.radius_pos))
  have hopen : 𝓝 (Z 0) ≤ map Z (𝓝 0) :=
    hZ.eventually_constant_or_nhds_le_map_nhds.resolve_left B.not_eventually_constant_fst
  have hz0 : Z 0 ≠ 0 := by
    intro hzero
    change (B.pair 0).1 = 0 at hzero
    apply hs
    rw [← B.productFunction_zero]
    change (B.pair 0).1 * (B.pair 0).2 = 0
    rw [hzero, zero_mul]
  have hlocal : ∀ᶠ t in 𝓝 (0 : ℂ), productEquation d s (Z t) = 0 := by
    filter_upwards [hconstant, ball_mem_nhds 0 B.radius_pos] with t ht htball
    change (B.pair t).1 * (B.pair t).2 = s at ht
    have hz : (B.pair t).1 ≠ 0 := by
      intro hzero
      apply hs
      rw [← ht, hzero, zero_mul]
    have hw : s / (B.pair t).1 = (B.pair t).2 :=
      (div_eq_iff hz).mpr (ht.symm.trans (mul_comm _ _))
    have hforward := B.forward t htball
    have hcleared := cleared_logarithmic_equality d.multiplicity d.g (reflected d.g)
      (B.pair t).1 (B.pair t).2 (hforward.2.1.trans hforward.2.2.symm)
    dsimp [productEquation, Z]
    rw [hw]
    exact hcleared
  have hmapzero : ∀ᶠ z in map Z (𝓝 0), productEquation d s z = 0 := by
    simpa only [Filter.eventually_map] using hlocal
  have hzero : ∀ᶠ z in 𝓝 (Z 0), productEquation d s z = 0 := hmapzero.filter_mono hopen
  let U : Set ℂ := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hconnected : IsPreconnected U := by
    rw [show U = Set.range Complex.exp from Complex.range_exp.symm]
    exact isPreconnected_range Complex.continuous_exp
  have hE : AnalyticOnNhd ℂ (productEquation d s) U :=
    fun z hz => analyticAt_productEquation d s hz
  have hglobal : EqOn (productEquation d s) 0 U :=
    hE.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconnected hz0 hzero
  have hP : DifferentiableOn ℂ (reflectedProduct d s) U :=
    fun z hz => (analyticAt_reflectedProduct d s hz).differentiableAt.differentiableWithinAt
  have hderiv : EqOn (deriv (reflectedProduct d s)) 0 U := by
    intro z hz
    have heq : z * deriv (reflectedProduct d s) z = 0 :=
      (mul_deriv_reflectedProduct d s hz).trans (hglobal hz)
    exact (mul_eq_zero.mp heq).resolve_left hz
  obtain ⟨c, hc⟩ := hU.exists_is_const_of_deriv_eq_zero hconnected hP hderiv
  exact hnonconstant s hs ⟨c, fun z hz => hc z hz⟩

end CompleteHighBranch

end MaxModulusPoints.FiberContinuation

end

end

-- ===== source module MaxModulusPoints.FiberContinuation.Continuation =====

section

/-!
# Openness of the high-count product projection

Each spherical point of the high-count closure lies on a complete analytic
physical branch. Nonconstant reflected products force its product coordinate
to be nonconstant as a germ, so the open mapping theorem gives a neighborhood
in the product projection.
-/


noncomputable section

namespace MaxModulusPoints.Blueprint.Packages

open Set Filter Metric
open scoped Topology

/-- Complete physical branches and the open mapping theorem continue the
high-count closure through every spherical value. -/
theorem high_count_continuation_proof {f : ℂ → ℂ} (d : NormalizedFunction f) (L : ℕ)
    (hsmall : SmallCoordinateBound d L) (hnonconstant : NonconstantProducts d) :
    IsOpen (Prod.fst '' closure (highRegularTargets d L)) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro s ⟨y, hy, hys⟩
  obtain ⟨ρ, hρ, hbound⟩ := FiberContinuation.exists_product_norm_lower_bound d L hsmall
  have hs : y.1 ≠ 0 := by
    intro hzero
    have hnorm := hbound y hy
    rw [hzero, norm_zero] at hnorm
    exact (not_le_of_gt hρ) hnorm
  obtain ⟨B⟩ := FiberContinuation.exists_complete_high_branch d L hsmall hy
  have hopen : 𝓝 (B.productFunction 0) ≤ map B.productFunction (𝓝 0) :=
    B.analyticAt_productFunction.eventually_constant_or_nhds_le_map_nhds.resolve_left (by
      simpa only [B.productFunction_zero] using B.not_eventually_constant_product hs hnonconstant)
  have hmem : ∀ᶠ t in 𝓝 (0 : ℂ),
      B.productFunction t ∈ Prod.fst '' closure (highRegularTargets d L) := by
    filter_upwards [ball_mem_nhds 0 B.radius_pos] with t ht
    exact ⟨(B.productFunction t, FiberContinuation.centeredValue y.2 (t ^ B.exponent)), B.high t ht, rfl⟩
  have hmap : ∀ᶠ z in map B.productFunction (𝓝 0),
      z ∈ Prod.fst '' closure (highRegularTargets d L) := by
    simpa only [Filter.eventually_map] using hmem
  have hnhds := hmap.filter_mono hopen
  rwa [B.productFunction_zero, hys] at hnhds

end MaxModulusPoints.Blueprint.Packages

end

end

-- ===== source module MaxModulusPoints.Blueprint.Interfaces.HighCountContinuation =====

section

/-!
# `high_count_continuation`

One declaration of `MaxModulusPoints.Blueprint.Interfaces`, in its own module so that it can import the module that proves it.
-/


noncomputable section

namespace MaxModulusPoints.Blueprint

open Set Filter
open scoped Topology

namespace Packages

/-- Continue the closure of regular high-count targets at ordinary, omitted and
infinite spherical values; its product projection is open.
Li, §§4–8: li-v2.txt:147–374. The finite local covers must count physical
pairs and cover the whole local actual image. -/
theorem high_count_continuation {f : ℂ → ℂ} (d : NormalizedFunction f) (L : ℕ)
    (hsmall : SmallCoordinateBound d L) (hnonconstant : NonconstantProducts d) :
    IsOpen (Prod.fst '' closure (highRegularTargets d L)) := by apply @_root_.MaxModulusPoints.Blueprint.Packages.high_count_continuation_proof <;> assumption

end Packages
end MaxModulusPoints.Blueprint
end

end

-- ===== source module MaxModulusPoints.Blueprint.Interfaces.NonconstantProducts =====

section

/-!
# `nonconstant_products`

One declaration of `MaxModulusPoints.Blueprint.Interfaces`, in its own module so that it can import the module that proves it.
-/


noncomputable section

namespace MaxModulusPoints.Blueprint

open Set Filter
open scoped Topology

namespace Packages

/-- Reflected products on the punctured plane are nonconstant. Li, Lemma 3:
li-v2.txt:76–83. -/
theorem nonconstant_products {f : ℂ → ℂ} (d : NormalizedFunction f) :
    NonconstantProducts d := by apply @_root_.MaxModulusPoints.Blueprint.Packages.nonconstant_products_proof <;> assumption

end Packages
end MaxModulusPoints.Blueprint
end

end

-- ===== source module MaxModulusPoints.Blueprint.Interfaces.Normalize =====

section

/-!
# `normalize`

One declaration of `MaxModulusPoints.Blueprint.Interfaces`, in its own module so that it can import the module that proves it.
-/


noncomputable section

namespace MaxModulusPoints.Blueprint

open Set Filter
open scoped Topology

namespace Packages

/-- Remove the zero at the origin. Li, §2:
li-v2.txt:67–74. -/
theorem normalize (f : ℂ → ℂ) (hf : Entire f) (hn : ¬ IsMonomial f) :
    Nonempty (NormalizedFunction f) := by apply (config := {allowSynthFailures := true}) @_root_.MaxModulusPoints.Blueprint.Packages.normalize_proof <;> assumption

end Packages
end MaxModulusPoints.Blueprint
end

end

-- ===== source module MaxModulusPoints.Blueprint.Interfaces.RadialEnvelope =====

section

/-!
# `radial_envelope`

One declaration of `MaxModulusPoints.Blueprint.Interfaces`, in its own module so that it can import the module that proves it.
-/


noncomputable section

namespace MaxModulusPoints.Blueprint

open Set Filter
open scoped Topology

namespace Packages

/-- The radial maximum envelope is locally Lipschitz and strictly increasing;
a positive derivative outside a countable set gives a common real logarithmic
value for all tied maximum points. Li, §9: li-v2.txt:395–427. -/
theorem radial_envelope {f : ℂ → ℂ} (d : NormalizedFunction f) (Q : Set ℝ)
    (hQ : Q.Countable) : GoodRadii d Q := by apply @_root_.MaxModulusPoints.Blueprint.Packages.radial_envelope_proof <;> assumption

end Packages
end MaxModulusPoints.Blueprint
end

end

-- ===== source module MaxModulusPoints.FiberContinuation.RegularBound =====

section

/-!
# Bounding regular physical fibers

The open product projection, compactness of the spherical value space and
the excluded small-product cylinder give the regular-fiber bound.
-/


noncomputable section

namespace MaxModulusPoints.Blueprint.Packages

open Set

/-- The compact-sphere argument for the bound on every regular finite fiber. -/
theorem regular_fiber_bound_proof {f : ℂ → ℂ} (d : NormalizedFunction f) (L : ℕ)
    (hsmall : SmallCoordinateBound d L)
    (hopen : IsOpen (Prod.fst '' closure (highRegularTargets d L))) :
    RegularFiberBound d L := by
  intro s q hs hq hregular
  by_contra hbound
  have hhigh : (s, (q : OnePoint ℂ)) ∈ highRegularTargets d L :=
    ⟨hs, q, rfl, hq, hregular, lt_of_not_ge hbound⟩
  rw [FiberContinuation.high_regular_targets_eq_empty d L hsmall hopen] at hhigh
  exact hhigh

end MaxModulusPoints.Blueprint.Packages

end

end

-- ===== source module MaxModulusPoints.Blueprint.Interfaces.RegularFiberBound =====

section

/-!
# `regular_fiber_bound`

One declaration of `MaxModulusPoints.Blueprint.Interfaces`, in its own module so that it can import the module that proves it.
-/


noncomputable section

namespace MaxModulusPoints.Blueprint

open Set Filter
open scoped Topology

namespace Packages

/-- Compactness of the sphere makes the same projection closed. The excluded
small-product cylinder then rules out every regular high-count target.
Li, Proposition 5 and its proof: li-v2.txt:368–377. -/
theorem regular_fiber_bound {f : ℂ → ℂ} (d : NormalizedFunction f) (L : ℕ)
    (hsmall : SmallCoordinateBound d L)
    (hopen : IsOpen (Prod.fst '' closure (highRegularTargets d L))) :
    RegularFiberBound d L := by apply @_root_.MaxModulusPoints.Blueprint.Packages.regular_fiber_bound_proof <;> assumption

end Packages
end MaxModulusPoints.Blueprint
end

end

-- ===== source module MaxModulusPoints.Blueprint.Interfaces.SmallCoordinateBound =====

section

/-!
# `small_coordinate_bound`

One declaration of `MaxModulusPoints.Blueprint.Interfaces`, in its own module so that it can import the module that proves it.
-/


noncomputable section

namespace MaxModulusPoints.Blueprint

open Set Filter
open scoped Topology

namespace Packages

/-- Uniform small-coordinate bound, from local inverse power coordinates.
Li, §3, especially equation (3.1): li-v2.txt:103–144. -/
theorem small_coordinate_bound {f : ℂ → ℂ} (d : NormalizedFunction f) :
    ∃ L : ℕ, SmallCoordinateBound d L := _root_.MaxModulusPoints.Blueprint.Packages.small_coordinate_bound_proof ..

end Packages
end MaxModulusPoints.Blueprint
end

end

-- ===== source module MaxModulusPoints.Port.Cofinal =====

section

/-!
# The negative (liminf) half, assembled

`cofinal_bound_of_fibers` is taken unchanged from `MaxModulusPoints/Blueprint/Main.lean` of the source repository;
`cofinal` is the second half of its theorem `main`, stated on its own.
-/

namespace MaxModulusPoints.Blueprint

open Set Filter
open scoped Topology

/-- The injection into a bounded physical fiber transfers the finite bound to
the exact maximum-point set, uniformly over cofinal thresholds. -/
theorem cofinal_bound_of_fibers {f : ℂ → ℂ} (d : NormalizedFunction f)
    (L : ℕ) (hbound : RegularFiberBound d L) (Q : Set ℝ)
    (hQ : ExceptionalRadii d Q) (hgood : GoodRadii d Q) :
    CofinallyBoundedCounts f := by
  refine ⟨L, fun R => ?_⟩
  have ha : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  obtain ⟨r, q, har, _, hrQ, hq, hmap⟩ :=
    hgood (max R 1) (max R 1 + 1) ha (lt_add_one _)
  have hr : 0 < r := ha.trans har
  refine ⟨r, hr, (le_max_left R 1).trans_lt har, ?_⟩
  have hle : ν f r ≤
      (physicalFiber d ((r : ℂ) ^ 2) ((q : ℂ) : OnePoint ℂ)).encard :=
    Set.encard_le_encard_of_injOn hmap (by
      intro z _ w _ h
      exact congrArg Prod.fst h)
  by_cases hne : (physicalFiber d ((r : ℂ) ^ 2) ((q : ℂ) : OnePoint ℂ)).Nonempty
  · have hregular := hQ.2 r hr hrQ q hq hne
    have hqne : (q : ℂ) ≠ (d.multiplicity : ℂ) := by exact_mod_cast (ne_of_gt hq)
    exact hle.trans (hbound _ _ (pow_ne_zero 2 (by exact_mod_cast hr.ne')) hqne hregular)
  · exact hle.trans (by simp [Set.not_nonempty_iff_eq_empty.mp hne])

/-- Every entire function that is not a monomial has one finite bound for its number of
maximum-modulus points along a cofinal set of radii (Y. Li). -/
theorem cofinal (f : ℂ → ℂ) (hf : Entire f) (hn : ¬ IsMonomial f) : CofinallyBoundedCounts f := by
  obtain ⟨d⟩ := Packages.normalize f hf hn
  obtain ⟨L, hsmall⟩ := Packages.small_coordinate_bound d
  have hopen := Packages.high_count_continuation d L hsmall (Packages.nonconstant_products d)
  have hbound := Packages.regular_fiber_bound d L hsmall hopen
  obtain ⟨Q, hQ⟩ := Packages.exceptional_radii d
  exact cofinal_bound_of_fibers d L hbound Q hQ (Packages.radial_envelope d Q hQ.1)

end MaxModulusPoints.Blueprint


end

-- ===== MaxModulusPoints.Port.Bridge: from the cofinal bound to the statement =====

/-!
# From the cofinal bound to the statement of Left to Solve

The statement counts, with `Set.ncard`, the points of the circle where `‖f z‖` equals the supremum over
`Metric.sphere 0 r`. For `r > 0` and continuous `f` that set is the set of exact maximum points, and a bound on its
`encard` bounds its `ncard`. A count that is at most `B` at arbitrarily large radii does not tend to infinity.
-/

namespace MaxModulusPoints.Port

/-- For a continuous function and a positive radius, "equal to the supremum on the sphere" is "maximal on the circle". -/
theorem supSet_eq_maximumPoints {f : ℂ → ℂ} (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    {z : ℂ | ‖z‖ = r ∧ ‖f z‖ = sSup ((fun w => ‖f w‖) '' Metric.sphere (0 : ℂ) r)} =
      MaxModulusPoints.maximumPoints f r := by
  have hcomp : IsCompact ((fun w => ‖f w‖) '' Metric.sphere (0 : ℂ) r) :=
    (isCompact_sphere (0 : ℂ) r).image (continuous_norm.comp hf)
  have hbdd : BddAbove ((fun w => ‖f w‖) '' Metric.sphere (0 : ℂ) r) := hcomp.bddAbove
  have hne : ((fun w => ‖f w‖) '' Metric.sphere (0 : ℂ) r).Nonempty :=
    ⟨‖f (r : ℂ)‖, ⟨(r : ℂ), by simp [hr.le], rfl⟩⟩
  ext z
  simp only [Set.mem_setOf_eq, MaxModulusPoints.maximumPoints]
  constructor
  · rintro ⟨hz, hsup⟩
    refine ⟨hz, fun w hw => ?_⟩
    rw [hsup]
    exact le_csSup hbdd ⟨w, by simpa using hw, rfl⟩
  · rintro ⟨hz, hmax⟩
    refine ⟨hz, le_antisymm ?_ ?_⟩
    · exact le_csSup hbdd ⟨z, by simpa using hz, rfl⟩
    · refine csSup_le hne ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hmax w (by simpa using hw)

end MaxModulusPoints.Port

/-- Erdős Problem 1117, second question: the number of maximum-modulus points of a non-monomial entire function on
`|z| = r` does not tend to infinity with `r`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_erdos_1117.main) := by
  rintro ⟨f, hf, hnm, htend⟩
  obtain ⟨B, hB⟩ := MaxModulusPoints.Blueprint.cofinal f hf hnm
  have hev : ∀ᶠ r : ℝ in Filter.atTop, B + 1 ≤ OMA.S_erdos_1117.nu f r :=
    htend.eventually (Filter.eventually_ge_atTop (B + 1))
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨r, hr, hRr, hν⟩ := hB R
  have h1 : B + 1 ≤ OMA.S_erdos_1117.nu f r := hR r hRr.le
  have h2 : OMA.S_erdos_1117.nu f r ≤ B := by
    unfold OMA.S_erdos_1117.nu
    rw [MaxModulusPoints.Port.supSet_eq_maximumPoints hf.continuous hr]
    have hν' : (MaxModulusPoints.maximumPoints f r).encard ≤ (B : ℕ∞) := hν
    have hfin : (MaxModulusPoints.maximumPoints f r).Finite := Set.finite_of_encard_le_coe hν'
    have hcast : ((MaxModulusPoints.maximumPoints f r).ncard : ℕ∞) ≤ (B : ℕ∞) := by
      rw [hfin.cast_ncard_eq]
      exact hν'
    exact_mod_cast hcast
  omega
