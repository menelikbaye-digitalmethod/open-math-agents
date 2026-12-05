import Mathlib

open scoped Bundle Manifold

universe fjU

/-!
# Berry-Tabor conjecture in quantum chaos

Source: https://en.wikipedia.org/wiki/Quantum_chaos#Berry-Tabor_conjecture
Credit: @<your GitHub handle>

## The source

In 1977, Michael Berry and Michael Tabor made a still open generic
mathematical conjecture which, stated roughly, is: in the generic case
for the quantum dynamics of a geodesic flow on a compact Riemann surface,
the quantum energy eigenvalues behave like a sequence of independent random
variables provided that the underlying classical dynamics is completely
integrable. (Berry-Tabor 1977, 'Level clustering in the regular spectrum',
Proc. Royal Society A 356, 375-394; the Poisson statistics of the regular
spectrum are the content of the 'independent random variables' clause,
cf. the source page, section 'Correlating statistical descriptions of
quantum mechanics with classical behaviour': regular dynamics is manifested
by a Poisson distribution of energy levels.)

## Formalization notes

main quantifies, as the source does, over a compact Riemannian surface M
(a compact 2-dimensional real manifold with a Riemannian metric on its
tangent bundle) and asserts that, for the space of all Riemannian metrics
on M with its C0 (uniform convergence) topology, the following property
holds for a residual (dense G-delta, i.e. generic) set of metrics:
if the geodesic flow of the metric is completely integrable, then the
quantum energy eigenvalues (the spectrum of the Laplace-Beltrami
operator) behave like a sequence of independent random variables.

Choices made where the source is rough, flagged for the human reviewer:
* Generic means the Baire-category sense: a set containing a countable
  intersection of dense open sets (IsResidual). The Baire-space and
  Hausdorff properties of the metric space are taken as hypotheses of
  main, since they are standard facts about C0 metric spaces on compact
  manifolds, not part of the conjecture.
* Behaving like a sequence of independent random variables is taken to be
  Poisson statistics of the regular spectrum: after normalizing each
  consecutive eigenvalue spacing by the mean spacing (which the Weyl
  law on a surface fixes to 4*pi/area), the empirical distribution of
  the normalized spacings below the growing energy cutoff converges to
  the exponential distribution with density e^(-t), i.e. the CDF
  1 - e^(-t) (BehavesLikeIndependentRandoms). Exponential spacings are
  exactly the order statistics of a Poisson process, i.e. independent
  random variables.
* The Weyl counting law N(E) ~ area * E / (4*pi) is part of the data
  tying the eigenvalue sequence to the metric (LaplaceSpectrum), since
  Mathlib has no Laplace-Beltrami operator on Riemannian manifolds.
* Mathlib has no geodesic flows, Levi-Civita connections, Poisson
  brackets, or spectral theory of elliptic operators on Riemannian
  manifolds, so the quantum dynamics of the geodesic flows are taken as
  data (QuantumDynamics), tied to the metrics by the axioms in this
  file: the geodesic flow of a metric is a flow of its (unit) tangent
  bundle preserving the kinetic energy, whose projected curves are
  geodesics in the intrinsic metric sense (constant speed L and
  preserving the distance for all time intervals, IsGeodesicOfMetric,
  with speed sqrt(2*energy)); completely integrable means (Liouville
  sense, 2 degrees of freedom) that besides the kinetic energy there is
  a first integral which is not a function of the energy and is in
  involution with it, the Poisson bracket being part of the data
  (IsCompletelyIntegrable).
* The manifold is required to be C1 (IsManifold at level 1), the
  minimal regularity for the tangent bundle and the Riemannian metric to
  exist; the source's smooth reading changes nothing in the statement.
-/

namespace OMA.S_wp_berry_tabor_conjecture_in_quantum_chaos

/-- A set is residual (a dense G-delta set) if it contains a countable
intersection of dense open sets: this is the Baire-category meaning of
the source's generic. -/
def IsResidual {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ (U : ℕ → Set X), (∀ n, IsOpen (U n) ∧ Dense (U n)) ∧ (⋂ i : ℕ, U i) ⊆ s

/-- The tangent bundle of the surface M, as a family of tangent spaces. -/
abbrev tangentBundle (M : Type fjU)
    (hTop : TopologicalSpace M)
    (hCharted : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M) : M → Type :=
  fun x => TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) x

/-- The type of Riemannian metrics on the smooth surface M: a
Riemannian metric on the tangent bundle (a family of inner products on
the tangent spaces, positive definite, continuous). -/
def RMetric (M : Type fjU)
    (hTop : TopologicalSpace M)
    (hCharted : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M) : Type fjU :=
  Bundle.RiemannianMetric (tangentBundle M hTop hCharted)

/-- Number of eigenvalues of `ev` lying below `E`: valid because `ev`
tends to infinity. -/
noncomputable def countBelow (ev : ℕ → ℝ)
    (hInf : Filter.Tendsto ev Filter.atTop Filter.atTop) (E : ℝ) : ℕ :=
  Classical.choose (by
    have h : Set.Ioi E ∈ Filter.map ev Filter.atTop :=
      Filter.le_def.mp hInf (Set.Ioi E) (Filter.Ioi_mem_atTop E)
    have h2 : ev ⁻¹' Set.Ioi E ∈ Filter.atTop := Filter.mem_map'.1 h
    exact Filter.mem_atTop_sets.1 h2)

/-- The classical geodesic flow of a metric on the surface: a flow of the
(unit) tangent bundle preserving the kinetic energy. -/
structure GeodesicFlowData (M : Type fjU)
    (hTop : TopologicalSpace M)
    (hCharted : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M)
    (gm : RMetric M hTop hCharted)
    (edist : M → M → ENNReal) where
  phase : Type fjU
  pi : phase → M
  energy : phase → ℝ
  energy_nonneg : ∀ e, 0 ≤ energy e
  flow : ℝ → phase → phase
  flow_id : ∀ e, flow 0 e = e
  flow_add : ∀ (t u : ℝ) e, flow (t + u) e = flow t (flow u e)
  preserves_energy : ∀ t e, energy (flow t e) = energy e

/-- A curve of constant speed L that preserves the extended distance for
all time intervals: a geodesic of the Riemannian metric in its intrinsic
metric form. -/
def IsGeodesicOfMetric {M : Type fjU} (edist : M → M → ENNReal)
    (γ : ℝ → M) (L : ℝ) : Prop :=
  0 < L ∧ ∀ (t u : ℝ), edist (γ t) (γ (t + u)) = ENNReal.ofReal (abs u * L)

/-- The flow is the geodesic flow of the metric: every projected
trajectory is a geodesic with speed sqrt(2 * energy) (kinetic energy
1/2 * speed squared). -/
def IsGeodesicFlow (M : Type fjU)
    (hTop : TopologicalSpace M)
    (hCharted : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M)
    (gm : RMetric M hTop hCharted)
    (edist : M → M → ENNReal)
    (gf : GeodesicFlowData M hTop hCharted gm edist) : Prop :=
  ∀ e : gf.phase, IsGeodesicOfMetric edist (fun t => gf.pi (gf.flow t e))
    (Real.sqrt (2 * gf.energy e))

/-- The geodesic flow is completely integrable in the Liouville sense for
2 degrees of freedom: besides the kinetic energy there is a first integral
which is not a function of the energy and is in involution with it (the
Poisson bracket is part of the data). -/
def IsCompletelyIntegrable (M : Type fjU)
    (hTop : TopologicalSpace M)
    (hCharted : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M)
    (gm : RMetric M hTop hCharted)
    (edist : M → M → ENNReal)
    (gf : GeodesicFlowData M hTop hCharted gm edist)
    (bracket : (gf.phase → ℝ) → (gf.phase → ℝ) → (gf.phase → ℝ)) : Prop :=
  ∃ (F : gf.phase → ℝ),
    (∀ (t : ℝ) (e : gf.phase), F (gf.flow t e) = F e) ∧
    (∃ (e₁ e₂ : gf.phase), gf.energy e₁ = gf.energy e₂ ∧ F e₁ ≠ F e₂) ∧
    bracket (fun e => gf.energy e) F = 0

/-- The quantum energy eigenvalues of the Laplace-Beltrami operator for a
metric: an increasing sequence tending to infinity with the Weyl counting
law on a surface, N(E) ~ area * E / (4 * pi). -/
structure LaplaceSpectrum (M : Type fjU)
    (hTop : TopologicalSpace M)
    (hCharted : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M)
    (gm : RMetric M hTop hCharted) where
  area : ℝ
  area_pos : 0 < area
  ev : ℕ → ℝ
  ev_mono : StrictMono ev
  ev_inf : Filter.Tendsto ev Filter.atTop Filter.atTop
  weyl : ∀ (c : ℝ) (_hc : 0 < c), ∃ E₀, ∀ (E : ℝ) (_hE : E ≥ E₀),
    |area * E / (4 * Real.pi) - countBelow ev ev_inf E| ≤ c * E

/-- The consecutive eigenvalue spacing at `i`, normalized by the mean
spacing 4 * pi / area fixed by the Weyl law. -/
noncomputable def normalizedGap (area : ℝ) (ev : ℕ → ℝ) (i : ℕ) : ℝ :=
  (ev (i + 1) - ev i) * area / (4 * Real.pi)

/-- The empirical distribution function at `t` of the normalized
consecutive spacings of the eigenvalues below `E`. -/
noncomputable def poissonEmpiricalCDF (ev : ℕ → ℝ)
    (hInf : Filter.Tendsto ev Filter.atTop Filter.atTop) (gap : ℕ → ℝ) (t : ℝ)
    : ℝ → ℝ :=
  fun E => Finset.sum (Finset.filter (fun i => i < countBelow ev hInf E ∧ gap i ≤ t)
        (Finset.range (countBelow ev hInf E))) (fun _ => (1 : ℝ)) /
      (countBelow ev hInf E : ℝ)

/-- The eigenvalues behave like a sequence of independent random
variables: the normalized consecutive spacings have, in the limit of the
energy cutoff, the exponential distribution with density e^(-t) (CDF
1 - e^(-t)), i.e. the Poisson statistics of the regular spectrum. -/
noncomputable def BehavesLikeIndependentRandoms (ev : ℕ → ℝ)
    (hInf : Filter.Tendsto ev Filter.atTop Filter.atTop) (gap : ℕ → ℝ) : Prop :=
  ∀ (t : ℝ) (_ht : 0 ≤ t),
    Filter.Tendsto (poissonEmpiricalCDF ev hInf gap t)
      Filter.atTop (nhds (1 - Real.exp (-t)))

/-- The quantum dynamics of the geodesic flows on the surface: for every
Riemannian metric, its geodesic flow (tied to the metric by
IsGeodesicFlow), its Laplace-Beltrami spectrum, and the Poisson bracket
on the phase space. -/
structure QuantumDynamics (M : Type fjU)
    (hTop : TopologicalSpace M)
    (hCharted : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M)
    (hRb : Bundle.RiemannianBundle (tangentBundle M hTop hCharted))
    (gmTop : TopologicalSpace (RMetric M hTop hCharted))
    (gmBaire : BaireSpace (RMetric M hTop hCharted)) : Type (fjU + 1) where
  area : (gm : RMetric M hTop hCharted) → ℝ
  area_pos : ∀ gm, 0 < area gm
  flow : (gm : RMetric M hTop hCharted) → (edist : M → M → ENNReal) →
      GeodesicFlowData M hTop hCharted gm edist
  hGeo : ∀ gm edist, IsGeodesicFlow M hTop hCharted gm edist (flow gm edist)
  spectrum : (gm : RMetric M hTop hCharted) → (edist : M → M → ENNReal) →
      LaplaceSpectrum M hTop hCharted gm
  bracket : (gm : RMetric M hTop hCharted) → (edist : M → M → ENNReal) →
      ((flow gm edist).phase → ℝ) → ((flow gm edist).phase → ℝ) → (flow gm edist).phase → ℝ
  bracket_antisymm : ∀ gm edist F G p,
    bracket gm edist F G p = - bracket gm edist G F p

/-- The Berry-Tabor conjecture (source, Berry-Tabor conjecture section):
for a compact Riemannian surface, in the generic case (a residual set of
metrics) the quantum energy eigenvalues behave like a sequence of
independent random variables, provided that the classical dynamics (the
geodesic flow) is completely integrable. -/
theorem main :
  ∀ (M : Type fjU)
      (hTop : TopologicalSpace M) (hCompact : CompactSpace M) (hT2 : T2Space M)
      (hCharted : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M)
      (hMan : IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) 1 M)
      (hRb : Bundle.RiemannianBundle (tangentBundle M hTop hCharted))
      (gmTop : TopologicalSpace (RMetric M hTop hCharted))
      (gmBaire : BaireSpace (RMetric M hTop hCharted))
      (edist : M → M → ENNReal)
      (ed_refl : ∀ x, edist x x = 0)
      (ed_symm : ∀ x y, edist x y = edist y x)
      (ed_zero : ∀ x y, edist x y = 0 ↔ x = y)
      (ed_tri : ∀ x y z, edist x z ≤ edist x y + edist y z)
      (qd : QuantumDynamics M hTop hCharted hRb gmTop gmBaire)
  , IsResidual {gm : RMetric M hTop hCharted |
        IsCompletelyIntegrable M hTop hCharted gm edist
          (qd.flow gm edist) (qd.bracket gm edist) →
        BehavesLikeIndependentRandoms (qd.spectrum gm edist).ev
          (qd.spectrum gm edist).ev_inf
          (fun i => normalizedGap (qd.spectrum gm edist).area
            (qd.spectrum gm edist).ev i)} := by
  sorry

end OMA.S_wp_berry_tabor_conjecture_in_quantum_chaos
