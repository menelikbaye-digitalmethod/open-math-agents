import Mathlib

/-!
# Continuity of the sectorial Taylor map

Source: https://mathoverflow.net/questions/460936
Credit: @futurum-dev

On a proper open sector, is the map sending a holomorphic germ with an asymptotic
expansion to its formal Taylor series continuous for the (X)-adic topology?
`main` states the negative answer on every such sector. At fixed radius the
topology is uniform convergence of all normalized Taylor remainders on closed
proper subsectors. The germ space is the direct limit as the radius shrinks.
-/

namespace OMA.S_mo_460936

open Filter Set
open scoped Topology

/-- Polar angles are lifted to the real line to allow sectors crossing the branch cut. -/
def directions (angles : Set ℝ) : Set ℂ :=
  {z | z ≠ 0 ∧ ∃ θ ∈ angles, z = (‖z‖ : ℂ) * Complex.exp (θ * Complex.I)}

structure Window (a b r : ℝ) where
  lo : ℝ
  hi : ℝ
  radius : ℝ
  bounds : a < lo ∧ lo ≤ hi ∧ hi < b ∧ 0 < radius ∧ radius < r

def Window.points {a b r : ℝ} (w : Window a b r) : Set ℂ :=
  {z ∈ directions (Icc w.lo w.hi) | ‖z‖ ≤ w.radius}

noncomputable def remainder (f : ℂ → ℂ) (p : PowerSeries ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (f z - (PowerSeries.trunc n p).eval z) / z ^ n

structure Stage (a b r : ℝ) where
  f : ℂ → ℂ
  series : PowerSeries ℂ
  holo : DifferentiableOn ℂ f {z ∈ directions (Ioo a b) | ‖z‖ < r}
  asymptotic : ∀ (n : ℕ) (w : Window a b r), ∃ C : ℝ, ∀ z ∈ w.points,
    ‖remainder f series n z‖ ≤ C

/-- Each normalized remainder is observed in the topology of uniform convergence. -/
noncomputable def stageTopology (a b r : ℝ) : TopologicalSpace (Stage a b r) :=
  ⨅ (n : ℕ) (w : Window a b r), TopologicalSpace.induced
    (fun s : Stage a b r => UniformFun.ofFun
      (fun z : w.points => remainder s.f s.series n z)) inferInstance

abbrev GermPair (a b : ℝ) :=
  Filter.Germ (𝓝[directions (Ioo a b)] (0 : ℂ)) ℂ × PowerSeries ℂ

noncomputable def germPair {a b r : ℝ} (s : Stage a b r) : GermPair a b :=
  (Filter.Germ.ofFun s.f, s.series)

/-- The graph of the expansion map on germs. Representatives agree after
shrinking the radius; the coefficients of an asymptotic expansion are unique. -/
def SectorGerm (a b : ℝ) :=
  {g : GermPair a b // ∃ (r : ℝ) (_ : 0 < r) (s : Stage a b r), germPair s = g}

noncomputable def toGerm {a b r : ℝ} (hr : 0 < r) (s : Stage a b r) : SectorGerm a b :=
  ⟨germPair s, r, hr, s, rfl⟩

noncomputable def germTopology (a b : ℝ) : TopologicalSpace (SectorGerm a b) :=
  ⨆ (r : ℝ) (hr : 0 < r), TopologicalSpace.coinduced (toGerm hr) (stageTopology a b r)

def taylor {a b : ℝ} (g : SectorGerm a b) : PowerSeries ℂ := g.val.2

theorem main : ∀ a b : ℝ, a < b → b - a ≤ 2 * Real.pi →
    ¬ @Continuous _ _ (germTopology a b)
      (Ideal.span {(PowerSeries.X : PowerSeries ℂ)}).adicTopology (@taylor a b) := by
  sorry

end OMA.S_mo_460936
