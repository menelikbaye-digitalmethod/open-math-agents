import Mathlib

/-!
# Torus graph dynamics

Source: https://mathoverflow.net/questions/270761
Credit: @William7743

The two proposed normal limits concern the terminal number of ones and its ratio
to the initial number. We center and scale each by its own mean and standard
deviation. The source asks for the dependence of those deviations on side length
but proposes no rate. For the ratio we sample conditional on a positive initial
count, so that the ratio is defined. The side length is indexed starting at three,
where every site has four distinct neighbors.
-/

namespace OMA.S_mo_270761

open MeasureTheory ProbabilityTheory Filter

abbrev Site (n : ℕ) := Fin (n + 3) × Fin (n + 3)
abbrev State (n : ℕ) := Site n → Bool

def ones {n : ℕ} (s : State n) : ℕ :=
  (Finset.univ.filter (fun v => s v = true)).card

def vote {n : ℕ} (s : State n) (v : Site n) : Bool :=
  let (i, j) := v
  let k := [s (i + 1, j), s (i - 1, j), s (i, j + 1), s (i, j - 1)].count true
  if k = 2 then s v else decide (2 < k)

/-- Ignore draws of a site whose bit would stay fixed. Given the current state,
the first draw that changes it is uniform over the disagreeing sites. Each flip
removes at least two disagreeing edges out of at most twice the number of sites. -/
noncomputable def run {n : ℕ} : ℕ → State n → PMF (State n)
  | 0, s => PMF.pure s
  | k + 1, s =>
    let sites := Finset.univ.filter (fun v => vote s v ≠ s v)
    if h : sites.Nonempty then
      (PMF.uniformOfFinset sites h).bind fun v =>
        run k (Function.update s v (vote s v))
    else PMF.pure s

def nonemptyStarts (n : ℕ) : Finset (State n) :=
  Finset.univ.filter (fun s => 0 < ones s)

/-- Uniformity on all bit configurations gives independent fair initial bits. -/
noncomputable def countLaw (n : ℕ) : Measure ℝ :=
  ((PMF.uniformOfFintype (State n)).bind fun s =>
    (run ((n + 3)^2) s).map (fun t => (ones t : ℝ))).toMeasure

noncomputable def ratioLaw (n : ℕ) : Measure ℝ :=
  ((PMF.uniformOfFinset (nonemptyStarts n) (by
      refine ⟨fun _ => true, ?_⟩
      simp [nonemptyStarts, ones, Finset.card_pos])).bind fun s =>
    (run ((n + 3)^2) s).map (fun t => (ones t : ℝ) / ones s)).toMeasure

/-- Standardized distribution functions converge to the standard Gaussian CDF. -/
def normalLimit (law : ℕ → Measure ℝ) : Prop :=
  ∀ x : ℝ, Tendsto (fun n =>
    let μ := law n
    let m := ∫ y : ℝ, y ∂μ
    let σ := Real.sqrt (∫ y : ℝ, (y - m)^2 ∂μ)
    μ.real (Set.Iic (m + σ * x))) atTop (nhds ((gaussianReal 0 1).real (Set.Iic x)))

theorem main : normalLimit countLaw ∧ normalLimit ratioLaw := by
  sorry

end OMA.S_mo_270761
